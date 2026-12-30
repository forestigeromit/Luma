cmake_minimum_required(VERSION 3.15)
project(CAS3 LANGUAGES C)
include(GenerateG1A)
find_package(Gint 2.11 REQUIRED)

get_filename_component(ROOT "${CMAKE_CURRENT_SOURCE_DIR}/.." ABSOLUTE)
set(S "${ROOT}/src")
file(GLOB ENGINE CONFIGURE_DEPENDS "${S}/*.c" "${S}/advanced/*.c")
list(REMOVE_ITEM ENGINE "${S}/main.c" "${S}/formkey.c")
file(GLOB GRAPHS CONFIGURE_DEPENDS "${S}/graph/*.c")

# The SDK's OpenLibm combines unrelated functions (e.g. erf / erfc)
# in the same sections. Rebuild just the needed units in this build
# directory so --gc-sections can discard unreferenced code. Unknown SDK
# builds or missing sources use the ordinary Gint::Gint link unchanged.
option(CAS3_COMPACT_MATH "Section the matching local SH OpenLibm" ON)
option(CAS3_MATH_IPO "Include the pinned SH OpenLibm units in the LTO link" ON)
function(cas3_compact_math)
    set(ol "$ENV{CASROOT}/src/OpenLibm-git")
    if(NOT CAS3_COMPACT_MATH OR NOT EXISTS "${ol}/LICENSE.md"
       OR NOT CMAKE_C_COMPILER_ID STREQUAL "GNU")
        return()
    endif()
    execute_process(COMMAND "${CMAKE_C_COMPILER}" -print-file-name=libopenlibm.a
        OUTPUT_VARIABLE archive OUTPUT_STRIP_TRAILING_WHITESPACE)
    if(NOT IS_ABSOLUTE "${archive}" OR NOT EXISTS "${archive}")
        return()
    endif()
    file(SHA256 "${archive}" sdk)
    if(NOT sdk STREQUAL "80043d94182f2c2008f2be67d8b0793905efb163e8c824b5b27accaea30fa44c")
        return()
    endif()
    set(units bsdsrc/b_exp bsdsrc/b_log bsdsrc/b_tgamma)
    foreach(name e_acos e_asin e_atan2 e_cosh e_exp e_fmod e_hypot e_log e_log10
            e_pow e_rem_pio2 e_sinh e_sqrt k_cos k_exp k_rem_pio2 k_sin k_tan
            s_asinh s_atan s_ceil s_cimag s_copysign s_cos s_creal s_erf s_expm1
            s_fabs s_floor s_fmax s_fmin s_frexp s_isfinite s_isinf s_isnan
            s_log1p s_logb s_scalbn s_sin s_tan s_tanh s_trunc)
        list(APPEND units "src/${name}")
    endforeach()
    list(TRANSFORM units PREPEND "${ol}/")
    list(TRANSFORM units APPEND ".c")
    # Pinned sources and headers of the SH port, revision 9828d2e3.
    file(GLOB headers CONFIGURE_DEPENDS "${ol}/*.h" "${ol}/src/*.h"
        "${ol}/bsdsrc/*.h" "${ol}/include/*.h" "${ol}/sh3eb/*.h")
    set(hashes "")
    foreach(path IN LISTS units headers)
        if(NOT EXISTS "${path}")
            return()
        endif()
        file(SHA256 "${path}" part)
        string(APPEND hashes "${part}")
    endforeach()
    set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS
        "${archive}" ${units} ${headers})
    string(SHA256 digest "${hashes}")
    if(NOT digest STREQUAL "d8ed56788504b5b2453c317a89c9d76666e948cb3229b893c409bcaa418444a3")
        return()
    endif()
    configure_file("${ol}/LICENSE.md" OpenLibm-LICENSE.md COPYONLY)
    add_library(cas3_math STATIC EXCLUDE_FROM_ALL ${units})
    target_include_directories(cas3_math PRIVATE "${ol}" "${ol}/include"
        "${ol}/sh3eb" "${ol}/src")
    target_compile_definitions(cas3_math PRIVATE ASSEMBLER __BSD_VISIBLE)
    target_compile_options(cas3_math PRIVATE -Os -std=c99 -fno-gnu89-inline
        -fno-builtin)
    # Keep the archive and the same numerical options. The compact SH
    # link can reuse epilogues and literal pools across library boundaries.
    # Use the compiler's own LTO-aware archive tools for this target only.
    if(CAS3_MATH_IPO AND compact_calls AND EXISTS "${CMAKE_C_COMPILER_AR}"
       AND EXISTS "${CMAKE_C_COMPILER_RANLIB}")
        message(STATUS "CAS3: using local OpenLibm in SH LTO")
        set_property(TARGET cas3_math PROPERTY INTERPROCEDURAL_OPTIMIZATION TRUE)
        # Keep the production frames of these larger or sensitive units.
        # e_pow also defines an alias requested by libc in the test links.
        foreach(name e_pow e_sinh e_cosh e_log10 s_asinh s_tanh s_fmax s_fmin)
            set_source_files_properties("${ol}/src/${name}.c" PROPERTIES
                COMPILE_OPTIONS "-fno-lto;-ffunction-sections;-fdata-sections")
        endforeach()
        set_source_files_properties("${ol}/bsdsrc/b_tgamma.c" PROPERTIES
            COMPILE_OPTIONS "-fno-inline")
    else()
        message(STATUS "CAS3: using local sectioned OpenLibm")
        target_compile_options(cas3_math PRIVATE -ffunction-sections -fdata-sections)
    endif()
endfunction()

# GCC 13.2 for SH often duplicates the function epilogue at each
# sibling call. Suppress just that final pass during LTO, leaving
# direct tail recursion elimination (tailr1, tailr2) enabled.
option(CAS3_COMPACT_CALLS "Share SH function epilogues on GCC 13.2" ON)
if(CAS3_COMPACT_CALLS AND CMAKE_C_COMPILER_ID STREQUAL "GNU"
       AND CMAKE_C_COMPILER_VERSION VERSION_EQUAL "13.2.0"
       AND CMAKE_C_COMPILER MATCHES "sh-elf-gcc$")
    set(compact_calls TRUE)
endif()
cas3_compact_math()

# Total G1A file cap, including the 512-byte header, for every library,
# linker variant and test image. The limit is not an allocation.
file(STRINGS "${CMAKE_CURRENT_SOURCE_DIR}/g1a-limit.txt" image_limit LIMIT_COUNT 1)
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${CMAKE_CURRENT_SOURCE_DIR}/g1a-limit.txt")
math(EXPR rom "${image_limit}-512" OUTPUT_FORMAT HEXADECIMAL)
file(WRITE "${CMAKE_CURRENT_BINARY_DIR}/image-limit" "${image_limit}\n")

# GIII uses SH4 dynamic ROM mapping. Grow only the linker's upper bound,
# retaining gint's entry point, RAM layout and computed _srom. The output
# contains only occupied bytes. Never modify the SDK's shared linker script.
option(CAS3_STOCK_ROM "Use the SDK's original ROM size limit" OFF)
if(NOT CAS3_STOCK_ROM)
    get_target_property(stock Gint::Gint INTERFACE_LINK_DEPENDS)
    get_target_property(options Gint::Gint INTERFACE_LINK_OPTIONS)
    if(stock MATCHES "fx9860g[.]ld$" AND EXISTS "${stock}")
        set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${stock}")
        file(READ "${stock}" script)
        string(REGEX REPLACE "(rom[ \t]+\\(rx\\)[^\n]*0x00300200[^\n]*=[ \t]*)500k"
               "\\1${rom}" extended "${script}")
        if(NOT script STREQUAL extended)
            set(local "${CMAKE_CURRENT_BINARY_DIR}/cas3-giii.ld")
            file(GENERATE OUTPUT "${local}" CONTENT "${extended}")
            string(REPLACE "${stock}" "${local}" options "${options}")
            set_target_properties(Gint::Gint PROPERTIES
                INTERFACE_LINK_OPTIONS "${options}" INTERFACE_LINK_DEPENDS "${local}")
        endif()
    endif()
endif()

# Only this link's GCC/LTO subprocess sees the local assembler driver.
# The actual SH assembler supplies both layouts and the final object.
if(compact_calls)
    execute_process(COMMAND "${CMAKE_C_COMPILER}" -print-prog-name=as
        OUTPUT_VARIABLE pool_as OUTPUT_STRIP_TRAILING_WHITESPACE)
    get_filename_component(pool_as "${pool_as}" REALPATH)
    set(pool_bin "${CMAKE_CURRENT_BINARY_DIR}/pool-tools")
    if(NOT EXISTS "${pool_as}" OR NOT EXISTS "${CMAKE_NM}" OR NOT EXISTS "${CMAKE_OBJCOPY}")
        message(FATAL_ERROR "Missing SH assembler, nm or objcopy")
    endif()
    configure_file(pool620.py "${pool_bin}/as" @ONLY)
    execute_process(COMMAND chmod +x "${pool_bin}/as")
endif()

set(LUMA_VERSION "7.55")
function(plugin name)
    add_executable(${name} ${ARGN} ${ENGINE})
    # SH GCC 13: keep the program's entry routines out of gint's
    # special .text.entry. Use the same size options for the LTO step.
    # SH GCC 13.2 code-size tuning. Keep the same passes at compile and LTO time.
    set(size_flags -Os -flto -fno-move-loop-invariants -fno-guess-branch-probability
        -fno-tree-loop-optimize -fno-ipa-ra -fno-tree-switch-conversion
        -fno-tree-sra -fno-branch-count-reg -fno-caller-saves -fno-tree-dominator-opts
        -mbranch-cost=1 -fno-tree-tail-merge -fno-tree-ch)
    if(compact_calls)
        # Keep common branches close on SH and limit the effect of
        # long jumps. Restrict size tuning to the measured GCC build.
        list(APPEND size_flags -fno-inline-small-functions -fno-ipa-sra -fno-early-inlining -flto-partition=none
            -freorder-blocks-algorithm=stc --param=max-inline-insns-single=120)
    endif()
    target_include_directories(${name} PRIVATE "${S}" "${CMAKE_CURRENT_BINARY_DIR}")
    target_compile_definitions(${name} PRIVATE CAS_GIII)
    target_compile_options(${name} PRIVATE -std=c11 -g -Wall -Wextra ${size_flags}
        -fdata-sections)
    target_link_options(${name} PRIVATE ${size_flags} -Wl,--gc-sections)
    if(compact_calls)
        target_link_options(${name} PRIVATE -fdisable-tree-tailc "-B${pool_bin}/")
        set_property(TARGET ${name} APPEND PROPERTY LINK_DEPENDS "${pool_bin}/as")
    endif()
    if(TARGET cas3_math)
        target_link_libraries(${name} PRIVATE cas3_math)
    endif()
    target_link_libraries(${name} PRIVATE Gint::Gint)
    set(label "${name}")
    set(icon "cas")
    if("${name}" STREQUAL "CAS3")
        set(label "Luma")
        set(icon "luma")
    endif()
    string(TOUPPER "${label}" internal)
    generate_g1a(TARGET ${name} NAME "${label}" INTERNAL "@${internal}"
        VERSION "0${LUMA_VERSION}.0001" ICON "${ROOT}/assets/${icon}.png"
        OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/${name}.g1a")
endfunction()

plugin(CAS3 ${S}/main.c ${S}/formkey.c ${S}/ui/mathview.c ${S}/ui/symbols.c
    ${S}/ui/menu65.c ${S}/ui/settings612.c ${S}/ui/axis66.c ${S}/ui/history.c ${S}/ui/plotview.c ${S}/ui/templates.c ${S}/ui/entry67.c ${S}/ui/graphform67.c ${GRAPHS})

target_sources(CAS3 PRIVATE ${S}/ui/journal715.c ${S}/ui/archive716.c)
target_compile_definitions(CAS3 PRIVATE LUMA_SAVE LUMA_VERSION="${LUMA_VERSION}")
