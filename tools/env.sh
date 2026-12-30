# Source in Ubuntu. Keep the existing C compiler first, then the C++ tools.
export CASROOT="${CASROOT:-$HOME/.local/share/cas9860-sdk}"
export PATH="$CASROOT/emulator/bin:$CASROOT/prefix/bin:$CASROOT/cxx/bin:$CASROOT/prefix/usr/bin:$PATH"
export LD_LIBRARY_PATH="$CASROOT/prefix/usr/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
