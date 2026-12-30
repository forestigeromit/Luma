#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source tools/env.sh

for tool in fxsdk sh-elf-gcc sh-elf-nm cmake make python3; do
    command -v "$tool" >/dev/null || { echo "Missing tool: $tool" >&2; exit 1; }
done

(cd cas3 && fxsdk build-fx "-j${JOBS:-4}")
elf=cas3/build-fx/CAS3
image=$elf.g1a
entry=$(sh-elf-nm "$elf" | awk '$3 == "_start" {print $1}')
limit=$(<cas3/g1a-limit.txt)
bytes=$(stat -c %s "$image")
if [[ $entry != 00300200 ]] || (( bytes <= 512 || bytes > limit )); then
    echo "Invalid G1A: entry $entry, size $bytes (limit $limit)" >&2
    exit 1
fi
mkdir -p dist
cp "$image" dist/Luma.g1a
echo "dist/Luma.g1a ($bytes bytes)"
sha256sum dist/Luma.g1a
