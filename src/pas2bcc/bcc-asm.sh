#!/bin/sh
# Run inside the Borland C++ 3.1 container: bcc-asm.sh SOURCE.c FLAGS...
# Compiles with -S and copies SRC.ASM and the compiler's output back to /work as <stem>.asm and <stem>.log.
set -eu
src=$1; shift
for arg in "$@"; do
    case "$arg" in
        *[!A-Za-z0-9_./:+=-]*)
            echo "bcc-asm.sh: unsafe flag rejected: $arg" >&2
            exit 2
            ;;
    esac
done
sandbox=$(mktemp -d /tmp/bccasm.XXXXXX)
trap 'rm -rf "$sandbox"' EXIT
bcc_root="${BCC_ROOT:-/opt/bcc3.1dm}"
cp -R "$bcc_root"/. "$sandbox"/
cp "/work/$src" "$sandbox/SRC.C"
if [ -f /usr/local/lib/rebrew/wrapper-common.sh ]; then
    # shellcheck disable=SC1091
    . /usr/local/lib/rebrew/wrapper-common.sh
    rebrew_dosbox_run "$sandbox" "set INCLUDE=C:\\INCLUDE
C:\\BIN\\BCC.EXE -S $* SRC.C > C:\\bccout.txt"
else
    printf '%s\r\n' "set INCLUDE=C:\\INCLUDE" "C:\\BIN\\BCC.EXE -S $* SRC.C > C:\\bccout.txt" "exit" > "$sandbox/RUN.BAT"
    SDL_VIDEODRIVER=dummy SDL_AUDIODRIVER=dummy dosbox -noautoexec -c "mount c $sandbox" -c "c:" -c "RUN.BAT" >/dev/null 2>&1
fi
cp "$sandbox/BCCOUT.TXT" "/work/${src%.c}.log" 2>/dev/null || true
cp "$sandbox/SRC.ASM" "/work/${src%.c}.asm"
