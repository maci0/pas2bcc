#!/bin/sh
# C lint gate (exit 1 on findings): clang-format (<c_root>/.clang-format), cppcheck (<c_root>/cppcheck.supp), gcc syntax check.
# Usage: lint-c.sh [PROJECT_ROOT]
# Env: PAS2BCC_ROOT (default: arg 1 or walk up for pas2bcc.toml/rebrew-project.toml),
#      PAS2BCC_C_ROOT (<root>/src/c), PAS2BCC_C_SUBDIRS ("game render ui"), PAS2BCC_C_DEFINES (newline-separated -D sets).
set -eu
if [ "${1:-}" != "" ]; then
    root=$1
elif [ "${PAS2BCC_ROOT:-}" != "" ]; then
    root=$PAS2BCC_ROOT
else
    root=$(pwd)
    while [ ! -f "$root/pas2bcc.toml" ] && [ ! -f "$root/rebrew-project.toml" ]; do
        [ "$root" = / ] && { echo "pas2bcc.toml or rebrew-project.toml not found above $(pwd)" >&2; exit 1; }
        root=$(dirname "$root")
    done
fi
c="${PAS2BCC_C_ROOT:-$root/src/c}"
if [ ! -d "$c" ]; then
    echo "C directory not found: $c" >&2
    exit 1
fi
subdirs="${PAS2BCC_C_SUBDIRS:-game render ui}"
set --
for d in $subdirs; do
    if [ -d "$c/$d" ]; then
        set -- "$@" "$c/$d"
    fi
done
if [ "$#" -eq 0 ]; then
    set -- "$c"
fi
status=0
{ find "$@" -name '*.c' -print0; find "$c" -name '*.h' -print0; } | xargs -0 -r clang-format --dry-run -Werror --style="file:$c/.clang-format" || status=1
find "$@" -name '*.c' -print0 | xargs -0 -r cppcheck -q -j 4 --std=c89 --language=c -I "$c" -I "$c/include" --enable=warning,style,portability \
    --suppressions-list="$c/cppcheck.supp" --error-exitcode=1 || status=1
defines=${PAS2BCC_C_DEFINES:-"
SPLICE
ENGLISH
ENGLISH -DSPLICE
ENGLISH -DHD -DSPLICE"}
printf '%s\n' "$defines" | while IFS= read -r define; do
    set -f
    # shellcheck disable=SC2086 # multi-flag define sets (e.g. "ENGLISH -DSPLICE") intentionally split
    find "$@" -name '*.c' -print0 | xargs -0 -r -n 1 -P 4 gcc -fsyntax-only -std=c99 -Wall -Wextra -Wdeclaration-after-statement -Werror \
        -Wno-unused-parameter -Wno-unknown-pragmas -Wno-int-to-pointer-cast -Wno-pointer-to-int-cast \
        ${define:+-D$define} -I "$c" -I "$c/include" || exit 1
    set +f
done || status=1
exit $status
