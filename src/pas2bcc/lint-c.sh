#!/bin/sh
# Style and lint gate for C sources; exit 1 on any finding.
# Usage: lint-c.sh [PROJECT_ROOT]
#   clang-format: <c_root>/.clang-format
#   cppcheck: findings required for byte matching live in <c_root>/cppcheck.supp
#   gcc: compiles every unit as plain C under each define configuration
#
# Optional env vars:
#   PAS2BCC_ROOT       project root (fallback: arg 1, or walk up for pas2bcc.toml / rebrew-project.toml)
#   PAS2BCC_C_ROOT     C source root (default: <root>/src/c)
#   PAS2BCC_C_SUBDIRS  space-separated subdirs under c_root (default: "game render ui")
#   PAS2BCC_C_DEFINES  newline-separated gcc -D configurations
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
subdirs="${PAS2BCC_C_SUBDIRS:-game render ui}"
search_dirs=""
for d in $subdirs; do
    if [ -d "$c/$d" ]; then
        search_dirs="$search_dirs $c/$d"
    fi
done
if [ -z "$search_dirs" ]; then
    search_dirs="$c"
fi
# shellcheck disable=SC2086 # word splitting of directory list is intended
units=$(find $search_dirs -name '*.c' | sort)
headers=$(find "$c" -name '*.h' | sort)
status=0
# shellcheck disable=SC2086 # word splitting of the file lists is intended; paths have no spaces
clang-format --dry-run -Werror --style="file:$c/.clang-format" $units $headers || status=1
# shellcheck disable=SC2086
cppcheck -q -j 4 --std=c89 --language=c -I "$c" -I "$c/include" --enable=warning,style,portability \
    --suppressions-list="$c/cppcheck.supp" --error-exitcode=1 $units || status=1
defines=${PAS2BCC_C_DEFINES:-"
SPLICE
ENGLISH
ENGLISH -DSPLICE
ENGLISH -DHD -DSPLICE"}
printf '%s\n' "$defines" | while IFS= read -r define; do
    # shellcheck disable=SC2086
    printf '%s\n' $units | xargs -n 1 -P 4 gcc -fsyntax-only -std=c99 -Wall -Wextra -Wdeclaration-after-statement -Werror \
        -Wno-unused-parameter -Wno-unknown-pragmas -Wno-int-to-pointer-cast -Wno-pointer-to-int-cast \
        ${define:+-D$define} -I "$c" -I "$c/include" || exit 1
done || status=1
exit $status
