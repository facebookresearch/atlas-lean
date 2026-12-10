#!/usr/bin/env bash
# Temporary shim: this script moved to scripts/checks/check_health.sh. Run, it runs the moved script with the same
# arguments. This file goes, with the other shims, once every caller has moved (scripts/README.md, "Temporary shims").
exec bash "$(dirname "${BASH_SOURCE[0]}")/checks/check_health.sh" "$@"
