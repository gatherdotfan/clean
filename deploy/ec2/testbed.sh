#!/bin/sh
# Sweep one archived range offline. See --help for inputs and the output layout.
exec python3 "$(dirname "$0")/testbed.py" "$@"
