#!/bin/sh
# Invoke from the lean/ directory of double-factorial-powers.
# The two source files are read next to this script.
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
lake env sh -ec '
  dir=$1
  build=$2
  lean --version
  lean -R "$dir" -DwarningAsError=true -o "$build/ShiftNonsquare.olean" "$dir/ShiftNonsquare.lean"
  LEAN_PATH="$build:$LEAN_PATH" lean -DwarningAsError=true "$dir/ShiftSearch.lean"
' sh "$src" "$build"
