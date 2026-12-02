#!/usr/bin/env bash
# Standalone Lean 4.35.0 verification script for Zk1ComposedSoundness.lean.
# Uses prebuilt Mathlib .olean packages as read-only inputs and cleans up temporary .olean scratch on exit.
set -euo pipefail

cd "$(dirname "$0")"
work_dir="$(pwd -P)"
md_root="${MINIDREGG_ROOT:-$HOME/dev/minidregg}"
lean_bin="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}"
target_file="$work_dir/Zk1ComposedSoundness.lean"
build_dir="$work_dir/build"

cleanup() {
    rm -rf "$build_dir"
}
trap cleanup EXIT

export PYTHONDONTWRITEBYTECODE=1 GIT_OPTIONAL_LOCKS=0
before_md="$(git -C "$md_root" status --short | shasum -a 256 | cut -d' ' -f1)"

python3 - "$target_file" <<'PY'
from pathlib import Path
import re, sys

src = Path(sys.argv[1]).read_text()
code = re.sub(r'/\-.*?\-/|--[^\n]*', '', src, flags=re.S)
forbidden = re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide)\b', code)
if forbidden:
    raise SystemExit(f"Forbidden token found in Lean source: {forbidden.group(0)}")
pins = re.findall(r'#guard_msgs \(whitespace := lax\) in #print axioms (\w+)', code)
assert len(pins) >= 16 and len(pins) == code.count('#print axioms'), (len(pins), code.count('#print axioms'))
print(f"Static hygiene OK: {len(src.splitlines())} lines, {len(pins)} pinned #print axioms checks, 0 forbidden tokens")
PY

mkdir -p "$build_dir"
pkg_dirs=("$md_root"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$build_dir:$(IFS=:; echo "${pkg_dirs[*]}")"

"$lean_bin" --version
"$lean_bin" -DwarningAsError=true -o "$build_dir/Zk1ComposedSoundness.olean" "$target_file"
echo "Kernel verification OK: Zk1ComposedSoundness.lean compiled cleanly with -DwarningAsError=true"

after_md="$(git -C "$md_root" status --short | shasum -a 256 | cut -d' ' -f1)"
if [[ "$before_md" != "$after_md" ]]; then
    echo "ERROR: read-only package root status changed!" >&2
    exit 1
fi
echo "Read-only package root unchanged ($after_md); cleaning temporary build directory."
