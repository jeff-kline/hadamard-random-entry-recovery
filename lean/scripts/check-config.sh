#!/usr/bin/env bash
# Until the module migration is complete, the package-level switch must precede
# the first TOML table. A misplaced key previously risked a multi-million-line log.
set -eu
if ! awk '
  /^[[:space:]]*\[/ { exit }
  /^[[:space:]]*allowNonModules[[:space:]]*=[[:space:]]*true[[:space:]]*(#.*)?$/ { ok=1 }
  END { exit !ok }
' lakefile.toml; then
  echo "Keep allowNonModules = true at package scope in lean/lakefile.toml before building." >&2
  exit 1
fi
