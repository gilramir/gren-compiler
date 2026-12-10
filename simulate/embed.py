#!/usr/bin/env python3
"""Writes src/Terminal/SimulateRunner.geng from simulate/geng_simulate.js
(geng-lang docs/m4-simulation.md §SM14), so that the compiler carries
geng simulate's runner, as Geng.Beam.Runtime carries the BEAM's Erlang.
`--check` writes nothing, and exits 1 if the module is not what this would
write: geng-lang's harness/simulation/check.sh runs it."""
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
source = (here / "geng_simulate.js").read_text()
target = here.parent / "src" / "Terminal" / "SimulateRunner.geng"


def literal(text: str) -> str:
    out = []
    for ch in text:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


module = f'''module Terminal.SimulateRunner exposing (runner)

{{-| `geng simulate`'s runner, which it writes beside the program it built with
`--simulate` and starts with node (geng-lang `m4-simulation.md` §SM14).

**This module is generated.** `simulate/embed.py` writes it from
`simulate/geng_simulate.js`, and `embed.py --check` holds it to that file.

@docs runner

-}}


{{-| The runner's file name, and its text. -}}
runner : {{ name : String, text : String }}
runner =
    {{ name = "geng_simulate.js"
    , text =
        {literal(source)}
    }}
'''

if "--check" in sys.argv:
    if not target.exists() or target.read_text() != module:
        print(f"{target} is not what simulate/embed.py writes from geng_simulate.js: run it")
        sys.exit(1)
    sys.exit(0)
target.write_text(module)
