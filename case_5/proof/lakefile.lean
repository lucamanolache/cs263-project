import Lake
open Lake DSL

require aeneas from git
  "https://github.com/AeneasVerif/aeneas.git" / "backends" / "lean"

package «lean-verify» {}

@[default_target]
lean_lib «LeanVerify» {}
