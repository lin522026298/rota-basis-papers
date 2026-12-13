import Lake
open Lake DSL

package rotaSeries where
  requiresModuleSystem := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "07977d2921637684e9ecdf70fc1927570233637d"

@[default_target]
lean_lib RotaSeries
