import Lake
open Lake DSL

package mixed_dr where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target] lean_lib MixedDR
