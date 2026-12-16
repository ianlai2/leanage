import Lake
open Lake DSL
package «proof-verifier» where
require mathlib from git "https://github.com/leanprover-community/mathlib4.git"
@[default_target]
lean_lib «ProofVerifier» where
