import Lake
open Lake DSL
package «proof-verifier» where
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.0"
@[default_target]
lean_lib «ProofVerifier» where
