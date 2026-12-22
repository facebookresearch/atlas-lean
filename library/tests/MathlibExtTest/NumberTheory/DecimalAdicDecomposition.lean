/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DecimalAdicDecomposition

open MathlibExt.NumberTheory

private instance dadTestInst1 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The constant family `7` is a decimal-adic integer. -/
example : (fun n ↦ (7 : ZMod (10 ^ n))) ∈ decimalAdicIntegers :=
  fun _ _ _ ↦ map_ofNat _ 7

/-- The isomorphism sends `1` to `1`. -/
example : decimalAdicEquiv (1 : decimalAdicIntegers) = 1 := map_one _

#print axioms decimalAdicEquiv
#print axioms decimalAdic_nontrivial_idempotent
#print axioms decimalAdicEquiv_residues
