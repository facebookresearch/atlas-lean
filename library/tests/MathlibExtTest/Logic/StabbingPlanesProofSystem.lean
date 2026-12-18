/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.StabbingPlanesProofSystem

open MathlibExt.Logic.StabbingPlanesProofSystemWanted

/-- The system `0 ≥ 1` in no variables. -/
def zeroGeOne : Finset ((Fin 0 → ℤ) × ℤ) := {(fun _ => 0, 1)}

-- The single leaf refutes `0 ≥ 1`: both box weights are zero and its one inequality has weight 1.
example : (stabbing_planes_refutation 0 zeroGeOne).1.1 (SPTree.leaf zeroGeOne) := by
  show rootIneqs (SPTree.leaf zeroGeOne) = zeroGeOne ∧ _
  refine ⟨rfl, ?_⟩
  show ∃ w0 w1 : Fin 0 → ℝ, ∃ wS : ↥zeroGeOne → ℝ, _
  refine ⟨0, 0, fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun _ => zero_le_one,
    fun i => i.elim0, ?_⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero, neg_zero, zero_add, one_mul, ge_iff_le]
  rw [Finset.sum_coe_sort zeroGeOne (fun x => (x.2 : ℝ))]
  simp [zeroGeOne]

example : (stabbing_planes_refutation 0 zeroGeOne).1.2.1 (SPTree.leaf zeroGeOne) = 1 := rfl

example : (stabbing_planes_refutation 0 zeroGeOne).1.2.2.1 (SPTree.leaf zeroGeOne) = 0 := rfl

example : (stabbing_planes_refutation 0 zeroGeOne).1.2.2.2 (SPTree.leaf zeroGeOne) = 0 := rfl

example :
    (stabbing_planes_refutation 0 zeroGeOne).1.2.1
      (SPTree.node zeroGeOne 0 0 (SPTree.leaf ∅) (SPTree.leaf ∅)) = 3 := rfl

#print axioms stabbing_planes_refutation
