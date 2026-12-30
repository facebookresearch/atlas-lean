/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Perm.CentralizerCycleWreathProducts

/-! # Tests for permutation centralizers by cycle length -/

open Equiv Equiv.Perm

private abbrev Factors (μ : Multiset ℕ) :=
  (j : μ.toFinset) →
    (Fin (μ.count j.val) → Multiplicative (ZMod j.val)) ⋊[mulAutArrow]
      Perm (Fin (μ.count j.val))

-- An identity permutation contributes only singleton cycles, and none on the empty set.
example (n : ℕ) :
    Nonempty (Subgroup.centralizer ({1} : Set (Perm (Fin n))) ≃*
      Factors (Multiset.replicate n 1)) := by
  have h : (1 : Perm (Fin n)).partition.parts = Multiset.replicate n 1 := by
    simp [parts_partition]
  rw [← h]
  exact centralizer_mulEquiv_cycleWreathProducts 1

-- Both the two transpositions and the two fixed points can be interchanged.
example :
    let g : Perm (Fin 6) := swap 0 1 * swap 2 3
    Nonempty (Subgroup.centralizer {g} ≃* Factors {2, 2, 1, 1}) := by
  intro g
  have h : g.partition.parts = {2, 2, 1, 1} := by
    have hcycle := cycleType_swap_mul_swap_of_nodup
      (show ([0, 1, 2, 3] : List (Fin 6)).Nodup by decide)
    rw [parts_partition, ← sum_cycleType, show g.cycleType = {2, 2} from hcycle]
    decide
  rw [← h]
  exact centralizer_mulEquiv_cycleWreathProducts g
