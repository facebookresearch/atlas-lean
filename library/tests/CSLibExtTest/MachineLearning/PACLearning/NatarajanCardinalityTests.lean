/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.NatarajanCardinality

/-! # Tests for Natarajan's cardinality bound -/

namespace CSLibExtTest.MachineLearning.PACLearning.NatarajanCardinality

open Cslib.MachineLearning.PACLearning

-- The empty domain and a single label: even the full class has bound `0 ^ 0 * 1 ^ 0 = 1`.
example : (Set.univ : ConceptClass (Fin 0) (Fin 1)).ncard ≤ 1 := by
  have hd : NDimLE (Set.univ : ConceptClass (Fin 0) (Fin 1)) 0 := by
    intro s hs
    have := s.card_le_univ
    simp [hs] at this
  refine (natarajan_cardinality_bound (Set.univ : ConceptClass (Fin 0) (Fin 1)) 0 (by simp)
    ⟨hd, fun _ _ => Nat.zero_le _⟩).trans ?_
  simp

-- Three labels on one point: dimension one, since the constant zero and one concepts disagree.
example : (Set.univ : ConceptClass (Fin 1) (Fin 3)).ncard ≤ 9 := by
  have hd : IsLeast {m : ℕ | NDimLE (Set.univ : ConceptClass (Fin 1) (Fin 3)) m} 1 := by
    constructor
    · intro s hs
      have := s.card_le_univ
      simp [hs] at this
    · intro m hm
      apply Nat.one_le_iff_ne_zero.mpr
      rintro rfl
      exact absurd (nDimLE_zero _ hm (fun _ => 0) (fun _ => 1)
        (Set.mem_univ _) (Set.mem_univ _) 0) (by decide)
  refine (natarajan_cardinality_bound (Set.univ : ConceptClass (Fin 1) (Fin 3)) 1
    (by simp) hd).trans ?_
  rw [Fintype.card_fin, Fintype.card_fin]
  decide

end CSLibExtTest.MachineLearning.PACLearning.NatarajanCardinality

#print axioms Cslib.MachineLearning.PACLearning.natarajan_cardinality_bound
