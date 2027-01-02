/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BraidConjugacyProblemKourovka1Problem11
import MathlibExt.GroupTheory.BraidMonoid

/-! # Tests for the conjugacy problem in braid groups -/

open CoxeterMatrix CoxeterMatrix.ArtinMonoid
open MathlibExt.GroupTheory.BraidConjugacyProblemKourovka1Problem11Wanted

/-- The target proposition is proved. -/
example : braidConjugacyProblemSolvable := braidConjugacyProblemSolvable_holds

/-- Boundary case, not covered by the target: the braid group on three strands. -/
example : ComputablePred fun uv : List (Fin 2 × Bool) × List (Fin 2 × Bool) =>
    IsConj (braidOfWord 3 uv.1) (braidOfWord 3 uv.2) :=
  computablePred_isConj_braidOfWord 3

/-- The letters `(i, true)` and `(i, false)` represent inverse braids. -/
example (i : Fin 4) : braidOfWord 5 [(i, true), (i, false)] = 1 := by
  simp [braidOfWord]

/-- The braid relation, for words. -/
private theorem braid_word : braidOfWord 5 [(0, true), (1, true), (0, true)] =
    braidOfWord 5 [(1, true), (0, true), (1, true)] := by
  have h := congrArg (toArtinGroup (CoxeterMatrix.A 4))
    (of_mul_of_mul_of_A (i := (0 : Fin 4)) (j := 1) (by decide))
  simpa [braidOfWord, mul_assoc] using h

/-- The words `σ₁` and `σ₂` represent conjugate braids: `σ₁ σ₂` conjugates one to the other. -/
example : IsConj (braidOfWord 5 [(0, true)]) (braidOfWord 5 [(1, true)]) := by
  refine isConj_iff.2 ⟨braidOfWord 5 [(0, true), (1, true)], ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  have h := braid_word
  simp only [braidOfWord, FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Bool.cond_true, mul_one, mul_assoc] at h ⊢
  exact h

/-- The word `σ₁` and the empty word do not represent conjugate braids. -/
example : ¬ IsConj (braidOfWord 5 [(0, true)]) (braidOfWord 5 []) := by
  intro h
  have h' : toArtinGroup (CoxeterMatrix.A 4) (of _ 0) = toArtinGroup (CoxeterMatrix.A 4) 1 := by
    simpa [braidOfWord, isConj_one_left, ← FreeGroup.one_eq_mk] using h
  simpa using congrArg length (toArtinGroup_A_injective 4 h')
