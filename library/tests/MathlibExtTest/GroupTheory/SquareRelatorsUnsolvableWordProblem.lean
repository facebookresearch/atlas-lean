/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.GroupTheory.SquareRelatorsUnsolvableWordProblem
import MathlibExt.GroupTheory.FreeGroup.WordProblem

/-! # Tests for presentations with square relators -/

namespace MathlibExtTest.GroupTheory.SquareRelatorsUnsolvableWordProblem

open MathlibExt.GroupTheory.WordProblemSolvableShared
open MathlibExt.GroupTheory.SquareRelatorsUnsolvableWordProblemKourovka4Problem4Wanted

-- With no generators, the empty word is the only input, so the word problem is solvable.
private theorem emptyAlphabet {G : Type*} [Group G] (φ : FreeGroup (Fin 0) →* G) :
    WordProblemSolvable φ := by
  refine ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, ?_⟩
  funext w
  rw [Subsingleton.elim w []]
  simp [← FreeGroup.one_eq_mk]

-- The presentation with square relators therefore has at least one generator.
example :
    ∃ (n : ℕ) (R : Finset (FreeGroup (Fin n))), 0 < n ∧ (∀ r ∈ R, ∃ w, r = w ^ 2) ∧
      ¬ WordProblemSolvable (PresentedGroup.mk (R : Set (FreeGroup (Fin n)))) := by
  obtain ⟨n, R, hsq, hw⟩ := existsSquareRelatorPresentationUnsolvableWordProblem_holds
  refine ⟨n, R, Nat.pos_of_ne_zero ?_, hsq, hw⟩
  rintro rfl
  exact hw (emptyAlphabet _)

-- In the free group on two letters, it is decidable whether a word is `1` or the first letter.
example : ComputablePred fun w : Word 2 =>
    MonoidHom.id _ (FreeGroup.mk w) ∈ ({1, FreeGroup.of 0} : Set (FreeGroup (Fin 2))) :=
  computablePred_mem_of_finite Function.surjective_id (MetaMathlibExt.word_problem_solvable_id 2) _
    (Set.toFinite _)

private abbrev x : FreeGroup (Fin 1) := FreeGroup.of 0

-- One generator and no relators: the new group is the infinite dihedral group `⟨s, t | s², t²⟩`,
-- in which the product `s * t` has infinite order.
example (k : ℤ) (hk : k ≠ 0) : splitValue (∅ : Set (FreeGroup (Fin 1))) (x ^ k) ≠ 1 := by
  intro h
  have h1 := (splitValue_mem_closure_iff ∅ (x ^ k)).mp (h ▸ one_mem _)
  rw [PresentedGroup.mk_eq_one_iff, Subgroup.normalClosure_empty, Subgroup.mem_bot] at h1
  have h2 := congrArg
    (fun g => (FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) g).toAdd) h1
  exact hk (by simpa using h2)

-- One generator `x` and the relator `x²`: the finite central subgroup contains the value of `x²` but
-- not that of `x`, as `x` is nontrivial in the group of order two.
example : splitValue {x ^ 2} (x ^ 2) ∈ Subgroup.closure (splitValue {x ^ 2} '' {x ^ 2}) :=
  (splitValue_mem_closure_iff _ _).mpr (PresentedGroup.one_of_mem rfl)

example : splitValue {x ^ 2} x ∉ Subgroup.closure (splitValue {x ^ 2} '' {x ^ 2}) := by
  rw [splitValue_mem_closure_iff]
  have hrel : ∀ r ∈ ({x ^ 2} : Set (FreeGroup (Fin 1))),
      FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ZMod 2)) r = 1 := by
    rintro _ rfl
    rw [map_pow, FreeGroup.lift_apply_of]
    decide
  intro h
  have h1 := (PresentedGroup.toGroup.of hrel (x := 0)).symm.trans
    ((congrArg (PresentedGroup.toGroup hrel) h).trans (map_one _))
  exact absurd h1 (by decide)

end MathlibExtTest.GroupTheory.SquareRelatorsUnsolvableWordProblem
