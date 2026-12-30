/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.UnsolvableConjugacyProblem
import Mathlib.GroupTheory.PresentedGroup

/-!
# Tests for the unsolvable conjugacy problem

* Some finite presentation presents a group in which no algorithm decides whether the images of
  two words are conjugate, with conjugacy stated by `IsConj` in the presented group.
* The presentation with no generators and no relators has a solvable conjugacy problem and a
  solvable word problem.
-/

namespace MathlibExtTest.UnsolvableConjugacyProblem

open MathlibExt.GroupTheory.UnsolvableConjugacyProblem
open MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted
  (WordProblemSolvable ConjugacyProblemSolvable)

/-- Some finite presentation presents a group in which no algorithm decides whether the images of
two words are conjugate. -/
example : ∃ (n : ℕ) (rels : Set (FreeGroup (Fin n))), rels.Finite ∧
    ¬ComputablePred fun wv : List (Fin n × Bool) × List (Fin n × Bool) =>
      IsConj (PresentedGroup.mk rels (FreeGroup.mk wv.1))
        (PresentedGroup.mk rels (FreeGroup.mk wv.2)) := by
  obtain ⟨n, rels, hfin, h⟩ := exists_finite_not_conjugacyProblemSolvable
  refine ⟨n, rels, hfin, fun hc => h ?_⟩
  unfold ConjugacyProblemSolvable
  refine hc.of_eq fun wv => ?_
  rw [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective rels c
    refine ⟨u, ?_⟩
    rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_mul, map_mul, map_inv, map_inv, hc,
      mul_inv_cancel]
  · rintro ⟨u, hu⟩
    refine ⟨PresentedGroup.mk rels u, ?_⟩
    rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_inv_eq_one] at hu
    exact hu

/-- The presentation with no generators and no relators has a solvable conjugacy problem. -/
private theorem conjugacyProblemSolvable_empty :
    ConjugacyProblemSolvable (Subgroup.normalClosure (∅ : Set (FreeGroup (Fin 0)))) := by
  unfold ConjugacyProblemSolvable
  refine ComputablePred.of_eq (p := fun _ => True) ?_ fun wv => ?_
  · exact Computable.computablePred (Computable.const true)
  · refine ⟨fun _ => ⟨1, ?_⟩, fun _ => trivial⟩
    convert (Subgroup.normalClosure (∅ : Set (FreeGroup (Fin 0)))).one_mem using 2
    exact Subsingleton.elim _ _

/-- The presentation with no generators and no relators has a solvable word problem. -/
example : WordProblemSolvable (Subgroup.normalClosure (∅ : Set (FreeGroup (Fin 0)))) :=
  wordProblemSolvable_of_conjugacyProblemSolvable conjugacyProblemSolvable_empty

end MathlibExtTest.UnsolvableConjugacyProblem
