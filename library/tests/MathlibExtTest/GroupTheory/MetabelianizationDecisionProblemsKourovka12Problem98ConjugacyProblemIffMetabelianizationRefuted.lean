/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98ConjugacyProblemIffMetabelianizationRefuted

/-!
# A separation of conjugacy problems with both word problems solvable

For the witness to the refutation, conjugacy with the identity decides one word problem.
The equivalence of word problems then gives the other decision procedure.
-/

namespace MathlibExtTest.GroupTheory
namespace
  MetabelianizationDecisionProblemsKourovka12Problem98ConjugacyProblemIffMetabelianizationRefuted

open MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted

private theorem word_of_conjugacy {n : ℕ} {R : Subgroup (FreeGroup (Fin n))}
    (h : ConjugacyProblemSolvable R) : WordProblemSolvable R := by
  classical
  unfold ConjugacyProblemSolvable at h
  have f : Computable fun w : List (Fin n × Bool) => (([] : List (Fin n × Bool)), w) :=
    (Computable.const []).pair Computable.id
  apply (h.decide.comp f).computablePred.of_eq
  intro w
  simp [← FreeGroup.one_eq_mk, -FreeGroup.inv_mk]

example : ∃ (n : ℕ) (R : Subgroup (FreeGroup (Fin n))), R.Normal ∧ IsRecursivelyEnumerable R ∧
    WordProblemSolvable R ∧ WordProblemSolvable ⁅R, R⁆ ∧
    ((ConjugacyProblemSolvable R ∧ ¬ConjugacyProblemSolvable ⁅R, R⁆) ∨
      (ConjugacyProblemSolvable ⁅R, R⁆ ∧ ¬ConjugacyProblemSolvable R)) := by
  by_contra h
  apply conjugacyProblemIffMetabelianization_refuted
  intro n R hn hr
  have hw := wordProblemIffMetabelianization_holds n R hn hr
  constructor
  · intro hc
    by_contra hd
    have hR := word_of_conjugacy hc
    exact h ⟨n, R, hn, hr, hR, hw.mp hR, Or.inl ⟨hc, hd⟩⟩
  · intro hd
    by_contra hc
    have hD := word_of_conjugacy hd
    exact h ⟨n, R, hn, hr, hw.mpr hD, hD, Or.inr ⟨hd, hc⟩⟩

end MetabelianizationDecisionProblemsKourovka12Problem98ConjugacyProblemIffMetabelianizationRefuted
end MathlibExtTest.GroupTheory
