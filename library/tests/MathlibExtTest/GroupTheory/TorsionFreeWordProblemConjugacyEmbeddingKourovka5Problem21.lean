/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TorsionFreeWordProblemConjugacyEmbeddingKourovka5Problem21

open MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted
open MathlibExt.GroupTheory.TorsionFreeWordProblemConjugacyEmbeddingKourovka5Problem21Wanted

-- A quotient by all words is trivial, so its conjugacy problem is solvable.
private theorem conjugacyProblemTop (n : ℕ) :
    ConjugacyProblemSolvable (⊤ : Subgroup (FreeGroup (Fin n))) :=
  ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, by funext; simp⟩

-- Without generators the group is trivial and embeds in itself, so a counterexample needs at least
-- one generator.
example : ∃ (n : ℕ) (M : Subgroup (FreeGroup (Fin n))) (_ : M.Normal), 0 < n ∧
    (∀ g : FreeGroup (Fin n) ⧸ M, g ≠ 1 → ¬ IsOfFinOrder g) ∧ WordProblemSolvable M ∧
      ∀ (m : ℕ) (N : Subgroup (FreeGroup (Fin m))) (_ : N.Normal), ConjugacyProblemSolvable N →
        ∀ f : FreeGroup (Fin n) ⧸ M →* FreeGroup (Fin m) ⧸ N, ¬ Function.Injective f := by
  by_contra h
  refine torsionFreeSolvableWordProblemEmbeds_refuted fun n M hM ht hw => ?_
  by_contra hM'
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl : M = ⊤ := Subsingleton.elim _ _
    exact hM' ⟨0, ⊤, hM, conjugacyProblemTop 0, MonoidHom.id _, Function.injective_id⟩
  · exact h ⟨n, M, hM, hn, ht, hw, fun m N hN hc f hf => hM' ⟨m, N, hN, hc, f, hf⟩⟩

-- A group embeds in itself, so some finitely generated torsion-free group has a solvable word
-- problem and an unsolvable conjugacy problem.
example : ∃ (n : ℕ) (M : Subgroup (FreeGroup (Fin n))) (_ : M.Normal),
    (∀ g : FreeGroup (Fin n) ⧸ M, g ≠ 1 → ¬ IsOfFinOrder g) ∧ WordProblemSolvable M ∧
      ¬ ConjugacyProblemSolvable M := by
  by_contra! h
  exact torsionFreeSolvableWordProblemEmbeds_refuted fun n M hM ht hw =>
    ⟨n, M, hM, h n M hM ht hw, MonoidHom.id _, Function.injective_id⟩
