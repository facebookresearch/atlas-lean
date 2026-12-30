/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.PerfectGraphPurePairOpenGardenProblem826
import Mathlib.Tactic.NormNum

/-!
# Pure pairs in complete and edgeless perfect graphs

The two graphs on eight vertices force the complete and anticomplete branches, respectively.
-/

namespace MathlibExtTest.GraphTheory.PerfectGraphPurePairOpenGardenProblem826

open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted
open MathlibExt.GraphTheory.PerfectGraphPurePairOpenGardenProblem826Wanted

private lemma edgelessPerfect : IsPerfect (⊥ : SimpleGraph (Fin 8)) := by
  intro S
  have he : (⊥ : SimpleGraph (Fin 8)).induce S = ⊥ := by ext; rfl
  rw [he]
  cases isEmpty_or_nonempty S with
  | inl h =>
    let instEmpty : IsEmpty S := h
    simp [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty, SimpleGraph.cliqueNum_of_isEmpty]
  | inr h =>
    let instNonempty : Nonempty S := h
    simp [SimpleGraph.chromaticNumber_bot, SimpleGraph.cliqueNum_bot]

private lemma completePerfect : IsPerfect (⊤ : SimpleGraph (Fin 8)) := by
  simpa using (lovasz_weak_perfect_graph_general (⊥ : SimpleGraph (Fin 8))).mp edgelessPerfect

example : ∃ A B : Finset (Fin 8), Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
    ∀ a ∈ A, ∀ b ∈ B, (⊤ : SimpleGraph (Fin 8)).Adj a b := by
  obtain ⟨ε, hε, h⟩ := perfectGraphsHaveLargePurePairs_holds (1 / 4) (by norm_num)
  obtain ⟨A, B, hd, hA, hB, hpure⟩ :=
    h (Fin 8) ⊤ completePerfect (by simp)
  have hp : 0 < ε * (Fintype.card (Fin 8) : ℝ) ^ (1 - 1 / 4 : ℝ) :=
    mul_pos hε (Real.rpow_pos_of_pos (by simp) _)
  have hAn : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hp.trans_le hA)
  have hBn : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hp.trans_le hB)
  refine ⟨A, B, hd, hAn, hBn, hpure.resolve_right ?_⟩
  intro hanti
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨b, hb⟩ := hBn
  exact hanti a ha b hb ((SimpleGraph.top_adj a b).mpr
    (fun he => Finset.disjoint_left.mp hd ha (he.symm ▸ hb)))

example : ∃ A B : Finset (Fin 8), Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
    ∀ a ∈ A, ∀ b ∈ B, ¬ (⊥ : SimpleGraph (Fin 8)).Adj a b := by
  obtain ⟨ε, hε, h⟩ := perfectGraphsHaveLargePurePairs_holds (1 / 4) (by norm_num)
  obtain ⟨A, B, hd, hA, hB, hpure⟩ :=
    h (Fin 8) ⊥ edgelessPerfect (by simp)
  have hp : 0 < ε * (Fintype.card (Fin 8) : ℝ) ^ (1 - 1 / 4 : ℝ) :=
    mul_pos hε (Real.rpow_pos_of_pos (by simp) _)
  have hAn : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hp.trans_le hA)
  have hBn : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hp.trans_le hB)
  refine ⟨A, B, hd, hAn, hBn, hpure.resolve_left ?_⟩
  intro hall
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨b, hb⟩ := hBn
  simpa using hall a ha b hb

end MathlibExtTest.GraphTheory.PerfectGraphPurePairOpenGardenProblem826
