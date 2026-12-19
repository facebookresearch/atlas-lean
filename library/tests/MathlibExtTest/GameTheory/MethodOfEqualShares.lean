/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MethodOfEqualShares
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Method of Equal Shares tests

Concrete elections test tied selections, a nonempty output smaller than its budget,
and empty ballots. Payment and cardinality corollaries use the existence and priceability theorem.

Sources: D. Peters and P. Skowron, *Proportionality and the Limits of Welfarism*, EC 2020,
arXiv:1911.11747 (Rule X and priceability); D. Peters, G. Pierczyński and P. Skowron,
*Proportional Participatory Budgeting with Additive Utilities*, NeurIPS 2021,
arXiv:2008.13276 (Method of Equal Shares).
-/

namespace MathlibExtTest.GameTheory.MethodOfEqualShares

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
open scoped BigOperators

private def tiedBallots (_ : Fin 4) : Finset (Fin 3) := {0, 1}

private theorem tied_price (c : Fin 3) (hc : c = 0 ∨ c = 1) :
    IsMESPrice tiedBallots (fun _ => 1 / 4) c (1 / 4) := by
  constructor
  · norm_num [IsMESPrice, tiedBallots, hc, Fin.sum_univ_succ]
  · intro r hr
    have heq := hr.2
    have hm : min (1 / 4 : ℝ) r = 1 / 4 := by
      rcases hc with rfl | rfl <;>
        norm_num [tiedBallots, Fin.sum_univ_succ] at heq <;> linarith
    rw [← hm]
    exact min_le_right _ _

private theorem tied_step (c : Fin 3) (hc : c = 0 ∨ c = 1) :
    IsMESStep tiedBallots ∅ (fun _ => 1 / 4) c (1 / 4) := by
  refine ⟨by simp, ?_, tied_price c hc, ?_⟩
  · rcases hc with rfl | rfl <;>
      norm_num [IsMESAffordable, tiedBallots, Fin.sum_univ_succ]
  · intro d _ hd r hr
    have hdc : d = 0 ∨ d = 1 := by
      fin_cases d
      · exact Or.inl rfl
      · exact Or.inr rfl
      · norm_num [IsMESAffordable, tiedBallots, Fin.sum_univ_succ] at hd
    exact (tied_price d hdc).2 hr.1

private theorem tied_output (c : Fin 3) (hc : c = 0 ∨ c = 1) :
    IsMESOutput tiedBallots 1 {c} := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · have hi : IsMESRun tiedBallots 1 ∅ (fun _ => 1 / 4) := by
      convert IsMESRun.initial (A := tiedBallots) (k := 1) using 1
      norm_num
    have h := IsMESRun.step hi (tied_step c hc)
    rcases hc with rfl | rfl <;>
      simpa [tiedBallots, Fintype.card_fin] using h
  · intro d _
    norm_num [IsMESAffordable, Fin.sum_univ_succ]

example : IsMESOutput tiedBallots 1 {0} ∧ IsMESOutput tiedBallots 1 {1} ∧
    ({0} : Finset (Fin 3)) ≠ {1} := by
  exact ⟨tied_output 0 (Or.inl rfl), tied_output 1 (Or.inr rfl), by decide⟩

example : ∃ (p : ℝ) (payment : Fin 4 → Fin 3 → ℝ), 0 < p ∧
    (∑ i, payment i 0) = p ∧ (∑ i, payment i 1) = 0 := by
  obtain ⟨p, payment, hp, _, _, _, hselected, hunselected, _⟩ :=
    ((exists_isMESOutput_and_priceable tiedBallots 1 (by decide) (by decide)).2
      {0} (tied_output 0 (Or.inl rfl))).2.1
  exact ⟨p, payment, hp, hselected 0 (by simp), hunselected 1 (by decide)⟩

private def singleBallots (_ : Fin 4) : Finset (Fin 3) := {0}

private theorem single_output : IsMESOutput singleBallots 2 {0} := by
  have hprice : IsMESPrice singleBallots (fun _ => 1 / 2) 0 (1 / 4) := by
    constructor
    · norm_num [singleBallots, Fin.sum_univ_succ]
    · intro r hr
      have heq := hr.2
      norm_num [singleBallots, Fin.sum_univ_succ] at heq
      have hm : min (1 / 2 : ℝ) r = 1 / 4 := by linarith
      rw [← hm]
      exact min_le_right _ _
  have hstep : IsMESStep singleBallots ∅ (fun _ => 1 / 2) 0 (1 / 4) := by
    refine ⟨by simp, ?_, hprice, ?_⟩
    · norm_num [IsMESAffordable, singleBallots, Fin.sum_univ_succ]
    · intro d _ hd r hr
      have hd0 : d = 0 := by
        fin_cases d
        · rfl
        · norm_num [IsMESAffordable, singleBallots, Fin.sum_univ_succ] at hd
        · norm_num [IsMESAffordable, singleBallots, Fin.sum_univ_succ] at hd
      subst d
      exact hprice.2 hr.1
  refine ⟨fun _ => 1 / 4, ?_, ?_⟩
  · have hi : IsMESRun singleBallots 2 ∅ (fun _ => 1 / 2) := by
      convert IsMESRun.initial (A := singleBallots) (k := 2) using 1
      norm_num
    have h := IsMESRun.step hi hstep
    convert h using 1 <;> norm_num [singleBallots, Fintype.card_fin]
  · intro c hc
    have hc0 : c ≠ 0 := by simpa using hc
    norm_num [IsMESAffordable, singleBallots, hc0, Fin.sum_univ_succ]

example : ∃ W : Finset (Fin 3), IsMESOutput singleBallots 2 W ∧
    W.Nonempty ∧ W.card < 2 := by
  exact ⟨{0}, single_output, by simp, by simp⟩

example : ∃ W : Finset (Fin 3), IsMESOutput tiedBallots 2 W ∧ W.card ≤ 2 := by
  obtain ⟨W, hW⟩ := (exists_isMESOutput_and_priceable tiedBallots 2 (by decide) (by decide)).1
  exact ⟨W, hW, ((exists_isMESOutput_and_priceable tiedBallots 2
    (by decide) (by decide)).2 W hW).1⟩

example : ∃ W : Finset (Fin 3), IsMESOutput (fun _ : Fin 4 => ∅) 2 W ∧ W = ∅ := by
  obtain ⟨W, hW⟩ := (exists_isMESOutput_and_priceable (fun _ : Fin 4 => (∅ : Finset (Fin 3)))
    2 (by decide) (by decide)).1
  exact ⟨W, hW, ((exists_isMESOutput_and_priceable (fun _ : Fin 4 => (∅ : Finset (Fin 3)))
    2 (by decide) (by decide)).2 W hW).2.2 (fun _ => rfl)⟩

end MathlibExtTest.GameTheory.MethodOfEqualShares
