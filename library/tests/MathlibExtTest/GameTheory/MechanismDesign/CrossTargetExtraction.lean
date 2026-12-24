/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CrossTargetExtraction
import Mathlib.Tactic

/-! # Per-bidder transfers under cross-target extraction

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definitions 15.6.5 and 15.6.7, pp. 281–282 and Theorem 15.6.9, pp. 282–283. The unequal, equal and empty-side calculations and the sharp two-bid test below are proved here. -/

open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.CrossTarget
open Finset Function

private lemma flat_target {I : Type*} [DecidableEq I] (S : Finset I) {a : ℝ} (ha : 0 ≤ a) :
    target S (fun _ => a) = a * S.card := by
  have opt := (side_certificate S (fun _ => a) 0 le_rfl).1
  have rev (p : ℝ) : RandomSampling.sampleRevenue S (fun _ => a) p =
      (if p ≤ a then p * S.card else 0) := by
    by_cases h : p ≤ a <;> simp [RandomSampling.sampleRevenue, h]
  apply le_antisymm
  · rcases opt.1 with h | ⟨p, eq⟩
    · exact h ▸ mul_nonneg ha (Nat.cast_nonneg _)
    · rw [← eq, rev]; split_ifs with h
      · exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
      · exact mul_nonneg ha (Nat.cast_nonneg _)
  · apply opt.2; right; exact ⟨a, by simp [rev]⟩

private def L : Finset (Fin 3) := {0, 1}
private def R : Finset (Fin 3) := {2}
private def bids : Fin 3 → ℝ := fun _ => 6

-- A split with two sixes against one six: the opposite monopoly *prices* are both six,
-- whereas the cross-target auction offers the two winners three each and rejects the singleton.
private lemma unequal_split : target L bids = 12 ∧ target Lᶜ bids = 6 ∧ ∀ i : Fin 3,
    (auction L).alloc bids i = ![1, 1, 0] i ∧ (auction L).pay bids i = ![3, 3, 0] i := by
  have sides : Lᶜ = R := by decide
  have back : Rᶜ = L := by decide
  have nL : L.card = 2 := by decide
  have nR : R.card = 1 := by decide
  have tL : target L bids = 12 := by
    unfold bids; rw [flat_target L (by norm_num : (0 : ℝ) ≤ 6), nL]; norm_num
  have tR : target R bids = 6 := by
    unfold bids; rw [flat_target R (by norm_num : (0 : ℝ) ≤ 6), nR]; norm_num
  have wL : customers L bids 6 = L := by
    have h := (side_certificate L bids 6 (by norm_num)).2.1
    exact Subset.antisymm h.1.1 (h.2 ⟨Subset.rfl, fun i _ => by norm_num [bids, nL]⟩)
  have wR : customers R bids 12 = ∅ := by
    have h := (side_certificate R bids 12 (by norm_num)).2.1.1
    by_contra no; obtain ⟨i, mem⟩ := nonempty_iff_ne_empty.mpr no
    have k := card_le_card h.1; rw [nR] at k
    have pos := card_pos.mpr (show (customers R bids 12).Nonempty from ⟨i, mem⟩)
    have sz : (customers R bids 12).card = 1 := by omega
    have le := h.2 i mem; norm_num [bids, sz] at le
  refine ⟨tL, sides ▸ tR, ?_⟩; intro i; by_cases h : i ∈ L
  · simp only [auction, ite_eq_left h, sides, tR, wL, nL]
    fin_cases i <;> norm_num [L] at *
  · simp only [auction, ite_eq_right h, sides, back, tL, wR, notMem_empty, ite_false]
    fin_cases i <;> norm_num [L] at *

-- Equal positive targets run *both* extractions. Equal reports in singleton sides each
-- win exactly at their respective asking price. The equal-bid expected revenue is not half.
example : let S : Finset (Fin 2) := {0}
    (∑ i, (auction S).pay (fun _ => 5) i) = 10 ∧ expected ![(5 : ℝ), 5] = 5 := by
  intro S; have h := (realized S (fun _ => 5)).1
  have n : S.card = 1 := card_singleton _
  have m : Sᶜ.card = 1 := by change (({0} : Finset (Fin 2))ᶜ).card = 1; decide
  rw [flat_target S (by norm_num), flat_target Sᶜ (by norm_num), n, m] at h
  refine ⟨by convert h using 1; norm_num, ?_⟩
  simpa using (two_bids 5 5 (by norm_num) (by norm_num)).1

-- With an empty opposite side all nonnegative bidders on this side get a free allocation;
-- no positive money is collected. The outside option of not selling does not mean rejection.
example : let b : Fin 2 → ℝ := ![0, 4]
    (∀ i, (auction (univ : Finset (Fin 2))).alloc b i = 1 ∧ (auction univ).pay b i = 0) := by
  intro b i
  have z : target (∅ : Finset (Fin 2)) b = 0 := by
    apply DigitalGoods.benchmark_eq_zero_of_card_lt; simp
  have all := (side_certificate univ b 0 le_rfl).2.2.2 rfl
    (fun j _ => by fin_cases j <;> norm_num [b])
  simp [auction, z, all]

-- A sharp profile and an explicit failed proposed universal factor strictly below four.
example (β : ℝ) (lt : β < 4) : β * expected ![(1 : ℝ), 2] < DigitalGoods.F2 ![(1 : ℝ), 2] := by
  obtain ⟨_, E, F⟩ := two_bids 1 2 (by norm_num) (by norm_num); rw [E, F]; linarith

-- On this split the two actual winners have cutoff three. Bid three buys at equality;
-- two rejects, and a true value of six loses exactly three utility units by underbidding.
example : let M := auction L
    M.alloc (update bids 0 3) 0 = 1 ∧ M.pay (update bids 0 3) 0 = 3 ∧
    M.alloc (update bids 0 2) 0 = 0 ∧ M.pay (update bids 0 2) 0 = 0 ∧
    M.utility 0 6 bids - M.utility 0 6 (update bids 0 2) = 3 := by
  intro M
  obtain ⟨p, _, cert⟩ := (cross_incentives (I := Fin 3)).1 L bids 0
  have orig := unequal_split.2.2 0; norm_num at orig
  have matchBid : update bids 0 6 = bids := update_eq_self ..
  have eq := (cert 6).2; rw [matchBid, orig.2] at eq
  split_ifs at eq with h
  · subst p; have hit := cert 3; have miss := cert 2
    norm_num at hit miss
    exact ⟨hit.1, hit.2, miss.1, miss.2, by
      simp only [QuasilinearMechanism.utility, M, orig.1, orig.2, miss.1, miss.2]; norm_num⟩
  · norm_num at eq
