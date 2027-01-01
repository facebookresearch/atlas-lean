/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.FieldContribution
public import MathlibExt.NumberTheory.SquarefullSums.SeparatingPrimes
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint families of sums of squarefull numbers

Fix finitely many radicands before taking the height parameter to
infinity. Require each product for p to contain a factor outside
the split set for each competing radicand.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset Filter Real

private theorem separated {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1)
    (p : ℕ) (hp : p ∈ P) :
    ∀ᶠ J : ℕ in atTop, ∃ s : Finset ℕ,
      √J * (p : ℝ)⁻¹ ≤ 288 * correction ^ 3 * (∑ n ∈ s, (n : ℝ)⁻¹) ∧
      ∀ n ∈ s, (n ≤ 2 ^ (192 * J) ∧
        ∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ n = a + b) ∧
        (∀ q ∈ n.primeFactors, Split p q) ∧
        ∀ r ∈ P, p ≠ r → ∃ q ∈ n.primeFactors, ¬Split r q := by
  classical
  obtain ⟨h, h₄⟩ := hP p hp
  let : Fact p.Prime := ⟨h⟩
  obtain ⟨K, _, _, ⟨E⟩⟩ := exists_imaginary h h₄
  let f := fun r => {q | Split p q ∧ ¬Split r q}
  let B := (P.erase p).image f
  have hb (S) (hS : S ∈ B) : Rich S ∧ ∀ q ∈ S, Split p q := by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hS
    obtain ⟨hn, hr⟩ := mem_erase.mp hr
    exact ⟨rich_difference h h₄ (hP _ hr).1 (hP _ hr).2 hn.symm, fun _ hq => hq.1⟩
  filter_upwards [E.contribution (by omega) B hb] with J hj
  obtain ⟨s, hs, h⟩ := hj
  refine ⟨s, hs, ?_⟩
  intro n hn
  obtain ⟨hn, hsum, hs, h'⟩ := h n hn
  refine ⟨⟨hn, hsum⟩, hs, ?_⟩
  intro r hr hne
  obtain ⟨q, hq, hqr⟩ := h' (f r) (mem_image_of_mem f (mem_erase.mpr ⟨hne.symm, hr⟩))
  exact ⟨q, hq, hqr.2⟩

/-- For every real C, at all sufficiently large natural J the sums of two
positive squarefull numbers up to 2^(192J) contain a finite subset with
reciprocal sum greater than C times √J. -/
theorem many_sums (C : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∃ s : Finset ℕ,
      (∀ n ∈ s, n ≤ 2 ^ (192 * J) ∧
        ∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ n = a + b) ∧
      C * √J < ∑ n ∈ s, (n : ℝ)⁻¹ := by
  obtain ⟨P, hP, hsum⟩ := rich_progression (show 0 < 4 by decide)
    (Nat.coprime_one_left 4) (288 * correction ^ 3 * C)
  have h : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 := fun _ hp => hP hp
  filter_upwards [eventually_gt_atTop 0, (eventually_all_finset P).mpr (separated h)]
    with J hJ hj
  choose! s hs ht using hj
  have hd : (P : Set ℕ).PairwiseDisjoint s := by
    intro p hp r hr hne
    refine disjoint_left.mpr fun n hn hn' => ?_
    obtain ⟨q, hq, hqr⟩ := (ht p hp n hn).2.2 r hr hne
    exact hqr ((ht r hr n hn').2.1 q hq)
  refine ⟨P.biUnion s, ?_, ?_⟩
  · intro n hn
    obtain ⟨p, hp, hn⟩ := mem_biUnion.mp hn
    exact (ht p hp n hn).1
  have hc := correction_pos
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 288 * correction ^ 3 by positivity)
  rw [sum_biUnion hd, mul_sum]
  refine lt_of_lt_of_le ?_ (sum_le_sum hs)
  rw [← mul_sum, show 288 * correction ^ 3 * (C * √J) = √J * (288 * correction ^ 3 * C) by ring]
  exact mul_lt_mul_of_pos_left hsum (by positivity)

end MathlibExt.NumberTheory.SquarefullSums
