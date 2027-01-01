/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SwitchSeparation
public import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting augmented values in separated windows

A label can occur at only boundedly many indices if all its occurrences are close to separated
centres. Double counting therefore gives the required product without choosing a residue class
of switching indices.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem points_interval (p : ℕ → ℝ) (J : Finset ℕ) {lo hi σ : ℝ} (hh : lo ≤ hi)
    (hs : 0 < σ) (hb : ∀ i ∈ J, lo ≤ p i ∧ p i ≤ hi)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i < j → p i + σ ≤ p j) : (J.card : ℝ)*σ ≤ hi - lo + σ := by
  induction J using Finset.strongInduction generalizing hi with
  | _ J ih =>
    obtain rfl | hJ := J.eq_empty_or_nonempty
    · simp only [card_empty, Nat.cast_zero, zero_mul]
      linarith only [hh,hs]
    let j := J.max' hJ
    have hj : j ∈ J := max'_mem _ _
    let T := J.erase j
    have hcard : J.card = T.card + 1 := by rw [← card_erase_add_one hj]
    obtain hz | hT := T.eq_empty_or_nonempty
    · rw [hcard, hz, card_empty, zero_add, Nat.cast_one, one_mul]
      linarith only [hh]
    have hbounds (i : ℕ) (hiT : i ∈ T) : lo ≤ p i ∧ p i ≤ p j - σ := by
      obtain ⟨hne, hiJ⟩ := mem_erase.mp hiT
      have hlt : i < j := lt_of_le_of_ne (le_max' _ _ hiJ) hne
      exact ⟨(hb i hiJ).1, by linarith only [hsep i hiJ j hj hlt]⟩
    obtain ⟨z, hz⟩ := hT
    have h := ih T (erase_ssubset hj) (hi := p j - σ) ((hbounds z hz).1.trans (hbounds z hz).2)
      hbounds (fun _ hx _ hy => hsep _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2)
    rw [hcard, Nat.cast_add, Nat.cast_one]
    linarith only [h,(hb j hj).2]

/-- Suppose every index of `J` supplies at least `b` labels in `P`. Their real coordinates lie
within `r ≥ 0` of the associated centre `p i`, and the centres rise by at least `σ > 0` in
index order. Then `b |J| σ ≤ |P| (2r + σ)`, allowing labels at closed interval endpoints. -/
public theorem separated_window_count {α : Type*} (P : Finset α) (J : Finset ℕ)
    (sets : ℕ → Finset α) (coord : α → ℝ) (p : ℕ → ℝ) {r σ b : ℝ} (hr : 0 ≤ r) (hs : 0 < σ)
    (hsub : ∀ i ∈ J, sets i ⊆ P) (hcard : ∀ i ∈ J, b ≤ (sets i).card)
    (hwin : ∀ i ∈ J, ∀ y ∈ sets i, |coord y - p i| ≤ r)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i < j → p i + σ ≤ p j) :
    b * J.card * σ ≤ P.card * (2*r + σ) := by
  classical
  let rel (i : ℕ) (y : α) := y ∈ sets i
  have ht := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel (s := J) (t := P)
  have hrow (i : ℕ) (hi : i ∈ J) : P.bipartiteAbove rel i = sets i := by
    ext a
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hsub i hi h,h⟩⟩
  have hcol (y : α) : ((J.bipartiteBelow rel y).card : ℝ) * σ ≤ 2*r + σ := by
    let T := J.bipartiteBelow rel y
    have hbounds (i : ℕ) (hi : i ∈ T) : coord y - r ≤ p i ∧ p i ≤ coord y + r := by
      have h := abs_le.mp (hwin i (mem_filter.mp hi).1 y (mem_filter.mp hi).2)
      constructor <;> linarith only [h.1, h.2]
    have h := points_interval p T (by linarith : coord y - r ≤ coord y + r) hs hbounds
      (fun _ hi _ hj => hsep _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1)
    change (T.card : ℝ) * σ ≤ _
    linarith only [h]
  calc
    _ ≤ (∑ i ∈ J, ((P.bipartiteAbove rel i).card : ℝ)) * σ := by
      apply mul_le_mul_of_nonneg_right _ hs.le
      rw [mul_comm b]
      have hl (i : ℕ) (hi : i ∈ J) : b ≤ ((P.bipartiteAbove rel i).card : ℝ) := by
        rw [hrow i hi]; exact hcard i hi
      simpa only [nsmul_eq_mul] using card_nsmul_le_sum J _ b hl
    _ = ∑ y ∈ P, ((J.bipartiteBelow rel y).card : ℝ) * σ := by
      rw [← sum_mul]
      congr 1
      exact_mod_cast ht
    _ ≤ ∑ _y ∈ P, (2*r + σ) := sum_le_sum fun y _ => hcol y
    _ = _ := by simp

/-- Suppose positions along a switching walk rise by at least `σ > 0`. After charging all
upward steps larger than `ρ ≥ 0` and losing at most `D` indices, the remaining rise is at least
`L (ρ + σ)`. If each retained index supplies at least `b ≥ 0` labels of `P` within radius `r ≥ 0`
of its position plus a common offset, then `b L σ ≤ |P| (2r + σ)`. -/
public theorem switch_window_yield {α : Type*} (P : Finset α) (τ : ℕ) (good : Finset ℕ)
    (sets : ℕ → Finset α) (coord : α → ℝ) (p : ℕ → ℝ) (a : ℝ) {r ρ σ b L D : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hs : 0 < σ) (hb : 0 ≤ b) (hspan : p 0 + σ ≤ p τ)
    (hbad : (((range (τ + 1)) \ good).card : ℝ) ≤ D)
    (hbudget : L * (ρ + σ) + D * (ρ + σ) +
      (∑ i ∈ range τ, if ρ < p (i + 1) - p i then p (i + 1) - p i else 0) ≤ p τ - p 0)
    (hsub : ∀ i ∈ good, sets i ⊆ P) (hcard : ∀ i ∈ good, b ≤ (sets i).card)
    (hwin : ∀ i ∈ good, ∀ y ∈ sets i, |coord y - (p i + a)| ≤ r) :
    b * L * σ ≤ P.card * (2 * r + σ) := by
  classical
  obtain ⟨J, hJ, _, _, hsep, hmass⟩ := separated_switches p τ hρ hs hspan
  let I := J ∩ good
  have hσ : 0 < ρ + σ := add_pos_of_nonneg_of_pos hρ hs
  have hcnt := congrArg (Nat.cast : ℕ → ℝ) (card_inter_add_card_sdiff J good)
  rw [Nat.cast_add] at hcnt
  have hdrop : ((J \ good).card : ℝ) ≤ D := (Nat.cast_le.mpr (card_le_card
    (fun _ hv => mem_sdiff.mpr ⟨hJ (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩))).trans hbad
  have hI : L ≤ (I.card : ℝ) := by
    apply le_of_mul_le_mul_right (a := ρ + σ) _ hσ
    change L * (ρ + σ) ≤ ((J ∩ good).card : ℝ) * (ρ + σ)
    nlinarith only [hbudget, hmass, mul_le_mul_of_nonneg_right hdrop hσ.le,
      congrArg (· * (ρ + σ)) hcnt]
  have hIg : I ⊆ good := inter_subset_right
  have hIJ : I ⊆ J := inter_subset_left
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI hb) hs.le).trans
  exact separated_window_count P I sets coord (fun i => p i + a) hr hs
    (fun i hi => hsub i (hIg hi)) (fun i hi => hcard i (hIg hi))
    (fun i hi => hwin i (hIg hi)) (fun i hi j hj hij => by
      linarith only [hsep i (hIJ hi) j (hIJ hj) hij])

end MathlibExt.GraphTheory.RamseyInducedSizes
