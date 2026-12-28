/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Gaps between equal-sized low and high groups

If integer labels have bounded multiplicity, the middle ranks occupy many distinct values.
Removing the same number of low and high ranks leaves these values between the two groups.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem take_low {V α : Type*} [DecidableEq V] [LinearOrder α] (f : V → α) (s : ℕ)
    (S : Finset V) (hs : s ≤ S.card) :
    ∃ L ⊆ S, L.card = s ∧ ∀ u ∈ L, ∀ v ∈ S \ L, f u ≤ f v := by
  induction s generalizing S with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ s ih =>
    obtain ⟨a, ha, hmin⟩ := exists_min_image S f (card_pos.mp (by omega))
    obtain ⟨L, hL, hc, hlow⟩ := ih (S.erase a) (by rw [card_erase_of_mem ha]; omega)
    have hnot : a ∉ L := fun h => notMem_erase _ _ (hL h)
    refine ⟨insert a L, insert_subset ha (hL.trans (erase_subset ..)), by simpa [hnot] using hc, ?_⟩
    intro u hu v hv
    obtain ⟨hvS, hvin⟩ := mem_sdiff.mp hv
    rcases mem_insert.mp hu with rfl | hu
    · exact hmin _ hvS
    · apply hlow u hu v
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_, hvS⟩, fun h => hvin (mem_insert_of_mem h)⟩
      exact fun h => hvin (h ▸ mem_insert_self ..)

/-- If at least `3s` vertices carry natural labels of multiplicity at most `B ≥ 0`, and `s > 0`,
there are disjoint low and high sets of size `s`. Writing `g` for their difference in label sums
(high minus low), `(g + s) B ≥ s²`. Each high label exceeds each low label by at least `s/B - 1`,
expressed without division. -/
public theorem degree_quantiles {V : Type*} (S : Finset V) (f : V → ℕ) {s : ℕ} (hs : 0 < s)
    (hsize : 3 * s ≤ S.card) {B : ℝ} (hB : 0 ≤ B)
    (hmul : ∀ u ∈ S, ((S.filter fun v => f v = f u).card : ℝ) ≤ B) :
    ∃ L ⊆ S, ∃ H ⊆ S, L.card = s ∧ H.card = s ∧ Disjoint L H ∧
      (∀ u ∈ L, ∀ v ∈ H, (s : ℝ) ≤ B * (f v - (f u : ℝ) + 1)) ∧
      (s : ℝ) ^ 2 ≤ B * ((∑ v ∈ H, (f v : ℝ)) - (∑ u ∈ L, (f u : ℝ)) + s) := by
  classical
  obtain ⟨L, hLS, hcL, hL⟩ := take_low f s S (by omega)
  obtain ⟨H, hHS, hcH, hH⟩ := take_low (fun v => OrderDual.toDual (f v)) s (S \ L)
    (by rw [card_sdiff_of_subset hLS, hcL]; omega)
  let T := (S \ L) \ H
  have hT : s ≤ T.card := by
    dsimp only [T]
    rw [card_sdiff_of_subset hHS, card_sdiff_of_subset hLS, hcH, hcL]
    omega
  have hg (u : V) (hu : u ∈ L) (v : V) (hv : v ∈ H) : (s : ℝ) ≤ B * (f v - (f u : ℝ) + 1) := by
    have hle := hL u hu v (hHS hv)
    let vals := Icc (f u) (f v)
    have hmaps : Set.MapsTo f (T : Set V) (vals : Set ℕ) := fun x hx =>
      mem_Icc.mpr ⟨hL u hu x (mem_sdiff.mp hx).1, hH v hv x hx⟩
    have hrow (i : ℕ) (_ : i ∈ vals) : ((T.filter fun x => f x = i).card : ℝ) ≤ B := by
      obtain he | ⟨x, hx⟩ := (T.filter fun x => f x = i).eq_empty_or_nonempty
      · simpa only [he, card_empty, Nat.cast_zero] using hB
      · obtain ⟨hxT, hxi⟩ := mem_filter.mp hx
        rw [← hxi]
        apply le_trans _ (hmul x (mem_sdiff.mp (mem_sdiff.mp hxT).1).1)
        apply Nat.cast_le.mpr
        exact card_le_card (filter_subset_filter _ (sdiff_subset.trans sdiff_subset))
    have hsum := sum_le_card_nsmul vals _ B hrow
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise hmaps, nsmul_eq_mul, Nat.card_Icc,
      Nat.cast_sub (by omega : f u ≤ f v + 1), Nat.cast_add, Nat.cast_one] at hsum
    linarith only [hsum, (show (s : ℝ) ≤ T.card by exact_mod_cast hT)]
  refine ⟨L, hLS, H, hHS.trans sdiff_subset, hcL, hcH, disjoint_sdiff_self_right.mono_right hHS,
    hg, ?_⟩
  obtain ⟨u, hu, hum⟩ := exists_max_image L f (card_pos.mp (hcL.symm ▸ hs))
  obtain ⟨v, hv, hvm⟩ := exists_min_image H f (card_pos.mp (hcH.symm ▸ hs))
  have hl := sum_le_card_nsmul L (fun x => (f x : ℝ)) (f u) (fun x hx => Nat.cast_le.mpr (hum x hx))
  have hh := card_nsmul_le_sum H (fun x => (f x : ℝ)) (f v) (fun x hx => Nat.cast_le.mpr (hvm x hx))
  rw [nsmul_eq_mul, hcL] at hl
  rw [nsmul_eq_mul, hcH] at hh
  nlinarith only [mul_le_mul_of_nonneg_left (hg u hu v hv) (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_left hl hB, mul_le_mul_of_nonneg_left hh hB]

end MathlibExt.GraphTheory.RamseyInducedSizes
