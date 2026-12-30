/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.CentralAtom
public import MathlibExt.GraphTheory.RamseyInducedSizes.RichDiversity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Collisions between sampled degrees of petals

The weights for a pair of petals are the differences of the two neighbourhood multiplicities at
vertices of the reservoir. Equality of their full degrees cancels the signed population total;
for a half sample, a small target difference suffices even without this cancellation.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Vertices `v` contribute the difference of their numbers of neighbours in `x` and `y`. -/
@[expose] public def petalWeight {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : Finset V) (v : V) : ℤ := ((x.filter (G.Adj v)).card : ℤ) - (y.filter (G.Adj v)).card

/-- Summing the multiplicity differences over `D` gives the difference in the numbers of edges
from the two petals into `D`. Counts use ordered pairs, so this holds even for overlapping sets. -/
public theorem sum_petalWeight {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y D : Finset V) : ∑ v ∈ D, petalWeight G x y v =
      (entries G.Adj x D : ℤ) - entries G.Adj y D := by
  simp only [petalWeight, sum_sub_distrib, ← Nat.cast_sum]
  rw [entries_swap G.Adj (fun ⦃_ _⦄ h => G.adj_symm h) x D,
    entries_swap G.Adj (fun ⦃_ _⦄ h => G.adj_symm h) y D, entries_eq_sum, entries_eq_sum]

private theorem support_petalWeight {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U x y : Finset V) : (U.filter fun v => petalWeight G x y v ≠ 0) = disagreements G U x y := by
  apply filter_congr
  intro v _
  simp only [petalWeight, ne_eq, sub_eq_zero, Nat.cast_inj]

private theorem abs_petalWeight {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : Finset V) {k : ℕ} (hx : x.card ≤ k) (hy : y.card ≤ k) (v : V) :
    |petalWeight G x y v| ≤ (k : ℤ) := by
  have h1 : (x.filter (G.Adj v)).card ≤ k := (card_filter_le ..).trans hx
  have h2 : (y.filter (G.Adj v)).card ≤ k := (card_filter_le ..).trans hy
  rw [petalWeight, abs_le]
  constructor <;> omega

private theorem rate_mul_pop {n m : ℕ} (hm : 0 < m) (hn : 3 * m ≤ n) :
    (m : ℝ) ≤ n * pairSplitRate n (2 * m) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hnm : (3 : ℝ) * m ≤ n := by exact_mod_cast hn
  unfold pairSplitRate
  push_cast
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (n : ℝ) * (n - 1))]
  have hmn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hnm)
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hmn',
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (n : ℝ))]

/-- For petals of size at most `k ≥ 1` with equal edge counts into `U` and at least `δ U.card`
multiplicity disagreements there (`δ > 0`), the probability that their degrees into a uniform
`2m`-subset differ by `t` is at most `10 √(2k/(δm))`, for `0 < 3m ≤ U.card`. The inequality
is written in counts with the square-root factor on the left. -/
public theorem first_exposure_atom {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U x y : Finset V) {k m : ℕ} (hk : 0 < k) (hx : x.card ≤ k) (hy : y.card ≤ k)
    (hm : 0 < m) (hn : 3 * m ≤ U.card) (he : entries G.Adj x U = entries G.Adj y U) {δ : ℝ}
    (hδ : 0 < δ) (hdiv : δ * U.card ≤ (disagreements G U x y).card) (t : ℤ) :
    Real.sqrt (δ * m / (2 * k)) * (((U.powersetCard (2 * m)).filter fun D =>
      (entries G.Adj x D : ℤ) - entries G.Adj y D = t).card : ℝ) ≤
        10 * (U.powersetCard (2 * m)).card := by
  let r := (disagreements G U x y).card
  let q := pairSplitRate U.card (2 * m)
  have hq : 0 ≤ q := by
    unfold q pairSplitRate
    apply div_nonneg
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr (by omega : 2*m ≤ U.card)))
    · exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (show 0 ≤ (U.card : ℤ) - 1 by omega))
  have hp := weight_atom_bound_of_signed_total U (petalWeight G x y) (by omega : 0 < 2*m)
    (by omega : 2*m < U.card) (by exact_mod_cast hk : (0 : ℤ) < k)
    (fun v _ => abs_petalWeight G x y hx hy v) t
  simp only [sum_petalWeight, he, support_petalWeight, sub_self, abs_zero, Int.cast_zero,
    sub_zero, Int.cast_natCast] at hp
  apply le_trans _ hp
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hdiv hq
  have h2 := mul_le_mul_of_nonneg_left (rate_mul_pop hm hn) hδ.le
  linarith only [h1, h2]

/-- In a uniform half sample of a `2m`-vertex reservoir, suppose two petals have size at most
`k ≥ 1` and differ at `r` reservoir coordinates. If `m` and `r` both exceed `δ m + 2|t|`,
allowing equality, the probability of sampled degree difference `t` is at most
`10 √(8k/(δm))` for `δ > 0` and `m > 0`. Their full reservoir degrees need not agree. -/
public theorem half_exposure_atom {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (R x y : Finset V) {k m : ℕ} (hk : 0 < k) (hx : x.card ≤ k) (hy : y.card ≤ k)
    (hm : 0 < m) (hR : R.card = 2 * m) {δ : ℝ} (hδ : 0 < δ) (t : ℤ)
    (ht : δ * m + 2 * (|t| : ℤ) ≤ (min m (disagreements G R x y).card : ℕ)) :
    Real.sqrt (δ * m / (8 * k)) * (((R.powersetCard m).filter fun D =>
      (entries G.Adj x D : ℤ) - entries G.Adj y D = t).card : ℝ) ≤
        10 * (R.powersetCard m).card := by
  have h := central_atom_bound R (petalWeight G x y) hm (by omega : m < R.card)
    (by exact_mod_cast hk : (1 : ℤ) ≤ k) (fun v _ => abs_petalWeight G x y hx hy v) t
  simp only [sum_petalWeight, support_petalWeight, Int.cast_natCast] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.sqrt_le_sqrt
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrate : (1 / 2 : ℝ) ≤ pairSplitRate R.card m := by
    rw [hR, pairSplitRate, Nat.cast_mul, Nat.cast_ofNat]
    apply (le_div_iff₀ (mul_pos (by positivity) (by
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith))).mpr
    nlinarith only [hm'.le]
  let v : ℝ := ((min m (disagreements G R x y).card : ℕ) : ℝ) - 2 * (|t| : ℤ)
  have hv : δ * m ≤ v := by dsimp only [v]; linarith only [ht]
  have hv0 : 0 ≤ v := (mul_nonneg hδ.le hm'.le).trans hv
  change δ * m / (8 * (k : ℝ)) ≤ v / (4 * (k : ℝ)) * pairSplitRate R.card m
  calc
    _ = (δ * m / (4 * (k : ℝ))) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right hv (by positivity)) hrate (by norm_num)
      (div_nonneg hv0 (by positivity))

end MathlibExt.GraphTheory.RamseyInducedSizes
