/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SwitchFluctuation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Simultaneous quadratic-error bounds

An upper bound on the second moment gives a bound on the fraction of bad outcomes. Applying
it to each member of a family and then to the number of exceptions avoids any independence
assumption between the error terms.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- If the second moment of `f` on the uniform set `S` is at most `p t²` with `t > 0`, the
number of outcomes with `|f| > t` is at most `p * S.card`. -/
public theorem quadratic_flag_count {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) {p t : ℝ} (ht : 0 < t)
    (h : (∑ x ∈ S, f x ^ 2) ≤ S.card * (p * t ^ 2)) :
    ((S.filter fun x => t < |f x|).card : ℝ) ≤ S.card * p := by
  let B := S.filter fun x => t < |f x|
  have hm : (B.card : ℝ) * t ^ 2 ≤ S.card * (p * t ^ 2) := by
    calc
      _ = ∑ _x ∈ B, t ^ 2 := by simp
      _ ≤ ∑ x ∈ B, f x ^ 2 := by
        apply sum_le_sum
        intro x hx
        simpa only [sq_abs] using pow_le_pow_left₀ ht.le (mem_filter.mp hx).2.le 2
      _ ≤ ∑ x ∈ S, f x ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => sq_nonneg _
      _ ≤ _ := h
  apply le_of_mul_le_mul_right (a := t ^ 2) _ (sq_pos_of_pos ht)
  simpa only [mul_assoc] using hm

/-- For translated fixed-size sample sums, if the bound `m b² + μᵢ²` on the second moment of
each index is at most `h t² / 32`, then on all but `1/32` of samples at most `h * I.card` indices
have magnitude greater than `t`. Here `h,t > 0`, and `0 < m < U.card`. -/
public theorem few_bad_sample_sums {V ι : Type*} (U : Finset V) (I : Finset ι) (w : ι → V → ℝ)
    (a : ι → ℝ) {m : ℕ} (hm : 0 < m) (hmn : m < U.card) {h t b : ℝ} (hh : 0 < h) (ht : 0 < t)
    (hw : ∀ i ∈ I, ∀ v ∈ U, |w i v| ≤ b) (hbudget : ∀ i ∈ I,
      m * b ^ 2 + (a i + (m : ℝ) / U.card * ∑ v ∈ U, w i v) ^ 2 ≤ h / 32 * t ^ 2) :
    let bad (D : Finset V) i := t < |a i + ∑ v ∈ D, w i v|
    32 * (((U.powersetCard m).filter fun D => h * I.card < ((I.filter (bad D)).card : ℝ)).card :
      ℝ) ≤ (U.powersetCard m).card := by
  intro bad
  let S := U.powersetCard m
  have he (i : ι) (hi : i ∈ I) : ((S.filter (bad · i)).card : ℝ) ≤ S.card * (h / 32) := by
    apply quadratic_flag_count S (fun D => a i + ∑ v ∈ D, w i v) ht
    exact (sample_shifted_square_le U (w i) hm hmn (hw i hi) (a i)).trans
      (mul_le_mul_of_nonneg_left (hbudget i hi) (Nat.cast_nonneg _))
  have hc := count_many_flags S I bad (h := h) (show 0 ≤ h / 32 by positivity) he
  apply le_of_mul_le_mul_right (a := h) _ hh
  linarith only [hc]

/-- All but `1/32` of uniform `m`-samples have total positive oversized step mass at most
`g * I.card * √m`, when the mean-step bound is `K √m`, each vertex weight is bounded by `b`,
and the large-step threshold `Q √m` satisfies `32 (b² + K²) ≤ Q g` with `Q,g > 0`. -/
public theorem few_large_step_samples {V ι : Type*} (U : Finset V) (I : Finset ι) (w : ι → V → ℝ)
    (a : ι → ℝ) {m : ℕ} (hm : 0 < m) (hmn : m < U.card) {b K Q g : ℝ} (hQ : 0 < Q) (hg : 0 < g)
    (hw : ∀ i ∈ I, ∀ v ∈ U, |w i v| ≤ b)
    (hμ : ∀ i ∈ I, |a i + (m : ℝ) / U.card * ∑ v ∈ U, w i v| ≤ K * Real.sqrt m)
    (hbudget : 32 * (b ^ 2 + K ^ 2) ≤ Q * g) :
    let Δ (D : Finset V) i := a i + ∑ v ∈ D, w i v
    let cost (D : Finset V) := ∑ i ∈ I, (if Q * Real.sqrt m < Δ D i then Δ D i else 0)
    32 * (((U.powersetCard m).filter fun D => g * I.card * Real.sqrt m < cost D).card : ℝ) ≤
      (U.powersetCard m).card := by
  intro Δ cost
  let S := U.powersetCard m
  let z := Real.sqrt m
  have hz : 0 < z := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  obtain rfl | hI := I.eq_empty_or_nonempty
  · simp [cost]
  have hi : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hI)
  have hcost (D : Finset V) (_ : D ∈ S) : 0 ≤ cost D := by
    apply sum_nonneg
    intro i _
    split
    · rename_i h
      exact (mul_pos hQ hz).le.trans h.le
    · rfl
  let B := S.filter fun D => g * I.card * z < cost D
  have hc : (B.card : ℝ) * (g * I.card * z) ≤ ∑ D ∈ S, cost D :=
    count_large_mul_le S cost hcost _
  have hmean := large_steps_mean U I w a hm hmn hQ hw hμ
  change Q * (∑ D ∈ S, cost D) ≤ S.card * (I.card * ((b ^ 2 + K ^ 2) * z)) at hmean
  have hmass := (mul_le_mul_of_nonneg_left hc hQ.le).trans hmean
  change 32 * (B.card : ℝ) ≤ S.card
  apply le_of_mul_le_mul_right (a := Q * g * I.card * z) _ (by positivity)
  nlinarith only [hmass, mul_le_mul_of_nonneg_right hbudget
    (by positivity : 0 ≤ (S.card : ℝ) * I.card * z)]

end MathlibExt.GraphTheory.RamseyInducedSizes
