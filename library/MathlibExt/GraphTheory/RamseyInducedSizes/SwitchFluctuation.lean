/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SampleVariance
public import MathlibExt.GraphTheory.RamseyInducedSizes.ExceptionalCounts
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.GraphTheory.RamseyInducedSizes.HalfSamples
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Large switching steps under uniform sampling

A second moment controls the total size of large steps without assuming the different steps
are independent. For a half sample the endpoint rise is at least its mean on half the outcomes.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- For any family of translated sample sums whose weights are bounded by `b` and whose means
are bounded by `K √m` in absolute value, the expected sum of the positive steps larger than
`Q √m`, multiplied by `Q`, is at most `I.card * (b² + K²) * √m`. Counts refer to the same
uniform `m`-subset of `U` for every step; `0 < m < U.card`, `Q > 0`. -/
public theorem large_steps_mean {V ι : Type*} (U : Finset V) (I : Finset ι) (w : ι → V → ℝ)
    (a : ι → ℝ) {m : ℕ} (hm : 0 < m) (hmn : m < U.card) {b K Q : ℝ} (hQ : 0 < Q)
    (hw : ∀ i ∈ I, ∀ v ∈ U, |w i v| ≤ b)
    (hμ : ∀ i ∈ I, |a i + (m : ℝ) / U.card * ∑ v ∈ U, w i v| ≤ K * Real.sqrt m) :
    let Δ (D : Finset V) (i : ι) := a i + ∑ v ∈ D, w i v
    Q * (∑ D ∈ U.powersetCard m, ∑ i ∈ I,
      (if Q * Real.sqrt m < Δ D i then Δ D i else 0)) ≤
        (U.powersetCard m).card * (I.card * ((b ^ 2 + K ^ 2) * Real.sqrt m)) := by
  intro Δ
  let S := U.powersetCard m
  let z := Real.sqrt m
  let big (D : Finset V) (i : ι) := if Q * z < Δ D i then Δ D i else 0
  have hz : 0 < z := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hsq : z ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hrow (i : ι) (hi : i ∈ I) : Q * (∑ D ∈ S, big D i) ≤ S.card * ((b^2 + K^2) * z) := by
    have hv := sample_shifted_square_le U (w i) hm hmn (hw i hi) (a i)
    change (∑ D ∈ S, Δ D i ^ 2) ≤ _ at hv
    have hmu2 := pow_le_pow_left₀ (abs_nonneg _) (hμ i hi) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hmu2
    have htot : (∑ D ∈ S, Δ D i ^ 2) ≤ S.card * ((b^2 + K^2) * m) := by
      apply hv.trans (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _))
      linarith only [hmu2]
    have hmass : (∑ D ∈ S, big D i) * (Q*z) ≤ ∑ D ∈ S, Δ D i ^ 2 := by
      rw [sum_mul]
      apply sum_le_sum
      intro D _
      dsimp only [big]
      split
      · rename_i h
        have hpos : 0 ≤ Δ D i := (mul_pos hQ hz).le.trans h.le
        rw [sq]
        exact mul_le_mul_of_nonneg_left h.le hpos
      · rw [zero_mul]
        exact sq_nonneg _
    apply le_of_mul_le_mul_right (a := z) _ hz
    calc
      _ = (∑ D ∈ S, big D i) * (Q*z) := by ring
      _ ≤ _ := hmass.trans htot
      _ = _ := by rw [← hsq]; ring
  change Q * (∑ D ∈ S, ∑ i ∈ I, big D i) ≤ _
  rw [sum_comm, mul_sum]
  apply le_trans (sum_le_sum hrow) (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  ring

/-- On a population `R` of size `2m`, any translated linear statistic exceeds or equals its
half-population mean on at least half of the `m`-subsets. The conclusion allows a lower bound
`g` on the mean instead of requiring an exact value. -/
public theorem half_span_count {V : Type*} (R : Finset V) (w : V → ℝ) (a g : ℝ) {m : ℕ}
    (hR : R.card = 2 * m) (hμ : g ≤ a + (∑ v ∈ R, w v) / 2) :
    (R.powersetCard m).card ≤ 2 * ((R.powersetCard m).filter fun D =>
      g ≤ a + ∑ v ∈ D, w v).card := by
  have h := half_below_mean R (fun v => -w v) hR
  simp only [sum_neg_distrib] at h
  apply h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro D hD
  obtain ⟨hs, hw⟩ := mem_filter.mp hD
  exact mem_filter.mpr ⟨hs, by linarith only [hw, hμ]⟩

end MathlibExt.GraphTheory.RamseyInducedSizes
