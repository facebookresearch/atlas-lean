/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The radius function has infinite maximal average everywhere

For $f(y)=|y|$ on $\mathbb R^n$ with $n\ge1$, every average of $|f|$ over an open ball is finite,
but the centered maximal function of $f$, the supremum of these averages over the balls centered
at a point, is infinite at every point.

## Main results

* `MathlibExt.MeasureTheory.average_enorm_ball_lt_top_and_iSup_eq_top`: the averages are finite
  and the centered maximal function is infinite everywhere.

## Implementation notes

The averages are taken in $[0,\infty]$, as the averages `⨍⁻ y in Metric.ball x r, ‖y‖ₑ`, and the
centered maximal function is their supremum over $r>0$, written inline. The proof compares the
average over $B(x,r)$ with the average over a ball of radius $r/4$ inside it.

## References

* [Kinnunen, *Real Analysis* (§2.1, Definition 2.1 and Remarks 2.2(1), (3),
  pp. 33–34)][kinnunen2026real] (not read; unverified).
-/

public section

open MeasureTheory Metric ENNReal

namespace MathlibExt.MeasureTheory

/-- **The radius function has infinite maximal average everywhere.** Fix $n\ge1$ and put
$f(y)=|y|$ on $\mathbb R^n$. For $x\in\mathbb R^n$, let $B(x,r)$ be the open Euclidean ball with
center $x$ and radius $r>0$. With $|B|$ denoting Lebesgue volume, the centered maximal function is

$$
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(y)|\,dy.
$$

For every $x$ and every fixed finite $r>0$ the average is finite, but $Mf(x)=+\infty$ for every
$x\in\mathbb R^n$.

Source: [Kinnunen, *Real Analysis* (§2.1, Definition 2.1 and Remarks 2.2(1), (3),
pp. 33–34)][kinnunen2026real] (not read; unverified). -/
theorem average_enorm_ball_lt_top_and_iSup_eq_top {n : ℕ} (hn : 1 ≤ n) :
    (∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ⨍⁻ y in ball x r, ‖y‖ₑ < ∞) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball x r, ‖y‖ₑ = ∞ := by
  simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
  refine ⟨fun x r hr => ?_, fun x => ?_⟩
  · have hle : ∀ y ∈ ball x r, ‖y‖ₑ ≤ ENNReal.ofReal (‖x‖ + r) := by
      intro y hy
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖y - x‖ < r := by rw [← dist_eq_norm]; exact mem_ball.1 hy
      have h2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
          _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
      linarith
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (measure_ball_pos volume x hr)) ?_
    calc ∫⁻ y in ball x r, ‖y‖ₑ ≤ ∫⁻ _ in ball x r, ENNReal.ofReal (‖x‖ + r) :=
          setLIntegral_mono measurable_const hle
      _ = ENNReal.ofReal (‖x‖ + r) * volume (ball x r) := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ofReal_lt_top measure_ball_lt_top
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) (zero_le_one : (0 : ℝ) ≤ 1)
    refine ENNReal.eq_top_of_forall_nnreal_le fun C => ?_
    set r : ℝ := 2 * (‖x‖ + 4 ^ n * (C : ℝ) + 1) with hr_def
    have hr : 0 < r := by positivity
    have hr4 : 0 < r / 4 := by positivity
    set c : EuclideanSpace ℝ (Fin n) := x + (3 * r / 4) • e with hc_def
    have hcx : ‖c - x‖ = 3 * r / 4 := by
      rw [hc_def, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have hsub : ball c (r / 4) ⊆ ball x r := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have h1 : ‖y - x‖ ≤ ‖y - c‖ + ‖c - x‖ := by
        calc ‖y - x‖ = ‖(y - c) + (c - x)‖ := by congr 1; abel
          _ ≤ ‖y - c‖ + ‖c - x‖ := norm_add_le _ _
      linarith
    have hlow : ∀ y ∈ ball c (r / 4), ENNReal.ofReal (4 ^ n * (C : ℝ) + 1) ≤ ‖y‖ₑ := by
      intro y hy
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_ball, dist_eq_norm] at hy
      have h1 : ‖c - x‖ ≤ ‖y - x‖ + ‖y - c‖ := by
        calc ‖c - x‖ = ‖(y - x) - (y - c)‖ := by congr 1; abel
          _ ≤ ‖y - x‖ + ‖y - c‖ := norm_sub_le _ _
      have h2 : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
      have h3 : r / 2 - ‖x‖ = 4 ^ n * (C : ℝ) + 1 := by rw [hr_def]; ring
      linarith
    have hB : volume (ball x r) =
        ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin]
    have hB' : volume (ball c (r / 4)) =
        ENNReal.ofReal ((r / 4) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume c hr4, finrank_euclideanSpace_fin]
    have hint : ENNReal.ofReal (4 ^ n * (C : ℝ) + 1) * volume (ball c (r / 4)) ≤
        ∫⁻ y in ball x r, ‖y‖ₑ := by
      calc ENNReal.ofReal (4 ^ n * (C : ℝ) + 1) * volume (ball c (r / 4))
          = ∫⁻ _ in ball c (r / 4), ENNReal.ofReal (4 ^ n * (C : ℝ) + 1) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in ball c (r / 4), ‖y‖ₑ := setLIntegral_mono measurable_eNorm hlow
        _ ≤ ∫⁻ y in ball x r, ‖y‖ₑ := lintegral_mono_set hsub
    calc (C : ℝ≥0∞) ≤ (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖y‖ₑ := by
          rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
            (Or.inl (measure_ball_pos volume x hr).ne') (Or.inl measure_ball_lt_top.ne)]
          refine le_trans ?_ hint
          rw [hB, hB', ← mul_assoc, ← mul_assoc]
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : (r / 4) ^ n * 4 ^ n = r ^ n := by
            rw [div_pow, div_mul_cancel₀ _ (by positivity)]
          have h5 : 0 ≤ (r / 4) ^ n := by positivity
          have h6 : (4 ^ n * (C : ℝ) + 1) * (r / 4) ^ n =
              C * ((r / 4) ^ n * 4 ^ n) + (r / 4) ^ n := by
            ring
          rw [h6, h4]
          linarith
      _ ≤ ⨆ (r : ℝ) (_ : 0 < r), (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖y‖ₑ :=
          le_iSup₂_of_le r hr le_rfl

end MathlibExt.MeasureTheory
