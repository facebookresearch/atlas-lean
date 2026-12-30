/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.CenteredMaximalFunction
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace CenteredMaximalFunctionTest

open MeasureTheory Metric MathlibExt.MeasureTheory.CenteredMaximalFunction
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped ENNReal

/-- Every average over a closed ball of positive radius is at most the maximal function. -/
theorem ofReal_average_le_centeredMaximal {n : ℕ} (μ : Measure (E n)) (f : E n → ℝ) (x : E n)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((∫ y in closedBall x r, |f y| ∂μ) / μ.real (closedBall x r)) ≤
      centeredMaximal μ f x :=
  le_iSup₂ (f := fun r (_ : 0 < r) =>
    ENNReal.ofReal ((∫ y in closedBall x r, |f y| ∂μ) / μ.real (closedBall x r))) r hr

/-- For Lebesgue measure, every closed ball of positive radius has positive finite measure, so
the average of a constant `c` over it is `|c|`, and the maximal function of `c` is `|c|`. -/
theorem centeredMaximal_volume_const {n : ℕ} (c : ℝ) (x : E n) :
    centeredMaximal volume (fun _ => c) x = ENNReal.ofReal |c| := by
  have h : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal ((∫ _ in closedBall x r, |c| ∂volume) / volume.real (closedBall x r)) =
        ENNReal.ofReal |c| := by
    intro r hr
    have hpos : 0 < volume.real (closedBall x r) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne
    rw [setIntegral_const, smul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']
  exact (iSup_congr fun r => iSup_congr fun hr => h r hr).trans
    (biSup_const (s := Set.Ioi (0 : ℝ)) ⟨1, one_pos⟩)

/-- Lebesgue measure on `ℝⁿ` is regular, so it is a positive Radon measure in the page's sense. -/
example {n : ℕ} : (volume : Measure (E n)).Regular := inferInstance

/-- Every point of `ℝⁿ` lies in the support of Lebesgue measure. -/
example {n : ℕ} (x : E n) : ∀ r : ℝ, 0 < r → 0 < volume (ball x r) :=
  fun _ hr => measure_ball_pos volume x hr

/-- A constant is integrable on compact sets for Lebesgue measure. -/
example {n : ℕ} (c : ℝ) (K : Set (E n)) (hK : IsCompact K) :
    IntegrableOn (fun _ => c) K volume :=
  integrableOn_const hK.measure_lt_top.ne

end CenteredMaximalFunctionTest
