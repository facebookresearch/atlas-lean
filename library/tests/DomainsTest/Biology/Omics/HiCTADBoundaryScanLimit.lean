/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.HiCTADBoundaryScanLimit
import Mathlib.Algebra.Order.Floor.Semifield

/-! # The scan limit at the midpoint of a block -/

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Omics.HiCTADBoundaryScan
open WantedExt.Biology.HiCTADBoundaryScanWanted

namespace DomainsTest.Biology.Omics.HiCTADBoundaryScanLimit

/-- Rounding the midpoint down still gives boundary fraction `1/2`. -/
private lemma midpoint_fraction :
    Tendsto (fun n : ℕ => (↑(n / 2) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (show (0 : ℝ) ≤ 1 / 2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr fun n => ?_
  change (⌊1 / 2 * (n : ℝ)⌋₊ : ℝ) / n = _
  rw [show 1 / 2 * (n : ℝ) = (n : ℝ) / (2 : ℕ) by push_cast; ring, Nat.floor_div_natCast]
  simp

/-- At the rounded midpoint the two squared contrasts have coefficients `6` and `16/3`. -/
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ × ℕ → Ω → ℝ)
    (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (hid : ∀ p, IdentDistrib (X p) (X (1, 1)) P P)
    (h₂ : MemLp (X (1, 1)) 2 P) (hv : 0 < variance (X (1, 1)) P)
    (P' : Measure Ω') [IsProbabilityMeasure P'] (W : Set (ℝ × ℝ) → Ω' → ℝ)
    (hW : IsGaussianProcess
      (fun D : {D : Set (ℝ × ℝ) // MeasurableSet D ∧ D ⊆ limitTriangle} => W D.1) P')
    (hm : ∀ D, MeasurableSet D → D ⊆ limitTriangle → ∫ ω, W D ω ∂P' = 0)
    (hc : ∀ D E, MeasurableSet D → D ⊆ limitTriangle → MeasurableSet E →
      E ⊆ limitTriangle → covariance (W D) (W E) P' = volume.real (D ∩ E))
    (h₁ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s) ω) (Set.Icc 0 1))
    (hr : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s ∪ limitCrossRect s) ω) (Set.Icc 0 1)) :
    let A := limitFirstDomain (1 / 2)
    let R := A ∪ limitCrossRect (1 / 2)
    TendstoInDistribution
      (fun n ω => scanStatistic (X · ω) n (n / 2) (variance (X (1, 1)) P)) atTop
      (fun ω => 6 * (W A ω - W R ω / 3) ^ 2 + 16 / 3 * (W R ω - 3 / 4 * W limitTriangle ω) ^ 2)
      (fun _ => P) P' := by
  have h := tendstoInDistribution_scanStatistic_limitScan P (t := 1 / 2) (by norm_num) (by norm_num)
    X hX hi hid h₂ hv (fun n => n / 2) midpoint_fraction P' W hW hm hc h₁ hr
  refine h.congr (fun _ => Filter.EventuallyEq.rfl) (ae_of_all _ fun ω => ?_)
  dsimp only [limitScan]
  ring

end DomainsTest.Biology.Omics.HiCTADBoundaryScanLimit
