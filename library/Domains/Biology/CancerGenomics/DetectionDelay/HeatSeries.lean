/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.DuhamelStep
import MathlibExt.Analysis.ODE.PicardIteration
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heat equation with a bounded potential on a strip

Iterate the potential term, applying the whole-line Duhamel operator once per step.
The Picard majorants control two spatial derivatives as well as the values. Each
term vanishes at the center of every common even/odd reflection of the coefficients.
-/

open Set Real
open MathlibExt.Analysis.PDE.HeatKernel MathlibExt.Analysis.ODE.PicardIterationWanted

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {D T M : ℝ} {V H : ℝ → ℝ → ℝ}

private def iterateSource (D : ℝ) (V H : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => H
  | j + 1 => fun t x => V t x * heatDuhamel D (iterateSource D V H j) t x

private def majorant (M : ℝ) (j : ℕ) (s : ℝ) :=
  M * (4 * M) ^ j * |s - 0| ^ j / j.factorial

private theorem iterate_bounds (hD : 0 < D) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hv : Spatial T V) (hh : Spatial T H)
    (hb : ∀ s ∈ Icc 0 T, SpatialBound V s M ∧ SpatialBound H s M) (j : ℕ) :
    Spatial T (iterateSource D V H j) ∧
      ∀ t ∈ Icc 0 T, SpatialBound (iterateSource D V H j) t (majorant M j t) := by
  induction j with
  | zero =>
    exact ⟨hh, fun t ht => by simpa [iterateSource, majorant] using (hb t ht).2⟩
  | succ j ih =>
    obtain ⟨hw, hbw, _⟩ := ih.1.duhamel hD hT
      (show Continuous (majorant M j) by unfold majorant; fun_prop) ih.2
    rw [iterateSource]
    refine ⟨hv.mul hw, fun t ht => ?_⟩
    have h := hv.mul_bound hw ht (hb t ht).1 (hbw t ht)
    unfold majorant at h ⊢
    rw [intervalIntegral.integral_of_le ht.1, ← uIoc_of_le ht.1,
      picard_integral_majorant _ _ _ (by positivity)] at h
    convert h using 1
    ring

private theorem series_derivatives {W : ℕ → ℝ → ℝ → ℝ} {B : ℕ → ℝ}
    (hs : Summable B) (hw : ∀ j, Spatial T (W j))
    (hb : ∀ j, ∀ s ∈ Icc 0 T, SpatialBound (W j) s (B j)) :
    Spatial T (fun t x => ∑' j, W j t x) ∧
    ∀ t ∈ Icc 0 T, ∀ x, deriv (deriv (fun y => ∑' j, W j t y)) x =
      ∑' j, deriv (deriv (W j t)) x := by
  have b₀ (t) (ht : t ∈ Icc 0 T) (x) (j) : ‖W j t x‖ ≤ B j := by
    rw [Real.norm_eq_abs]; exact (hb j t ht x).1
  have b₁ (t) (ht : t ∈ Icc 0 T) (j) (x) : ‖deriv (W j t) x‖ ≤ B j := by
    rw [Real.norm_eq_abs]; exact (hb j t ht x).2.1
  have b₂ (t) (ht : t ∈ Icc 0 T) (j) (x) : ‖deriv (deriv (W j t)) x‖ ≤ B j := by
    rw [Real.norm_eq_abs]; exact (hb j t ht x).2.2
  have d₁ (t) (ht : t ∈ Icc 0 T) (x) := hasDerivAt_tsum hs
    (fun j y => ((hw j).diff t ht y).hasDerivAt) (b₁ t ht)
    (Summable.of_norm_bounded hs (b₀ t ht x)) x
  have d₂ (t) (ht : t ∈ Icc 0 T) (x) := hasDerivAt_tsum hs
    (fun j y => ((hw j).diff' t ht y).hasDerivAt) (b₂ t ht)
    (Summable.of_norm_bounded hs (fun j => b₁ t ht j x)) x
  have e (t) (ht : t ∈ Icc 0 T) : deriv (fun y => ∑' j, W j t y) =
      fun y => ∑' j, deriv (W j t) y := funext fun y => (d₁ t ht y).deriv
  have e' (t) (ht : t ∈ Icc 0 T) (x) : deriv (deriv (fun y => ∑' j, W j t y)) x =
      ∑' j, deriv (deriv (W j t)) x := by rw [e t ht]; exact (d₂ t ht x).deriv
  refine ⟨⟨continuousOn_tsum (fun j => (hw j).value) hs (fun j p hp => b₀ _ hp.1 p.2 j),
    ?_, ?_, fun t ht x => (d₁ t ht x).differentiableAt, ?_⟩, e'⟩
  · exact (continuousOn_tsum (fun j => (hw j).first) hs (fun j p hp => b₁ _ hp.1 j p.2)).congr
      fun p hp => congrFun (e _ hp.1) p.2
  · exact (continuousOn_tsum (fun j => (hw j).second) hs (fun j p hp => b₂ _ hp.1 j p.2)).congr
      fun p hp => e' _ hp.1 p.2
  · intro t ht x
    rw [e t ht]
    exact (d₂ t ht x).differentiableAt

private theorem iterate_zero {c : ℝ} (hs : ∀ t x, V t (c - x) = V t x ∧ H t (c - x) = -H t x)
    (D t x : ℝ) (hx : c - x = x) (j : ℕ) : heatDuhamel D (iterateSource D V H j) t x = 0 := by
  have odd : ∀ s y, iterateSource D V H j s (c - y) = -iterateSource D V H j s y := by
    induction j with
    | zero => exact fun s y => (hs s y).2
    | succ j ih =>
      intro s y
      simp only [iterateSource, (hs s y).1, duhamel_odd ih, mul_neg]
  have h := duhamel_odd odd D t x
  rw [hx] at h
  linarith

/-- On `[0,T] × ℝ` with `D,T > 0`, let `V,H` and their first two spatial derivatives
be jointly continuous and bounded in absolute value by `M ≥ 0`. There is a solution
starting at zero with jointly continuous spatial derivatives through order two.
It solves `wₜ = H + V w + D wₓₓ` at interior times and vanishes at every center
about which `V` is even and `H` is odd for all times. -/
theorem exists_evolution (hD : 0 < D) (hT : 0 < T) (hM : 0 ≤ M)
    (hv : Spatial T V) (hh : Spatial T H)
    (hb : ∀ s ∈ Icc 0 T, SpatialBound V s M ∧ SpatialBound H s M) :
    ∃ w, Spatial T w ∧ (∀ x, w 0 x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => w s x)
        (H t x + V t x * w t x + D * deriv (deriv (w t)) x) t) ∧
      ∀ c, (∀ t x, V t (c - x) = V t x ∧ H t (c - x) = -H t x) →
        ∀ t x, c - x = x → w t x = 0 := by
  let R := iterateSource D V H
  let W := fun j => heatDuhamel D (R j)
  have hr := iterate_bounds hD hT.le hM hv hh hb
  have step (j) := (hr j).1.duhamel hD hT.le
    (show Continuous (majorant M j) by unfold majorant; fun_prop) (hr j).2
  let B := fun j : ℕ => M * T * (4 * M * T) ^ j / j.factorial
  have bs : Summable B := picard_majorant_summable M (4 * M) T
  have bound (j) (t) (ht : t ∈ Icc 0 T) : SpatialBound (W j) t (B j) := by
    have h := (step j).2.1 t ht
    unfold majorant at h
    rw [intervalIntegral.integral_of_le ht.1, ← uIoc_of_le ht.1,
      picard_integral_majorant _ _ _ (by positivity), sub_zero] at h
    have he := picard_estimate_le_majorant M (4 * M) T t hM (by positivity) hT.le
      (by rw [abs_of_nonneg ht.1]; exact ht.2) j
    exact fun y => ⟨(h y).1.trans he, (h y).2.1.trans he, (h y).2.2.trans he⟩
  obtain ⟨reg, eq⟩ := series_derivatives bs (fun j => (step j).1) bound
  refine ⟨_, reg, ?_, ?_, ?_⟩
  · intro x
    simp [heatDuhamel_zero_time]
  · intro t ht x
    have ht' := mem_Icc_of_Ioo ht
    let A := fun j : ℕ => M * ((4 * M * T) ^ j / j.factorial)
    have ha : Summable A := (Real.summable_pow_div_factorial (4 * M * T)).mul_left M
    have src (j) (s) (hs : s ∈ Icc 0 T) : ‖R j s x‖ ≤ A j := by
      rw [Real.norm_eq_abs]
      apply ((hr j).2 s hs x).1.trans
      unfold A majorant
      rw [sub_zero, abs_of_nonneg hs.1, mul_pow (4 * M) T, ← mul_div_assoc, ← mul_assoc M]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 j) (by positivity)) (by positivity)
    have val (j) : ‖W j t x‖ ≤ B j := by
      rw [Real.norm_eq_abs]; exact (bound j t ht' x).1
    have z (j) (s) (hs : s ∈ Icc 0 T) : ‖deriv (deriv (W j s)) x‖ ≤ B j := by
      rw [Real.norm_eq_abs]; exact (bound j s hs x).2.2
    have rsum := Summable.of_norm_bounded ha (fun j => src j t ht')
    have zsum := Summable.of_norm_bounded bs (fun j => z j t ht')
    have dt := hasDerivAt_tsum_of_isPreconnected (ha.add (bs.mul_left D)) isOpen_Ioo
      isPreconnected_Ioo (fun j s hs => (step j).2.2 s hs x) (by
        intro j s hs
        apply (norm_add_le ..).trans
        rw [norm_mul, Real.norm_eq_abs D, abs_of_pos hD]
        exact add_le_add (src j s (mem_Icc_of_Ioo hs))
          (mul_le_mul_of_nonneg_left (z j s (mem_Icc_of_Ioo hs)) hD.le)) ht
      (Summable.of_norm_bounded bs val) ht
    change HasDerivAt (fun s => ∑' j, W j s x)
      (∑' j, (R j t x + D * deriv (deriv (W j t)) x)) t at dt
    rw [rsum.tsum_add (zsum.mul_left D), tsum_mul_left, rsum.tsum_eq_zero_add] at dt
    change HasDerivAt (fun s => ∑' j, W j s x)
      (H t x + (∑' j, V t x * W j t x) + D * ∑' j, deriv (deriv (W j t)) x) t at dt
    rw [tsum_mul_left, ← eq t ht' x] at dt
    exact dt
  · intro c hs t x hx
    simp_rw [iterate_zero hs D t x hx, tsum_zero]

end

end Domains.Biology.CancerGenomics.DetectionDelay
