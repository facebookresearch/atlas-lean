/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Combinatorics.SupercriticalSequence
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Crossing point of a supercritical sequence

The first positive crossing of level one is unique and the holomorphic derivative there
is a positive real number. The convergence radius and the radial limit may both be infinite.
-/

@[expose] public noncomputable section

open Set Filter Topology
open FormalMultilinearSeries (ofScalars ofScalarsSum ofScalarsSum_zero ofScalars_apply_eq
  radius_le_of_le)
open PowerSeries (coeff coeff_zero_eq_constantCoeff_apply IsSupercriticalSequence)
open scoped ENNReal

namespace ThresholdSeries

/-- The real scalar series with the coefficients of `G`, using `FormalMultilinearSeries.ofScalars`.
Its radius lies in the extended nonnegative reals. -/
def R (G : PowerSeries ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  ofScalars ℝ (fun n => coeff n G)

/-- The complex scalar series obtained by embedding the real coefficients of `G` in `ℂ`
with `FormalMultilinearSeries.ofScalars`. -/
def C (G : PowerSeries ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  ofScalars ℂ (fun n => ((coeff n G : ℝ) : ℂ))

private lemma same (G : PowerSeries ℝ) :
    (C G).radius = (R G).radius ∧ ∀ x : ℝ, (C G).sum x = ((R G).sum x : ℂ) := by
  have h (n : ℕ) : ‖C G n‖ = ‖R G n‖ := by simp [C, R]
  refine ⟨le_antisymm (radius_le_of_le fun n => (h n).ge) (radius_le_of_le fun n => (h n).le), ?_⟩
  intro x
  simp only [C, R, FormalMultilinearSeries.sum, ofScalars_apply_eq, smul_eq_mul,
    Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma ball {G : PowerSeries ℝ} {x : ℝ} (hx : 0 ≤ x) :
    x ∈ Metric.eball (0 : ℝ) (R G).radius ↔ ENNReal.ofReal x < (R G).radius := by
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_of_nonneg hx]

/-- Comparison after scaling by the other argument, valid also when `a = 0`. -/
private lemma compare (G : PowerSeries ℝ) (h0 : coeff 0 G = 0) (hg : ∀ n, 0 ≤ coeff n G)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : ENNReal.ofReal b < (R G).radius) :
    b * (R G).sum a ≤ a * (R G).sum b := by
  have conv (x : ℝ) (hx : 0 ≤ x) (hr : ENNReal.ofReal x < (R G).radius) :
      Summable (fun n => coeff n G * x ^ n) := by
    simpa only [R, ofScalars_apply_eq, smul_eq_mul] using (R G).summable ((ball hx).mpr hr)
  have ca := conv a ha ((ENNReal.ofReal_le_ofReal hab).trans_lt hb)
  have cb := conv b (ha.trans hab) hb
  simp only [R, FormalMultilinearSeries.sum, ofScalars_apply_eq, smul_eq_mul, ← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ (ca.mul_left b) (cb.mul_left a)
  rintro (_ | n)
  · simp [h0]
  · rw [pow_succ, pow_succ]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab n)
      (mul_nonneg (hg (n + 1)) (mul_nonneg ha (ha.trans hab)))
    linear_combination h

/-- **Crossing point of a supercritical sequence.** Let `F, G` be real formal power series
satisfying `PowerSeries.IsSupercriticalSequence`: `G` has nonnegative coefficients and zero
constant term, its radius `ρ` is positive, `(1 − G) F = 1` formally, and the real sum tends
to a limit greater than one as nonnegative radii approach `ρ` from below. Both the radius
and the limit lie in `[0, ∞]`. At infinite radius the approach is through finite radii.

The complex sum is holomorphic on `|z| < ρ`. There is exactly one real `σ` in `(0, ρ)`
where the real sum is one. It is strictly below one on `[0, σ)`. At `σ` the real sum has
positive derivative `d`, and the derivative of the holomorphic sum at that same point is
`d` viewed in `ℂ`. The reciprocal relation defines the sequence construction but the
crossing depends only on the inner series `G`.

Source: [Philippe Flajolet and Robert Sedgewick, Analytic Combinatorics, 1st ed., Cambridge
University Press (2009, §V.2.2, Definition V.1 and the paragraph on the radial limit, p. 294;
first paragraph of the proof of Theorem V.1,
p. 294)][flajolet2009analytic] (not read; unverified). -/
lemma crossing (F G : PowerSeries ℝ) (sc : IsSupercriticalSequence F G) :
    AnalyticOnNhd ℂ (C G).sum (Metric.eball 0 (R G).radius) ∧
    ∃ σ : ℝ, 0 < σ ∧ ENNReal.ofReal σ < (R G).radius ∧ (R G).sum σ = 1 ∧
      (∀ x : ℝ, 0 < x → ENNReal.ofReal x < (R G).radius → (R G).sum x = 1 → x = σ) ∧
      (∀ x : ℝ, 0 ≤ x → x < σ → (R G).sum x < 1) ∧
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (R G).sum d σ ∧ HasDerivAt (C G).sum (d : ℂ) (σ : ℂ) := by
  obtain ⟨hg, h0, hr, _reciprocal, L, hL, lim⟩ := sc
  have hz : coeff 0 G = 0 := by rw [coeff_zero_eq_constantCoeff_apply, h0]
  have zero : (R G).sum 0 = 0 := by
    change ofScalarsSum (fun n => coeff n G) 0 = (0 : ℝ)
    rw [ofScalarsSum_zero, hz, zero_smul]
  change 0 < (R G).radius at hr
  change Tendsto (fun x : ℝ≥0∞ => ENNReal.ofReal ((R G).sum x.toReal))
    (𝓝[<] (R G).radius) (𝓝 L) at lim
  -- Select a finite argument before converting to a real number, even if the radius is infinite.
  have : (𝓝[<] (R G).radius).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
  have inside : ∀ᶠ u in 𝓝[<] (R G).radius, u < (R G).radius := self_mem_nhdsWithin
  obtain ⟨u, hu, hval⟩ := (inside.and (lim.eventually_const_lt hL)).exists
  have ub : ENNReal.ofReal u.toReal < (R G).radius := by
    rw [ENNReal.ofReal_toReal (hu.trans_le le_top).ne]
    exact hu
  obtain ⟨rad, agree⟩ := same G
  have ra := ((R G).hasFPowerSeriesOnBall hr).analyticOnNhd
  have ca : AnalyticOnNhd ℂ (C G).sum (Metric.eball 0 (R G).radius) := by
    rw [← rad]
    exact ((C G).hasFPowerSeriesOnBall (rad.symm ▸ hr)).analyticOnNhd
  have sub : Icc 0 u.toReal ⊆ Metric.eball 0 (R G).radius := fun x hx =>
    (ball hx.1).mpr ((ENNReal.ofReal_le_ofReal hx.2).trans_lt ub)
  obtain ⟨σ, hs, one⟩ := intermediate_value_Icc ENNReal.toReal_nonneg (ra.continuousOn.mono sub)
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by rw [zero]; norm_num, (ENNReal.one_lt_ofReal.mp hval).le⟩)
  have pos : 0 < σ := hs.1.lt_of_ne (by intro e; rw [← e, zero] at one; norm_num at one)
  have sr := (ball hs.1).mp (sub hs)
  refine ⟨ca, σ, pos, sr, one, ?_, ?_, ?_⟩
  · intro x hx xr ex
    rcases le_total x σ with h | h
    · have e := compare G hz hg hx.le h sr
      rw [one, ex] at e
      linarith
    · have e := compare G hz hg hs.1 h xr
      rw [one, ex] at e
      linarith
  · intro x hx h
    have e := compare G hz hg hx h.le sr
    rw [one, mul_one] at e
    exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact e.trans_lt h) pos.le
  · have d := (ra σ (sub hs)).differentiableAt.hasDerivAt
    have bound : 1 / σ ≤ deriv (R G).sum σ := by
      apply ge_of_tendsto (d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE σ))
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.isOpen_eball.mem_nhds (sub hs))] with y hy he
      have gt : σ < y := hy
      have t := compare G hz hg pos.le gt.le ((ball (pos.trans gt).le).mp he)
      rw [slope_def_field, div_le_div_iff₀ pos (sub_pos.mpr gt), one]
      rw [one] at t
      linarith
    have cs : (σ : ℂ) ∈ Metric.eball 0 (R G).radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg pos.le]
      exact sr
    have cd := (ca σ cs).differentiableAt.hasDerivAt
    have eq := cd.comp_ofReal.unique
      (d.ofReal_comp.congr_of_eventuallyEq (Eventually.of_forall agree))
    exact ⟨_, (one_div_pos.mpr pos).trans_le bound, d, cd.congr_deriv eq⟩

end ThresholdSeries
