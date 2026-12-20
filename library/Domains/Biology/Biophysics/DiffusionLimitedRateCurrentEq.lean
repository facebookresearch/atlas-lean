/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.DiffusionLimitedRate
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Steady radial current with an interaction potential

This module proves `current_eq` (Debye 1942, equation (5) and Appendix): for `D, kT, R > 0` and a
potential `U` that is differentiable within `[R, ∞)`, tends to `0` at infinity and has
`e^{U(r)/kT} r^{-2}` integrable on `(R, ∞)`, every real bulk value `n₀` is the limit of a steady
radial profile vanishing at `R`, and every such profile carries the current
`J = 4π D n₀ / ∫_R^∞ e^{U(r)/kT} r^{-2} dr`.

The proof uses the integrating factor `e^{U/kT}`: along a steady profile,
`(n e^{U/kT})' = J e^{U/kT} / (4π D r²)`, so `n(r) e^{U(r)/kT}` is `J / (4π D)` times the
primitive `∫_R^r e^{U(s)/kT} s^{-2} ds`, which tends to `1/β` as `r → ∞`.

## References

* P. Debye, *Reaction Rates in Ionic Solutions*, Transactions of The Electrochemical Society
  82 (1942), 265–272, equation (5) and Appendix.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted

open MeasureTheory Filter Topology Set

/-- `1/β = ∫_R^∞ e^{U(r)/kT} r^{-2} dr`. -/
noncomputable def invBeta (kT R : ℝ) (U : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi R, Real.exp (U r / kT) / r ^ 2

section Helpers

/-- The integral `1/β` is positive. -/
private theorem invBeta_pos {kT R : ℝ} (hR : 0 < R) {U : ℝ → ℝ}
    (hint : IntegrableOn (fun r => Real.exp (U r / kT) / r ^ 2) (Ioi R)) :
    0 < invBeta kT R U := by
  unfold invBeta
  have hsupp : Function.support (fun r => Real.exp (U r / kT) / r ^ 2) ∩ Ioi R = Ioi R :=
    inter_eq_right.2 fun r hr => by
      rw [Function.mem_support]
      exact (div_pos (Real.exp_pos _) (pow_pos (hR.trans hr) 2)).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun r => by simp only [Pi.zero_apply]; positivity) hint, hsupp,
    Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- A primitive of `e^{U/kT} r^{-2}` on `[R, ∞)` vanishing at `R` and tending to `1/β`. -/
private theorem exists_primitive {kT R : ℝ} (hR : 0 < R) {U U' : ℝ → ℝ}
    (hU : ∀ r, R ≤ r → HasDerivWithinAt U (U' r) (Ici R) r)
    (hint : IntegrableOn (fun r => Real.exp (U r / kT) / r ^ 2) (Ioi R)) :
    ∃ F : ℝ → ℝ, F R = 0 ∧
      (∀ r, R ≤ r → HasDerivWithinAt F (Real.exp (U r / kT) / r ^ 2) (Ici R) r) ∧
      Tendsto F atTop (𝓝 (invBeta kT R U)) := by
  have hUc : ContinuousOn U (Ici R) := fun r hr => (hU r hr).continuousWithinAt
  let V : ℝ → ℝ := fun r => U (max r R)
  have hVc : Continuous V :=
    hUc.comp_continuous (continuous_id.max continuous_const) fun r => le_max_right r R
  let g : ℝ → ℝ := fun s => Real.exp (V s / kT) / s ^ 2
  have hgc : ContinuousOn g (Ioi 0) :=
    ((Real.continuous_exp.comp (hVc.div_const kT)).continuousOn).div (continuousOn_pow 2)
      fun s hs => pow_ne_zero 2 (ne_of_gt hs)
  have hgU : EqOn g (fun r => Real.exp (U r / kT) / r ^ 2) (Ici R) := fun r hr => by
    simp only [g, V, max_eq_left (show R ≤ r from hr)]
  refine ⟨fun r => ∫ s in R..r, g s, intervalIntegral.integral_same, fun r hr => ?_, ?_⟩
  · have hr0 : 0 < r := hR.trans_le hr
    have hsub : uIcc R r ⊆ Ioi 0 := by
      rw [uIcc_of_le hr]
      exact fun x hx => hR.trans_le hx.1
    have hd := intervalIntegral.integral_hasDerivAt_right ((hgc.mono hsub).intervalIntegrable)
      (hgc.stronglyMeasurableAtFilter isOpen_Ioi r hr0) (hgc.continuousAt (Ioi_mem_nhds hr0))
    have hgr : g r = Real.exp (U r / kT) / r ^ 2 := hgU (show r ∈ Ici R from hr)
    rw [← hgr]
    exact hd.hasDerivWithinAt
  · have hgint : IntegrableOn g (Ioi R) :=
      hint.congr_fun (fun r hr => (hgU (mem_Ici.2 (le_of_lt hr))).symm) measurableSet_Ioi
    have hval : ∫ s in Ioi R, g s = invBeta kT R U :=
      setIntegral_congr_fun measurableSet_Ioi fun r hr => hgU (mem_Ici.2 (le_of_lt hr))
    rw [← hval]
    exact intervalIntegral_tendsto_integral_Ioi R hgint tendsto_id

/-- The factor `e^{c U(r)/kT}` tends to `1` at infinity. -/
private theorem tendsto_exp_potential {kT : ℝ} {U : ℝ → ℝ} (hU0 : Tendsto U atTop (𝓝 0))
    (c : ℝ) : Tendsto (fun r => Real.exp (c * (U r / kT))) atTop (𝓝 1) := by
  have h := (Real.continuous_exp.tendsto _).comp ((hU0.div_const kT).const_mul c)
  simpa [Function.comp_def] using h

end Helpers

/-- **Steady radial current with an interaction potential** (Debye 1942): let `D, kT, R > 0`, let
`U` have derivative `U'(r)` within `[R, ∞)` at every `r ≥ R`, let `U(r) → 0` as `r → ∞`, and let
`r ↦ e^{U(r)/kT} r^{-2}` be integrable on `(R, ∞)`. For every real asymptotic value `n₀` (without
restricting `n` to be nonnegative), there is a steady radial profile `n` with some current `J`,
`n(R) = 0` and `n(r) → n₀`, and every such profile satisfies `J = 4π D β n₀` with
`1/β = ∫_R^∞ e^{U(r)/kT} r^{-2} dr` (so `J = 0` at `n₀ = 0`). When `n` is a nonnegative density
with positive bulk density `n₀ > 0`, the quotient `k_D = J / n₀ = 4π D β` is the
diffusion-limited rate constant.

Source: Debye (1942), equation (5) and Appendix. -/
public theorem current_eq (D kT R : ℝ) (hD : 0 < D) (hkT : 0 < kT) (hR : 0 < R)
    (U U' : ℝ → ℝ) (hU : ∀ r, R ≤ r → HasDerivWithinAt U (U' r) (Ici R) r)
    (hU0 : Tendsto U atTop (𝓝 0))
    (hint : IntegrableOn (fun r => Real.exp (U r / kT) / r ^ 2) (Ioi R)) (n₀ : ℝ) :
    (∃ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile D kT R U' n J ∧ n R = 0 ∧
        Tendsto n atTop (𝓝 n₀)) ∧
      ∀ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile D kT R U' n J → n R = 0 →
        Tendsto n atTop (𝓝 n₀) → J = 4 * Real.pi * D * n₀ / invBeta kT R U := by
  obtain ⟨F, hF0, hF, hFlim⟩ := exists_primitive (kT := kT) hR hU hint
  have hpos := invBeta_pos (kT := kT) hR hint
  refine ⟨?_, ?_⟩
  · set c := n₀ / invBeta kT R U
    refine ⟨fun r => c * Real.exp (-1 * (U r / kT)) * F r, 4 * Real.pi * D * c,
      ⟨fun r => c * (Real.exp (-1 * (U r / kT)) * (-1 * (U' r / kT))) * F r +
        c * Real.exp (-1 * (U r / kT)) * (Real.exp (U r / kT) / r ^ 2), fun r hr => ⟨?_, ?_⟩⟩,
      by simp [hF0], ?_⟩
    · exact ((((hU r hr).div_const kT).const_mul (-1)).exp.const_mul c).mul (hF r hr)
    · have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
      have he : Real.exp (-1 * (U r / kT)) * Real.exp (U r / kT) = 1 := by
        rw [← Real.exp_add]
        simp
      calc
        _ = 4 * Real.pi * r ^ 2 * D * (c * (Real.exp (-1 * (U r / kT)) *
            Real.exp (U r / kT)) / r ^ 2) := by ring
        _ = 4 * Real.pi * D * c := by
          rw [he]
          field_simp
    · have hlim := (tendsto_const_nhds (x := c)).mul (tendsto_exp_potential (kT := kT) hU0 (-1))
        |>.mul hFlim
      rwa [mul_one, div_mul_cancel₀ _ hpos.ne'] at hlim
  · rintro n J ⟨n', hn'⟩ hnR hlim
    have hA : 4 * Real.pi * D ≠ 0 := by positivity
    set C := J / (4 * Real.pi * D)
    let m : ℝ → ℝ := fun r => n r * Real.exp (1 * (U r / kT))
    have hmDeriv (r : ℝ) (hr : r ∈ Ici R) :
        HasDerivWithinAt m (C * (Real.exp (U r / kT) / r ^ 2)) (Ici R) r := by
      obtain ⟨hd, hcurrent⟩ := hn' r hr
      have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
      have h := hd.mul (((hU r hr).div_const kT).const_mul 1).exp
      convert h using 1
      simp only [C, ← hcurrent, one_mul]
      field_simp
    have hCDeriv (r : ℝ) (hr : r ∈ Ici R) :
        HasDerivWithinAt (fun x => C * F x) (C * (Real.exp (U r / kT) / r ^ 2)) (Ici R) r :=
      (hF r hr).const_mul C
    have heq : EqOn m (fun x => C * F x) (Ici R) := by
      refine (convex_Ici R).eqOn_of_fderivWithin_eq
        (fun r hr => (hmDeriv r hr).differentiableWithinAt)
        (fun r hr => (hCDeriv r hr).differentiableWithinAt) (uniqueDiffOn_Ici R) ?_
        (le_refl R) ?_
      · intro r hr
        have hu := uniqueDiffOn_Ici R r hr
        rw [(hmDeriv r hr).hasFDerivWithinAt.fderivWithin hu,
          (hCDeriv r hr).hasFDerivWithinAt.fderivWithin hu]
      · simp [m, hnR, hF0]
    have hmlim : Tendsto m atTop (𝓝 (n₀ * 1)) := hlim.mul (tendsto_exp_potential (kT := kT) hU0 1)
    have hmlim' : Tendsto m atTop (𝓝 (C * invBeta kT R U)) :=
      (hFlim.const_mul C).congr' ((eventually_ge_atTop R).mono fun _ hr => (heq hr).symm)
    have hbulk : n₀ = C * invBeta kT R U := by
      simpa using tendsto_nhds_unique hmlim hmlim'
    rw [hbulk, eq_div_iff hpos.ne']
    simp only [C]
    field_simp

end WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted
