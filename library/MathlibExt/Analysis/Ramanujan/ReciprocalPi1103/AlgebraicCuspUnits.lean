/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.RussellCusp
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.CuspODEReduction

/-! # The desingularized degree-29 algebraic cusp and its true multiplier

This module constructs the argument and multiplier germs before imposing any differential
identity on them. In particular their boundary values are not extra hypotheses. -/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103.Selector
open Guillera1103.RussellCusp Guillera1103.Russell29 Filter Set Real
open scoped Topology
noncomputable section

/- The leading unit in the degree-29 vanishing of the algebraic cusp is analytic, not just
asymptotically constant. -/
private theorem cusp_has_analytic_unit : ∃ H : ℝ → ℝ, AnalyticAt ℝ H 0 ∧ H 0 = ((64:ℝ)^28)⁻¹ ∧
    let A := fun x : ℝ => x^29 * H x
    ∀ᶠ x in 𝓝[>] (0:ℝ), P (Real.sqrt (A x*x)) (Real.sqrt ((1-A x)*(1-x))) = 0 ∧
      0 < A x ∧ A x < 1 := by
  obtain ⟨h,b,hh,hb,h0,b0,hparam⟩ := russell_cusp_param
  let B := fun t : ℝ => t * b t
  have hB : AnalyticAt ℝ B 0 := analyticAt_id.mul hb
  have hB0 : B 0 = 0 := by simp [B]
  have hBD : HasDerivAt B 2 0 := by
    convert (hasDerivAt_id' (0:ℝ)).fun_mul hb.differentiableAt.hasDerivAt using 1
    simp [b0]
  have hn : deriv B 0 ≠ 0 := by rw [hBD.deriv]; norm_num
  let T := hB.hasStrictDerivAt.localInverse B (deriv B 0) 0 hn
  have hT : AnalyticAt ℝ T 0 := hB0 ▸ hB.analyticAt_localInverse hn
  have hT0 : T 0 = 0 := by
    have hl : T (B 0) = 0 := (hB.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
    rwa [hB0] at hl
  have hright : ∀ᶠ x in 𝓝 (0:ℝ), B (T x) = x :=
      hB0 ▸ hB.hasStrictDerivAt.eventually_right_inverse hn
  let G := fun t => h t^2 / b t^30
  let H := G ∘ T
  have hG : AnalyticAt ℝ G 0 := (hh.pow 2).div (hb.pow 30) (by rw [b0]; norm_num)
  have hGT : AnalyticAt ℝ G (T 0) := by rw [hT0]; exact hG
  have hHa : AnalyticAt ℝ H 0 := hGT.comp hT
  have hH0 : H 0 = ((64:ℝ)^28)⁻¹ := by norm_num [H,G,hT0,h0,b0]
  refine ⟨H,hHa,hH0,?_⟩
  let A := fun x : ℝ => x ^ 29 * H x
  have hAa : AnalyticAt ℝ A 0 := (analyticAt_id.pow 29).mul hHa
  have hsmall := hAa.continuousAt.eventually (gt_mem_nhds (show A 0 < 1 by simp [A]))
  have hlim : Tendsto T (𝓝 0) (𝓝 0) := by
    have ht := hT.continuousAt.tendsto
    rwa [hT0] at ht
  have hbpos := hb.continuousAt.eventually (lt_mem_nhds (show 0 < b 0 by rw [b0]; norm_num))
  have hhpos := hh.continuousAt.eventually (lt_mem_nhds (show 0 < h 0 by rw [h0]; norm_num))
  have htlt := Iio_mem_nhds (show (0:ℝ)<1 by norm_num)
  filter_upwards [nhdsWithin_le_nhds (hlim.eventually (hparam.and (hbpos.and (hhpos.and htlt)))),
    nhdsWithin_le_nhds hright,nhdsWithin_le_nhds hsmall,self_mem_nhdsWithin] with x hd hr hsm hx
  let t := T x
  have hβ : x = t * b t := hr.symm
  have hb' : 0 < b t := hd.2.1
  have hα : A x = t^29 * h t^2 / b t := by
    change x^29 * (h t^2/b t^30) = _
    rw [hβ]; field_simp
  have ht' : 0 < t := by
    have hx' : 0 < x := hx
    rw [hβ] at hx'; exact pos_of_mul_pos_left hx' hb'.le
  have hh' : 0 < h t := hd.2.2.1
  have h₁ := hd.1.2.1
  have h₂ := hd.1.2.2.1
  change P (Real.sqrt (A x*x)) (Real.sqrt ((1-A x)*(1-x))) = 0 ∧ _
  refine ⟨?_,?_,hsm⟩
  · rw [hα]
    conv_lhs => rw [hβ,h₁,h₂,Real.sqrt_sq (by positivity),Real.sqrt_sq (by linarith [hd.2.2.2])]
    exact hd.1.1
  · change 0 < A x; rw [hα]; positivity

/- The Russell curve has analytic cusp coordinates `A(0) = 0` and `N(0) = 1`, with
`A(x)/x²⁹ → 64⁻²⁸`, `x(1−x)N′(x) → 0` and `N(x)²x(1−x)A′(x) = 29 A(x)(1−A(x))` near `0⁺`. -/
theorem normalized_cusp_data : ∃ A N : ℝ → ℝ, AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ N 0 ∧
    A 0 = 0 ∧ N 0 = 1 ∧
    (∀ᶠ x in 𝓝[>] (0:ℝ), P (Real.sqrt (A x*x)) (Real.sqrt ((1-A x)*(1-x))) = 0 ∧
      0 < A x ∧ A x < 1 ∧ 0 < deriv A x ∧ 0 < N x ∧
      N x^2*(x*(1-x)*deriv A x) = 29*(A x*(1-A x))) ∧
    Tendsto A (𝓝[>] 0) (𝓝[>] 0) ∧
    Tendsto (fun t => A t/t^29) (𝓝[>] 0) (𝓝 ((64:ℝ)^28)⁻¹) ∧
    Tendsto (fun x => x*(1-x)*deriv N x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨H,hH,H0,hcurve⟩ := cusp_has_analytic_unit
  let A := fun t : ℝ => t^29 * H t
  have h0 : A 0 = 0 := by simp [A]
  have ha : AnalyticAt ℝ A 0 := (analyticAt_id.pow 29).mul hH
  obtain ⟨N,hN,N0,hrel,hd0⟩ := cusp_multiplier (A := A) hH (by rw [H0]; positivity) .rfl
  have hNpos := hN.continuousAt.eventually (lt_mem_nhds (show 0 < N 0 by rw [N0]; norm_num))
  have hh0 : Tendsto H (𝓝[>] 0) (𝓝 ((64:ℝ)^28)⁻¹) :=
      by simpa [H0] using hH.continuousAt.continuousWithinAt.tendsto (s := Ioi 0)
  refine ⟨A,N,ha,hN,h0,N0,?_,?_,?_,hd0.mono_left nhdsWithin_le_nhds⟩
  · filter_upwards [hcurve,nhdsWithin_le_nhds hNpos,nhdsWithin_le_nhds hrel,Ioo_mem_nhdsGT
      (show (0:ℝ)<1 by norm_num)] with x hc hp hr hx
    change P _ _ = 0 ∧ 0 < A x ∧ A x < 1 at hc
    refine ⟨hc.1,hc.2.1,hc.2.2,?_,hp,by linear_combination hr⟩
    have hprod : 0 < 29*A x*(1-A x) := mul_pos (mul_pos (by norm_num) hc.2.1) (by linarith [hc.2.2])
    rw [← hr] at hprod
    have : 0 < x*(1-x)*deriv A x := pos_of_mul_pos_right hprod (sq_nonneg _)
    exact pos_of_mul_pos_right this (mul_nonneg hx.1.le (by linarith [hx.2]))
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,hcurve.mono (fun x h => h.2.1)⟩
    simpa [h0] using ha.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · apply hh0.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    dsimp [A]; field_simp

end
end Ramanujan1103.Selector

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
