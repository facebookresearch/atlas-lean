/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Physlib.Mathematics.ForMathlib.Trigonometry.Tanh

/-!
# Taylor shock profiles in nonlinear acoustics

The half-height point fixes the translation of a weak thermoviscous shock.

## i. Overview

For `T > 8` take `h = √(8/T)`. In the travelling coordinate `X` of the Burgers model,
we classify `C²` solutions of `W'' + (h/2 - W) W' = 0` with values in `(0,h)` and limits
`h` at `-∞` and `0` at `+∞`. A mean value argument fixes the integration constant
without imposing a boundary condition on the derivative.

## ii. Key results

- `Acoustics.taylor_shock_profile_iff`: the solutions are exactly the translated tanh profiles.

## iii. Table of contents

- A. First integral and explicit profiles
- B. Classification by the half-height point

## iv. References

- E. Aljabali, *Nonlinear Acoustic Wave Propagation with Diffusion and Relaxation*,
  PhD thesis, University of East Anglia (2020), §2.3.3, pp. 91–93 (not read; unverified).
-/

namespace Acoustics

open Filter Set
open scoped Topology

/-! ## A. First integral and explicit profiles -/

/-- For real `h`, a `C²` function `W : ℝ → ℝ` solving `W'' + (h/2 - W) W' = 0` with
limit zero at `+∞` satisfies `W' = W (W - h)/2` at every real `X`. -/
private lemma shock_first_integral {h : ℝ} {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    (hode : ∀ X, deriv (deriv W) X + (h / 2 - W X) * deriv W X = 0)
    (hzero : Tendsto W atTop (𝓝 0)) (X : ℝ) :
    HasDerivAt W (W X * (W X - h) / 2) X := by
  have hd := hW.differentiable (by norm_num)
  let F := fun x => deriv W x - W x * (W x - h) / 2
  have hF (x : ℝ) : HasDerivAt F 0 x := by
    have d := (hd x).hasDerivAt
    refine ((hW.differentiable_deriv_two x).hasDerivAt.sub
      ((d.mul (d.sub_const h)).div_const 2)).congr_deriv ?_
    linarith only [hode x]
  have hconst := is_const_of_deriv_eq_zero (fun x => (hF x).differentiableAt)
    (fun x => (hF x).deriv)
  -- On [x, x+1] the mean value point escapes to +∞ and the secant slope tends to zero.
  choose c hc hslope using fun x : ℝ => exists_deriv_eq_slope W (lt_add_one x)
    hW.continuous.continuousOn hd.differentiableOn
  have hcx : Tendsto c atTop atTop := tendsto_atTop_mono (fun x => (hc x).1.le) tendsto_id
  have hdc : Tendsto (fun x => deriv W (c x)) atTop (𝓝 0) := by
    simp_rw [hslope, add_sub_cancel_left, div_one]
    simpa [Function.comp_def] using
      (hzero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hzero
  have hwc := hzero.comp hcx
  have hFc : Tendsto (fun x => F (c x)) atTop (𝓝 0) := by
    simpa [F, Function.comp_def] using hdc.sub ((hwc.mul (hwc.sub_const h)).div_const 2)
  have hFX : F X = 0 := tendsto_nhds_unique tendsto_const_nhds
    (hFc.congr (fun x => hconst (c x) X))
  exact (hd X).hasDerivAt.congr_deriv (sub_eq_zero.mp hFX)

/-- The Taylor formula at coordinate `X` with real height parameter `h` and shift `A`. -/
private noncomputable def shockTranslate (h A X : ℝ) : ℝ :=
  h / 2 * (1 - Real.tanh (h * (X - A) / 4))

/-- For `h > 0` and real `A, X`, the translate `V` centred at `A` has derivative
`V(X) (V(X) - h)/2` at `X` and satisfies `0 < V(X) < h`. -/
private lemma shockTranslate_first_order {h : ℝ} (hh : 0 < h) (A X : ℝ) :
    HasDerivAt (shockTranslate h A) (shockTranslate h A X * (shockTranslate h A X - h) / 2) X ∧
      shockTranslate h A X ∈ Ioo 0 h := by
  let z := h * (X - A) / 4
  constructor
  · have d := (((hasDerivAt_id' X).sub_const A).const_mul h).div_const 4
    refine ((((hasDerivAt_tanh z).comp X d).const_sub 1).const_mul (h / 2)).congr_deriv ?_
    dsimp [shockTranslate, z]
    ring
  · change 0 < h / 2 * (1 - Real.tanh z) ∧ h / 2 * (1 - Real.tanh z) < h
    refine ⟨mul_pos (half_pos hh) (sub_pos.mpr (Real.tanh_lt_one z)), ?_⟩
    linarith only [mul_lt_mul_of_pos_left (Real.neg_one_lt_tanh z) hh]

/-! ## B. Classification by the half-height point -/

/-- **Classification of Taylor shock profiles.** Fix real `T > 8` and `h = √(8/T)`.
A function `W : ℝ → ℝ` is `C²`, takes values strictly between `0` and `h`, satisfies
`W'' + (h/2 - W) W' = 0` everywhere and has limits `h` at `-∞` and `0` at `+∞`
if and only if `W(X) = (h/2)(1 - tanh(h(X - A)/4))` for some real `A` and all real `X`.
The equivalence is derived here for the profile equation, not for the time evolution.

Source: E. Aljabali, *Nonlinear Acoustic Wave Propagation with Diffusion and Relaxation*,
PhD thesis, University of East Anglia (2020), §2.3.3, profile equation after (2.3.27)
and (2.3.28), pp. 91–93 (not read; unverified). -/
public theorem taylor_shock_profile_iff {T : ℝ} (hT : 8 < T) (W : ℝ → ℝ) :
    let h := Real.sqrt (8 / T)
    (ContDiff ℝ 2 W ∧ (∀ X, 0 < W X ∧ W X < h) ∧
      (∀ X, deriv (deriv W) X + (h / 2 - W X) * deriv W X = 0) ∧
      Tendsto W atBot (𝓝 h) ∧ Tendsto W atTop (𝓝 0)) ↔
    ∃ A : ℝ, W = fun X => h / 2 * (1 - Real.tanh (h * (X - A) / 4)) := by
  intro h
  have hh : 0 < h := Real.sqrt_pos_of_pos (div_pos (by norm_num) (by linarith))
  constructor
  · rintro ⟨hW, hrange, hode, hleft, hright⟩
    obtain ⟨A, hA⟩ : ∃ A, W A = h / 2 := intermediate_value_univ₂_eventually₂
      hW.continuous continuous_const (hright.eventually_le_const (half_pos hh))
      (hleft.eventually_const_le (half_lt_self hh))
    have hfield : ContDiff ℝ 1 (fun u : ℝ => u * (u - h) / 2) := by fun_prop
    obtain ⟨K, hK⟩ := hfield.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_Icc 0 h) isCompact_Icc
    refine ⟨A, ODE_solution_unique_univ (v := fun _ u => u * (u - h) / 2)
      (s := fun _ => Icc 0 h) (g := shockTranslate h A) (t₀ := A) (fun _ => hK)
      (fun X => ⟨shock_first_integral hW hode hright X, Ioo_subset_Icc_self (hrange X)⟩)
      (fun X => ⟨(shockTranslate_first_order hh A X).1,
        Ioo_subset_Icc_self (shockTranslate_first_order hh A X).2⟩) ?_⟩
    simp [shockTranslate, hA]
  · rintro ⟨A, rfl⟩
    have hv := shockTranslate_first_order hh A
    refine ⟨?_, fun X => (hv X).2, ?_, ?_, ?_⟩
    · have hz : ContDiff ℝ 2 (fun X => h * (X - A) / 4) := by fun_prop
      exact contDiff_const.mul (contDiff_const.sub ((contDiff_tanh (n := 2)).comp hz))
    · intro X
      let V := shockTranslate h A
      have d : deriv V = fun x => V x * (V x - h) / 2 := funext fun x => (hv x).1.deriv
      change deriv (deriv V) X + (h / 2 - V X) * deriv V X = 0
      have dX := (hv X).1
      rw [d, ((dX.fun_mul (dX.sub_const h)).div_const 2).deriv]
      dsimp [V]
      ring
    · have hz : Tendsto (fun X => h * (X - A) / 4) atBot atBot :=
        ((tendsto_atBot_add_const_right atBot (-A) tendsto_id).const_mul_atBot hh).atBot_div_const
          (by norm_num)
      simpa only [Function.comp_def, show h / 2 * (1 - -1) = h by ring] using
        ((tendsto_tanh_atBot.comp hz).const_sub 1).const_mul (h / 2)
    · have hz : Tendsto (fun X => h * (X - A) / 4) atTop atTop :=
        ((tendsto_atTop_add_const_right atTop (-A) tendsto_id).const_mul_atTop hh).atTop_div_const
          (by norm_num)
      simpa [Function.comp_def] using ((tendsto_tanh_atTop.comp hz).const_sub 1).const_mul (h / 2)

end Acoustics
