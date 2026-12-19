/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.BuckleyLeverettCharacteristics
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Buckley–Leverett characteristic checks

Apply `WantedExt.Physics.buckley_leverett_characteristics_before_shocks` to an affine saturation
profile with identity fractional flow and porosity three. The space-time domain is the open
region where saturation lies in `(0, 1)`, and the time domain is `(-1, 2)`. Nonzero flux six
produces speed two and nonzero cancelling terms of the saturation equation. Zero flux leaves a
spatially varying profile stationary. Both cases check the derivative, saturation value and
characteristic position at every time in the time domain.

## Main results

- `DomainsTest.Physics.BuckleyLeverettCharacteristics.saturation` defines the affine profile.
- `DomainsTest.Physics.BuckleyLeverettCharacteristics.saturation_smooth`,
  `DomainsTest.Physics.BuckleyLeverettCharacteristics.saturation_time` and
  `DomainsTest.Physics.BuckleyLeverettCharacteristics.saturation_space` verify its regularity
  and partial derivatives.
- `DomainsTest.Physics.BuckleyLeverettCharacteristics.curve_derivative` verifies the curve speed.
- `DomainsTest.Physics.BuckleyLeverettCharacteristics.profile_characteristics` applies the
  characteristic theorem to this family for arbitrary total flux.
-/

open Set
open WantedExt.Physics (buckley_leverett_characteristics_before_shocks)

namespace DomainsTest.Physics.BuckleyLeverettCharacteristics

private noncomputable def saturation (v t y : ℝ) : ℝ := (1 + y - v * t) / 2

private lemma saturation_smooth (v : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => saturation v p.1 p.2) := by
  have h : ContDiff ℝ 1 (fun p : ℝ × ℝ => (1 + p.2 - v * p.1) * (2 : ℝ)⁻¹) :=
    ((contDiff_const.add contDiff_snd).sub (contDiff_const.mul contDiff_fst)).mul contDiff_const
  simpa only [saturation, div_eq_mul_inv] using h

private lemma saturation_time (v t y : ℝ) :
    HasDerivAt (fun τ => saturation v τ y) (-v / 2) t := by
  simpa [saturation, div_eq_mul_inv] using
    ((hasDerivAt_const t (1 + y)).sub ((hasDerivAt_id' t).const_mul v)).mul_const (2 : ℝ)⁻¹

private lemma saturation_space (v t y : ℝ) :
    HasDerivAt (fun z => saturation v t z) (1 / 2) y := by
  simpa [saturation, div_eq_mul_inv] using
    (((hasDerivAt_id' y).const_add 1).sub_const (v * t)).mul_const (2 : ℝ)⁻¹

private lemma curve_derivative (v t : ℝ) :
    HasDerivAt (fun τ => 1 / 2 + v * τ) v t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul v).const_add (1 / 2)

private lemma profile_characteristics (q t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
    HasDerivAt (fun τ => saturation (q / 3) τ (1 / 2 + (q / 3) * τ)) 0 t ∧
      saturation (q / 3) t (1 / 2 + (q / 3) * t) = 3 / 4 ∧
      1 / 2 + (q / 3) * t = 1 / 2 + t * q / 3 := by
  let Ω := (fun p : ℝ × ℝ => saturation (q / 3) p.1 p.2) ⁻¹' Ioo 0 1
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage (saturation_smooth (q / 3)).continuous
  have hvalue (τ : ℝ) : saturation (q / 3) τ (1 / 2 + (q / 3) * τ) = 3 / 4 := by
    unfold saturation
    ring
  have hPDE (p : ℝ × ℝ) (_hp : p ∈ Ω) :
      3 * deriv (fun τ => saturation (q / 3) τ p.2) p.1 +
        deriv (fun y => q * id (saturation (q / 3) p.1 y)) p.2 = 0 := by
    change 3 * deriv (fun τ => saturation (q / 3) τ p.2) p.1 +
      deriv (fun y => q * saturation (q / 3) p.1 y) p.2 = 0
    rw [(saturation_time (q / 3) p.1 p.2).deriv,
      ((saturation_space (q / 3) p.1 p.2).const_mul q).deriv]
    ring
  have hx : ContDiff ℝ 1 (fun τ : ℝ => 1 / 2 + (q / 3) * τ) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hcurve (τ : ℝ) (_hτ : τ ∈ Ioo (-1 : ℝ) 2) :
      (τ, 1 / 2 + (q / 3) * τ) ∈ Ω := by
    change saturation (q / 3) τ (1 / 2 + (q / 3) * τ) ∈ Ioo 0 1
    rw [hvalue]
    norm_num
  have hspeed (τ : ℝ) (_hτ : τ ∈ Ioo (-1 : ℝ) 2) :
      deriv (fun r => 1 / 2 + (q / 3) * r) τ =
        q * deriv id (saturation (q / 3) τ (1 / 2 + (q / 3) * τ)) / 3 := by
    rw [(curve_derivative (q / 3) τ).deriv, (hasDerivAt_id _).deriv, mul_one]
  have h := buckley_leverett_characteristics_before_shocks hΩ
    (J := Ioo 0 1) (T := Ioo (-1) 2) isOpen_Ioo isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (t₀ := 0) (φ := 3) (q := q) (by norm_num) (by norm_num)
    (saturation (q / 3)) id (fun τ => 1 / 2 + (q / 3) * τ)
    (saturation_smooth (q / 3)).contDiffOn (fun _ hp => hp) contDiff_id.contDiffOn hPDE
    hx.contDiffOn hcurve hspeed t ht
  refine ⟨h.1, h.2.1.trans (hvalue 0), ?_⟩
  simpa only [sub_zero, mul_zero, add_zero, deriv_id, mul_one,
    mul_div_assoc] using h.2.2

example (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
    HasDerivAt (fun τ => saturation 2 τ (1 / 2 + 2 * τ)) 0 t ∧
      saturation 2 t (1 / 2 + 2 * t) = 3 / 4 ∧
      1 / 2 + 2 * t = 1 / 2 + (t - 0) * 6 * 1 / 3 := by
  simpa only [show (6 : ℝ) / 3 = 2 by norm_num, sub_zero, mul_one] using
    profile_characteristics 6 t ht

example (t y : ℝ) :
    3 * deriv (fun τ => saturation 2 τ y) t = -3 ∧
      deriv (fun z => 6 * saturation 2 t z) y = 3 := by
  rw [(saturation_time 2 t y).deriv, ((saturation_space 2 t y).const_mul 6).deriv]
  norm_num

example (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
    HasDerivAt (fun τ => saturation 0 τ (1 / 2)) 0 t ∧
      saturation 0 t (1 / 2) = 3 / 4 ∧
      (1 / 2 : ℝ) = 1 / 2 + (t - 0) * 0 * 1 / 3 := by
  simpa using profile_characteristics 0 t ht

example (t y : ℝ) : deriv (fun z => saturation 0 t z) y = 1 / 2 :=
  (saturation_space 0 t y).deriv

end DomainsTest.Physics.BuckleyLeverettCharacteristics
