/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ascent of a spherical thermal in stable stratification

The dimensionless balances determine the height from release through the first turning point.

## i. Overview

A spherical thermal rises through a still fluid with constant buoyancy frequency
`N > 0`. Time `τ` is physical time since release multiplied by `N`. The scaled
volume, vertical momentum, total buoyancy and height are `v`, `m`, `f` and `z`.
During ascent the entrainment speed is proportional to the rise speed. The
momentum balance uses only the mass of the thermal.

The equations for `m` and `f` form a harmonic oscillator. The squared error from
the sine and cosine solution is constant. Two further conserved quantities,
`v^(4/3) + f` and `z - 4 v^(1/3)`, give the ascent law. All three are continuous
at release even though the speed equation involves division by the volume.

## ii. Key results

- `EarthScience.sphericalThermal_momentum_buoyancy` gives the oscillator solution.
- `EarthScience.sphericalThermal_height` gives the height on the entire closed interval.

## iii. Table of contents

- A. Conserved quantities and the oscillator
- B. Volume and height during ascent

## iv. References

- [K. A. Emanuel, *Atmospheric Convection*, §2.7, pp. 31–33, dimensionless
  equations (2.7.19)–(2.7.22), release data and ascending solution][emanuel1994convection].
-/

open Real

namespace EarthScience

/-! ## A. Conserved quantities and the oscillator -/

-- The mean value theorem uses derivatives only between the two comparison times.
private lemma eq_at_release {g : ℝ → ℝ} (hc : ContinuousOn g (Set.Icc 0 π))
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt g 0 t)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) π) : g τ = g 0 := by
  rcases hτ.1.eq_or_lt with he | ht
  · exact congrArg g he.symm
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) ht
    (hc.mono (fun _ hy => ⟨hy.1, hy.2.trans hτ.2⟩))
    (fun t hy => hd t ⟨hy.1, hy.2.trans_le hτ.2⟩)
  exact sub_eq_zero.mp (by simpa using ((eq_div_iff (sub_pos.mpr ht).ne').mp hs).symm)

/-- For the thermal released with zero momentum and unit total buoyancy, the
continuous scaled momentum and buoyancy obeying `m' = f` and `f' = -m` in the
open ascent interval equal sine and cosine through the first turning point.

Source: [Emanuel, *Atmospheric Convection*, §2.7, p. 32, (2.7.20)–(2.7.21),
and p. 33, initial data and ascending branch][emanuel1994convection]. -/
public lemma sphericalThermal_momentum_buoyancy {m f : ℝ → ℝ}
    (hm : ContinuousOn m (Set.Icc 0 π)) (hf : ContinuousOn f (Set.Icc 0 π))
    (hm₀ : m 0 = 0) (hf₀ : f 0 = 1)
    (hdm : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt m (f t) t)
    (hdf : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt f (-m t) t)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) π) :
    m τ = Real.sin τ ∧ f τ = Real.cos τ := by
  let E (t : ℝ) := (m t - Real.sin t) ^ 2 + (f t - Real.cos t) ^ 2
  have hc : ContinuousOn E (Set.Icc 0 π) :=
    ((hm.sub Real.continuous_sin.continuousOn).pow 2).add
      ((hf.sub Real.continuous_cos.continuousOn).pow 2)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) π) : HasDerivAt E 0 t := by
    have hx := ((hdm t ht).sub (Real.hasDerivAt_sin t)).fun_pow 2
    have hy := ((hdf t ht).sub (Real.hasDerivAt_cos t)).fun_pow 2
    refine (hx.add hy).congr_deriv ?_
    norm_num [Pi.sub_apply]
    ring
  have he : (m τ - Real.sin τ) ^ 2 + (f τ - Real.cos τ) ^ 2 = 0 := by
    simpa [E, hm₀, hf₀] using eq_at_release hc hd hτ
  obtain ⟨hx, hy⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he
  exact ⟨sub_eq_zero.mp (eq_zero_of_pow_eq_zero hx), sub_eq_zero.mp (eq_zero_of_pow_eq_zero hy)⟩

/-! ## B. Volume and height during ascent -/

private lemma volume_and_buoyancy {v m f : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc 0 π)) (hf : ContinuousOn f (Set.Icc 0 π))
    (hv₀ : v 0 = 0) (hf₀ : f 0 = 1)
    (hdV : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt (fun s => v s ^ (4 / 3 : ℝ)) (m t) t)
    (hdf : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt f (-m t) t)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) π) :
    v τ ^ (4 / 3 : ℝ) + f τ = 1 := by
  let E (t : ℝ) := v t ^ (4 / 3 : ℝ) + f t
  have hc : ContinuousOn E (Set.Icc 0 π) :=
    (hv.rpow_const (p := 4 / 3) (fun _ _ => .inr (by norm_num))).add hf
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) π) : HasDerivAt E 0 t :=
    ((hdV t ht).add (hdf t ht)).congr_deriv (add_neg_cancel _)
  simpa [E, hv₀, hf₀, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
    using eq_at_release hc hd hτ

private lemma height_and_volume {v m z : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc 0 π)) (hz : ContinuousOn z (Set.Icc 0 π))
    (hdv : DifferentiableOn ℝ v (Set.Ioo 0 π))
    (hp : ∀ t ∈ Set.Ioo (0 : ℝ) π, 0 < v t)
    (hv₀ : v 0 = 0) (hz₀ : z 0 = 0)
    (hdV : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt (fun s => v s ^ (4 / 3 : ℝ)) (m t) t)
    (hdz : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt z (m t / v t) t)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) π) :
    z τ = 4 * v τ ^ (1 / 3 : ℝ) := by
  let H (t : ℝ) := z t - 4 * v t ^ (1 / 3 : ℝ)
  have hc : ContinuousOn H (Set.Icc 0 π) :=
    hz.sub ((hv.rpow_const (p := 1 / 3) (fun _ _ => .inr (by norm_num))).const_mul 4)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) π) : HasDerivAt H 0 t := by
    have hn := (hp t ht).ne'
    have hd' := (hdv.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have he := (hdV t ht).unique (hd'.rpow_const (p := 4 / 3) (.inl hn))
    refine ((hdz t ht).sub ((hd'.rpow_const (p := 1 / 3) (.inl hn)).const_mul 4)).congr_deriv ?_
    rw [he, show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num, Real.rpow_sub_one hn]
    ring
  apply sub_eq_zero.mp
  simpa [H, hv₀, hz₀, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)]
    using eq_at_release hc hd hτ

/-- **Height of a spherical thermal during ascent.** Let `τ` be time since release
scaled by a constant positive buoyancy frequency. Suppose the scaled volume,
momentum, total buoyancy and height are continuous through the first turning point
and differentiable in the interior. With positive interior volume, the dimensionless
balances and release data give the height throughout `[0, π]`. The speed equation
is imposed only in the interior. The release data specify no initial speed.

Source: [Emanuel, *Atmospheric Convection*, §2.7, pp. 31–33, (2.7.19)–(2.7.22)
and the ascending part of the solution on p. 33][emanuel1994convection]. -/
public theorem sphericalThermal_height
    {v m f z : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc 0 π)) (hm : ContinuousOn m (Set.Icc 0 π))
    (hf : ContinuousOn f (Set.Icc 0 π)) (hz : ContinuousOn z (Set.Icc 0 π))
    (hdv : DifferentiableOn ℝ v (Set.Ioo 0 π))
    (hp : ∀ t ∈ Set.Ioo (0 : ℝ) π, 0 < v t)
    (hv₀ : v 0 = 0) (hm₀ : m 0 = 0) (hf₀ : f 0 = 1) (hz₀ : z 0 = 0)
    (hdV : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt (fun s => v s ^ (4 / 3 : ℝ)) (m t) t)
    (hdm : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt m (f t) t)
    (hdf : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt f (-m t) t)
    (hdz : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt z (m t / v t) t)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) π) :
    z τ = 4 * (1 - Real.cos τ) ^ (1 / 4 : ℝ) := by
  have hfτ := (sphericalThermal_momentum_buoyancy hm hf hm₀ hf₀ hdm hdf hτ).2
  have he := volume_and_buoyancy hv hf hv₀ hf₀ hdV hdf hτ
  rw [hfτ] at he
  have hV : v τ ^ (4 / 3 : ℝ) = 1 - Real.cos τ := eq_sub_iff_add_eq.mpr he
  have hnonneg : 0 ≤ v τ :=
    le_on_closure (f := fun _ => 0) (g := v) (s := Set.Ioo (0 : ℝ) π)
      (fun t ht => (hp t ht).le) continuousOn_const
      (by rwa [closure_Ioo pi_pos.ne]) (by rwa [closure_Ioo pi_pos.ne])
  rw [height_and_volume hv hz hdv hp hv₀ hz₀ hdV hdz hτ, ← hV, ← Real.rpow_mul hnonneg,
    show (4 / 3 : ℝ) * (1 / 4) = 1 / 3 by norm_num]

end EarthScience
