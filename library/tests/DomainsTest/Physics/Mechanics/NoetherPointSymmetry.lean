/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.Mechanics.NoetherPointSymmetry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FunProp

/-!
# Tests for Noether's theorem for point symmetries

On the line, the translations `ξ = 1` give two conserved charges: the velocity of a free particle,
`L t x v = v₀² / 2`, a strict symmetry, and the charge `v₀ + c t` in a uniform field,
`L t x v = v₀² / 2 - c x₀`, where `L` changes by the time derivative of the boundary term
`F t x = -c t`.
-/

open Set WantedExt.Physics

-- The derivative of `w ↦ w 0 ^ 2 / 2 - a` at `v`, in the direction `1`, is `v 0`.
private theorem fderiv_halfSq_sub_apply (a : ℝ) (v : Fin 1 → ℝ) :
    fderiv ℝ (fun w : Fin 1 → ℝ => w 0 ^ 2 / 2 - a) v (fun _ => 1) = v 0 := by
  rw [show (fun w : Fin 1 → ℝ => w 0 ^ 2 / 2 - a) = fun w => 2⁻¹ * w 0 ^ 2 - a from
    funext fun w => by ring]
  have h₀ : HasFDerivAt (fun w : Fin 1 → ℝ => w 0)
      (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ) v :=
    hasFDerivAt_apply 0 v
  rw [(((h₀.pow 2).const_mul 2⁻¹).sub_const a).fderiv]
  simp

-- The derivative of `w ↦ w 0 ^ 2 / 2` at `v`, in the direction `1`, is `v 0`.
private theorem fderiv_halfSq_apply (v : Fin 1 → ℝ) :
    fderiv ℝ (fun w : Fin 1 → ℝ => w 0 ^ 2 / 2) v (fun _ => 1) = v 0 := by
  simpa using fderiv_halfSq_sub_apply 0 v

-- The derivative of `y ↦ a - c * y 0` at `x`, in the direction `1`, is `-c`.
private theorem fderiv_sub_mul_apply (a c : ℝ) (x : Fin 1 → ℝ) :
    fderiv ℝ (fun y : Fin 1 → ℝ => a - c * y 0) x (fun _ => 1) = -c := by
  have h₀ : HasFDerivAt (fun w : Fin 1 → ℝ => w 0)
      (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_apply 0 x
  rw [((h₀.const_mul c).const_sub a).fderiv]
  simp

-- **Momentum of a free particle.** For `L t x v = v₀² / 2` on the line, the translations `ξ = 1`
-- are a strict symmetry, and the charge is the velocity: it is the same at any two times.
example (I : Set ℝ) (hI : IsOpen I ∧ I.OrdConnected ∧ I.Nonempty) (q : ℝ → Fin 1 → ℝ)
    (hq : ContDiffOn ℝ 2 q I)
    (hEL : ∀ t ∈ I,
      deriv (fun s => fderiv ℝ (fun w : Fin 1 → ℝ => w 0 ^ 2 / 2) (deriv q s)) t =
        fderiv ℝ (fun _ : Fin 1 → ℝ => deriv q t 0 ^ 2 / 2) (q t))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    deriv q s 0 = deriv q t 0 := by
  have h := noether_pointSymmetry_charge I univ hI isOpen_univ (fun _ _ v => v 0 ^ 2 / 2)
    (by fun_prop) q hq (fun _ _ => mem_univ _) hEL (fun _ _ => 1) contDiffOn_const
    (fun _ _ => 0) contDiffOn_const (fun t _ x _ v => by simp) s hs t ht
  simpa only [fderiv_halfSq_apply, sub_zero] using h

-- **A uniform field needs the boundary term.** For `L t x v = v₀² / 2 - c x₀` on the line, the
-- translations `ξ = 1` change `L` by `-c`, the time derivative of `F t x = -c t`, and the charge
-- `v₀ + c t` is the same at any two times.
example (c : ℝ) (I : Set ℝ) (hI : IsOpen I ∧ I.OrdConnected ∧ I.Nonempty)
    (q : ℝ → Fin 1 → ℝ) (hq : ContDiffOn ℝ 2 q I)
    (hEL : ∀ t ∈ I,
      deriv (fun s => fderiv ℝ (fun w : Fin 1 → ℝ => w 0 ^ 2 / 2 - c * q s 0) (deriv q s)) t =
        fderiv ℝ (fun y : Fin 1 → ℝ => deriv q t 0 ^ 2 / 2 - c * y 0) (q t))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    deriv q s 0 + c * s = deriv q t 0 + c * t := by
  have hF : ∀ t : ℝ, deriv (fun s : ℝ => -(c * s)) t = -c := fun t => by
    have h : HasDerivAt (fun s : ℝ => -(c * s)) (-(c * 1)) t :=
      ((hasDerivAt_id' t).const_mul c).neg
    rw [h.deriv, mul_one]
  have h := noether_pointSymmetry_charge I univ hI isOpen_univ
    (fun _ x v => v 0 ^ 2 / 2 - c * x 0) (by fun_prop) q hq (fun _ _ => mem_univ _) hEL
    (fun _ _ => 1) contDiffOn_const (fun s _ => -(c * s)) (by fun_prop)
    (fun t _ x _ v => by
      rw [fderiv_sub_mul_apply, fderiv_const_apply, hF, fderiv_const_apply]
      simp) s hs t ht
  simp only [fderiv_halfSq_sub_apply] at h
  linarith
