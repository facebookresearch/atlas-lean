/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.TidalEquilibrium.Reduced
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stationarity at fixed total angular momentum

The first variation determines the spin difference, eccentricity and orbital direction.

## i. Overview

Use the orbital vector, the difference of the spin vectors, and the signed
eccentricity as independent variables. To test every direction, we extend a
short line segment through the given point to a globally admissible curve.
Only differentiability at the base point is required.

## ii. Key results

`reduced_critical_iff` characterizes critical points without assuming a nonzero
total angular momentum or choosing an axis for it.

## iii. Table of contents

- A. First variation of the reduced energy
- B. Admissible tests in every direction
- C. Critical point equations

## iv. References

- `PhyslibExt.EarthScience.TidalEquilibrium.Reduced`, for the coordinates and energy.
- Mathlib, `Analysis.Calculus.Deriv.Prod`, `hasDerivAt_pi`.
- Mathlib, `LinearAlgebra.Matrix.DotProduct`, `dotProduct_self_eq_zero`.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

open Matrix Filter
open scoped Topology

noncomputable section

/-! ## A. First variation of the reduced energy -/

private lemma dot_self_deriv {v : ℝ → Fin 3 → ℝ} {p : Fin 3 → ℝ} (hv : HasDerivAt v p 0) :
    HasDerivAt (fun t => v t ⬝ᵥ v t) (2 * (v 0 ⬝ᵥ p)) 0 := by
  rw [two_mul]
  have h : HasDerivAt (fun t => v t ⬝ᵥ v t) ((p ⬝ᵥ v 0) + (v 0 ⬝ᵥ p)) 0 := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i t => v t i * v t i)
      (A' := fun i => p i * v 0 i + v 0 i * p i)
      fun i _ => (hasDerivAt_pi.mp hv i).mul (hasDerivAt_pi.mp hv i)
  rwa [dotProduct_comm p] at h

/-- Directional derivative of the energy at `z` with velocity `w` in the reduced coordinates. -/
private def variation (C D H : ℝ) (L : Fin 3 → ℝ) (z w : OrbitCoord) : ℝ :=
  (((1 + C * H * (1 - z.2.2 ^ 2) / (z.1 ⬝ᵥ z.1) ^ 2) • z.1 - L) ⬝ᵥ w.1) / C +
    D * (z.2.1 ⬝ᵥ w.2.1) + H * z.2.2 / (z.1 ⬝ᵥ z.1) * w.2.2

variable {C D H : ℝ} {L : Fin 3 → ℝ} {z : OrbitCoord}

private lemma energy_deriv (hC : 0 < C) (hz : OrbitCoord.Valid z)
    {γ : ℝ → OrbitCoord} (h0 : γ 0 = z) {w : OrbitCoord}
    (hv : HasDerivAt (fun t => (γ t).1) w.1 0)
    (hd : HasDerivAt (fun t => (γ t).2.1) w.2.1 0)
    (he : HasDerivAt (fun t => (γ t).2.2) w.2.2 0) :
    HasDerivAt (fun t => reducedEnergy C D H L (γ t)) (variation C D H L z w) 0 := by
  have ha := (dot_self_deriv (hv.sub_const L)).div_const (2 * C)
  have hb := ((dot_self_deriv hd).const_mul D).div_const 2
  have hr : 0 < (γ 0).1 ⬝ᵥ (γ 0).1 := by rw [h0]; exact hz.1
  have hc := (((he.fun_pow 2).const_sub 1).const_mul H).fun_div
    ((dot_self_deriv hv).const_mul 2) (mul_pos zero_lt_two hr).ne'
  refine ((ha.add hb).sub hc).congr_deriv ?_
  dsimp only [variation]
  rw [h0, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have hpos := hz.1
  field_simp
  ring

/-! ## B. Admissible tests in every direction -/

private lemma affine_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (x y : F) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x

private lemma variation_zero (hC : 0 < C) (hz : OrbitCoord.Valid z)
    (hc : IsReducedCritical C D H L z) (w : OrbitCoord) : variation C D H L z w = 0 := by
  classical
  let γ (t : ℝ) : OrbitCoord := z + t • w
  have h0 : γ 0 = z := by simp [γ]
  have hv : HasDerivAt (fun t => (γ t).1) w.1 0 := affine_deriv z.1 w.1
  have hd : HasDerivAt (fun t => (γ t).2.1) w.2.1 0 := affine_deriv z.2.1 w.2.1
  have he : HasDerivAt (fun t => (γ t).2.2) w.2.2 0 := affine_deriv z.2.2 w.2.2
  have hr : ∀ᶠ t in 𝓝 0, 0 < (γ t).1 ⬝ᵥ (γ t).1 :=
    continuousAt_const.eventually_lt (dot_self_deriv hv).continuousAt (by rw [h0]; exact hz.1)
  have he' : ∀ᶠ t in 𝓝 0, (γ t).2.2 ^ 2 < 1 :=
    (he.fun_pow 2).continuousAt.eventually_lt continuousAt_const (by rw [h0]; exact hz.2)
  -- The criticality test requires validity for every real time, even far from zero.
  let η (t : ℝ) := if OrbitCoord.Valid (γ t) then γ t else z
  have hη : η =ᶠ[𝓝 0] γ :=
    (hr.and he').mono fun t h => ite_eq_left (show OrbitCoord.Valid (γ t) from h)
  have hvalid (t : ℝ) : OrbitCoord.Valid (η t) := by
    unfold η
    split <;> assumption
  have hηd := ((affine_deriv z w).congr_of_eventuallyEq hη).differentiableAt
  have hη0 := hc η (hη.eq_of_nhds.trans h0) hηd hvalid
  have h := energy_deriv (D := D) (H := H) (L := L) hC hz h0 (w := w) hv hd he
  exact (h.congr_of_eventuallyEq (hη.fun_comp (reducedEnergy C D H L))).deriv.symm.trans hη0

/-! ## C. Critical point equations -/

/-- At any admissible point with positive constants, criticality of the reduced energy
is equivalent to zero spin difference, zero eccentricity and an explicit relation
between the total and orbital angular momentum vectors. -/
public lemma reduced_critical_iff {C D H : ℝ} {L : Fin 3 → ℝ} {z : OrbitCoord}
    (hC : 0 < C) (hD : 0 < D) (hH : 0 < H) (hz : OrbitCoord.Valid z) :
    IsReducedCritical C D H L z ↔
      z.2.1 = 0 ∧ z.2.2 = 0 ∧ L = (1 + C * H / (z.1 ⬝ᵥ z.1) ^ 2) • z.1 := by
  constructor
  · intro hc
    have h := variation_zero hC hz hc
    have hd : z.2.1 = 0 := by
      simpa [variation, hD.ne'] using h (0, z.2.1, 0)
    have he : z.2.2 = 0 := by
      simpa [variation, hH.ne', hz.1.ne'] using h (0, 0, 1)
    refine ⟨hd, he, ?_⟩
    let v := (1 + C * H / (z.1 ⬝ᵥ z.1) ^ 2) • z.1 - L
    have hv : v ⬝ᵥ v = 0 := by
      simpa only [variation, he, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one,
        dotProduct_zero, mul_zero, add_zero, div_eq_zero_iff, hC.ne', or_false] using h (v, 0, 0)
    exact (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hv)).symm
  · rintro ⟨hd, he, hL⟩ γ h0 hγ _
    let w : OrbitCoord :=
      (deriv (fun t => (γ t).1) 0, deriv (fun t => (γ t).2.1) 0,
        deriv (fun t => (γ t).2.2) 0)
    have h := energy_deriv (D := D) (H := H) (L := L) hC hz h0 (w := w)
      hγ.fst.hasDerivAt hγ.snd.fst.hasDerivAt hγ.snd.snd.hasDerivAt
    rw [h.deriv]
    simp [variation, hd, he, hL]

end

end PhyslibExt.EarthScience.TidalEquilibrium
