/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.WaveCrestsAndRays
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

/-!
# Tests for wave crests and rays

Use a phase with nonzero mixed partials and a finite-depth gravity wave.

## i. Overview

For `Ω = -x`, the wavenumber changes on a stationary ray but its frequency is constant.
A separate example distinguishes time independence on one ray from time independence of
the whole branch. We also test `Ω = 2t` and a gravity wave with unit depth, unit gravity
and zero current.

## ii. Key results

The tests exercise the signs of momentum and frequency transport, constancy of the absolute
frequency in the autonomous case, and the group velocity in still water.

## iii. Table of contents

* A. Stationary rays with changing wavenumber or frequency
* B. A travelling gravity wave

## iv. References

* `PhyslibExt.FluidDynamics.WaveCrestsAndRays`

## A. Stationary rays with changing wavenumber or frequency
-/

open FluidDynamics MetaMathlibExt Set Real

-- On t > 0 choose θ = xt and Ω = -x. Along X = 2 we have K = t and W = -2.
example :
    let θ := fun z : Fin 2 → ℝ => z 0 * z 1
    let K := fun s : ℝ => partialDeriv θ 0 ![2, s]
    let W := fun s : ℝ => -partialDeriv θ 1 ![2, s]
    HasDerivAt K 1 1 ∧ W 1 = W 3 := by
  intro θ K W
  let Ω := fun y : Fin 3 → ℝ => -y 1
  have hx (z : Fin 2 → ℝ) : partialDeriv θ 0 z = z 1 := by simp [partialDeriv, θ]
  have ht (z : Fin 2 → ℝ) : partialDeriv θ 1 z = z 0 := by simp [partialDeriv, θ]
  have hΩ (y : Fin 3 → ℝ) : partialDeriv Ω 1 y = -1 := by simp [partialDeriv, Ω]
  have hq (y : Fin 3 → ℝ) : partialDeriv Ω 0 y = 0 := by simp [partialDeriv, Ω]
  have hr := dispersiveRay_equations (I := univ) (J := Ioi 0) (L := Ioi 0)
    (θ := θ) (Ω := Ω) (X := fun _ => 2) isOpen_univ isPreconnected_univ isOpen_Ioi
    isPreconnected_Ioi isOpen_Ioi isPreconnected_Ioi (Subset.refl _)
    (by unfold θ; fun_prop) (by intro z _ hz; rw [hx]; exact hz)
    (by intros; unfold Ω; fun_prop) (by intro z _ _; rw [ht]; rfl)
    contDiffOn_const (fun _ _ => mem_univ _)
    (by intro s _; simp [hq])
  constructor
  · simpa only [hΩ, neg_neg] using (hr.1 1 one_pos).2.1
  · have hsteady (q x t s : ℝ) : Ω ![q, x, t] = Ω ![q, x, s] := rfl
    exact hr.2 (fun q x _ t _ s _ => hsteady q x t s) 1 one_pos 3 (by norm_num)

-- Freezing q = 1 hides the time dependence of this branch, but q = 2 detects it.
example :
    let Ω := fun y : Fin 3 → ℝ => (y 0 - 1) ^ 2 * y 2
    (∀ t s : ℝ, Ω ![1, 0, t] = Ω ![1, 0, s]) ∧
      ¬ (∀ q : ℝ, ∀ x ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ),
        Ω ![q, x, t] = Ω ![q, x, s]) := by
  intro Ω
  constructor
  · intro t s
    norm_num [Ω]
  · intro h
    have hh := h 2 0 (mem_univ _) 1 one_pos 2 (by norm_num)
    norm_num [Ω] at hh

-- An explicitly time-dependent branch has nonconstant W despite the stationary ray.
-- With θ = x - t², Ω = 2t, the predicted frequency derivative is 2, not zero or -2.
example (s : ℝ) :
    let θ := fun z : Fin 2 → ℝ => z 0 - z 1 ^ 2
    HasDerivAt (fun r => -partialDeriv θ 1 ![0, r]) 2 s := by
  intro θ
  let Ω := fun y : Fin 3 → ℝ => 2 * y 2
  have hx (z : Fin 2 → ℝ) : partialDeriv θ 0 z = 1 := by
    simp [partialDeriv, θ]
  have ht (z : Fin 2 → ℝ) : partialDeriv θ 1 z = -(2 * z 1) := by
    simpa [partialDeriv, θ, Pi.single_apply] using
      ((((hasDerivAt_id' (0 : ℝ)).const_add (z 1)).pow 2).const_sub (z 0)).deriv
  have hΩ (y : Fin 3 → ℝ) : partialDeriv Ω 2 y = 2 := by simp [partialDeriv, Ω]
  have hq (y : Fin 3 → ℝ) : partialDeriv Ω 0 y = 0 := by simp [partialDeriv, Ω]
  have hr := dispersiveRay_equations (I := univ) (J := univ) (L := univ)
    (θ := θ) (Ω := Ω) (X := fun _ => 0) isOpen_univ isPreconnected_univ isOpen_univ
    isPreconnected_univ isOpen_univ isPreconnected_univ (Subset.refl _)
    (by unfold θ; fun_prop) (by intro z _ _; rw [hx]; exact one_pos)
    (by intros; unfold Ω; fun_prop) (by intro z _ _; rw [ht, neg_neg]; rfl)
    contDiffOn_const (fun _ _ => mem_univ _)
    (by intro t _; simp [hq])
  simpa only [hΩ] using (hr.1 s (mem_univ _)).2.2.1

/-! ## B. A travelling gravity wave -/

example (t : ℝ) :
    let σ := fun y : Fin 2 → ℝ => √(y 0 * tanh (y 0))
    let v := partialDeriv σ 0 ![1, 0]
    let X := fun s => v * s
    let θ := fun z : Fin 2 → ℝ => z 0 - √(tanh 1) * z 1
    let K := fun s => partialDeriv θ 0 ![X s, s]
    let W := fun s => -partialDeriv θ 1 ![X s, s]
    HasDerivAt X v t ∧ HasDerivAt K 0 t ∧ HasDerivAt W 0 t := by
  intro σ v X θ K W
  have hx (z : Fin 2 → ℝ) : partialDeriv θ 0 z = 1 := by
    simp [partialDeriv, θ]
  have ht (z : Fin 2 → ℝ) : partialDeriv θ 1 z = -√(tanh 1) := by
    simp [partialDeriv, θ]
  have h := surfaceGravityRay_equations (I := univ) (J := univ) (L := univ)
    (θ := θ) (h := fun _ => 1) (g := 1) (U := fun _ => 0) (X := X)
    isOpen_univ isPreconnected_univ isOpen_univ isPreconnected_univ isOpen_univ
    isPreconnected_univ (Subset.refl _) one_pos contDiffOn_const (fun _ _ => one_pos)
    contDiffOn_const (by unfold θ; fun_prop) (by intro z _ _; rw [hx]; exact one_pos)
    (by unfold X; fun_prop) (fun _ _ => mem_univ _)
  have hr := h (by intro z _ _; simp [ht, hx]) (by
    intro s _
    simp only [hx]
    simp [X, v, σ, partialDeriv, Matrix.vecHead]) t (mem_univ _)
  obtain ⟨dx, dk, dw⟩ := hr
  refine ⟨?_, ?_, ?_⟩
  · simp only [hx] at dx
    simpa [v, σ, partialDeriv, Matrix.vecHead] using dx
  · simpa [partialDeriv, Pi.single_apply, K] using dk
  · simpa [partialDeriv, Pi.single_apply, W] using dw
