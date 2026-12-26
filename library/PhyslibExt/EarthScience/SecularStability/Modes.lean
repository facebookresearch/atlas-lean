/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Modes of a linear secular system

A real diagonalization gives sine and cosine expansions with the same phases and coefficients.

## i. Overview

For the system `h' = A k`, `k' = -A h`, each row of the change of coordinates `Q`
gives a planar rotation. Its initial coordinates determine one amplitude and phase.
Multiplication by `P` then gives the components of the original solution.

## ii. Key results

`modal_expansion` applies to every solution on the real line, including constant modes
and repeated frequencies. It takes the diagonalization as input.

## iii. Table of contents

- A. A single rotating pair
- B. Projection and reconstruction

## iv. References

- Mathlib, `Analysis.Calculus.MeanValue`, `is_const_of_deriv_eq_zero`.
- Mathlib, `Analysis.SpecialFunctions.Complex.Arg`, `Complex.norm_mul_sin_arg` and
  `Complex.norm_mul_cos_arg`, including the zero vector.
- Mathlib, `Data.Matrix.Mul`, `Matrix.mulVec_mulVec` and `Matrix.mulVec_diagonal`.
-/

namespace PhyslibExt.EarthScience.SecularStability

open Matrix

/-! ## A. A single rotating pair -/

-- Rotating from the intermediate time s to a fixed time t gives a constant first component.
private lemma first_component (g : ℝ) (x y : ℝ → ℝ)
    (hx : ∀ s, HasDerivAt x (g * y s) s) (hy : ∀ s, HasDerivAt y (-(g * x s)) s) (t : ℝ) :
    x t = x 0 * Real.cos (g * t) + y 0 * Real.sin (g * t) := by
  let f (s : ℝ) := x s * Real.cos (g * (t - s)) + y s * Real.sin (g * (t - s))
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have hθ := ((hasDerivAt_id' s).const_sub t).const_mul g
    convert ((hx s).mul hθ.cos).add ((hy s).mul hθ.sin) using 1
    ring
  have h := is_const_of_deriv_eq_zero (f := f) (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  simpa [f] using h

private lemma single_mode (g : ℝ) (x y : ℝ → ℝ)
    (hx : ∀ s, HasDerivAt x (g * y s) s) (hy : ∀ s, HasDerivAt y (-(g * x s)) s) :
    ∃ a b : ℝ, ∀ t, x t = a * Real.sin (g * t + b) ∧ y t = a * Real.cos (g * t + b) := by
  let z : ℂ := ⟨y 0, x 0⟩
  have hs : ‖z‖ * Real.sin z.arg = x 0 := Complex.norm_mul_sin_arg z
  have hc : ‖z‖ * Real.cos z.arg = y 0 := Complex.norm_mul_cos_arg z
  refine ⟨‖z‖, z.arg, fun t => ?_⟩
  constructor
  · rw [first_component g x y hx hy t, ← hs, ← hc, Real.sin_add]
    ring
  · have h := first_component (-g) y x (fun s => by simpa using hy s)
      (fun s => by simpa using hx s) t
    rw [h, neg_mul, Real.cos_neg, Real.sin_neg, ← hs, ← hc, Real.cos_add]
    ring

/-! ## B. Projection and reconstruction -/

private lemma row_derivative {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    {v : ℝ → Fin N → ℝ} {d : Fin N → ℝ} {t : ℝ} (hd : HasDerivAt v d t) :
    HasDerivAt (fun s => (Q *ᵥ v s) i) ((Q *ᵥ d) i) t := by
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun j s => Q i j * v s j)
    (A' := fun j => Q i j * d j) fun j _ => (hasDerivAt_pi.mp hd j).const_mul (Q i j)

/-- Given real matrices satisfying `P Q = 1` and `Q A = diag(g) Q`, every solution of
`h' = A k`, `k' = -A h` is a sum of sine and cosine modes of frequencies `g i`.
The phase of each mode is shared by all components. Neither the frequency nor
the initial amplitude needs to be nonzero. -/
public lemma modal_expansion {N : ℕ} (A P Q : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ)
    (hPQ : P * Q = 1) (hQA : Q * A = Matrix.diagonal g * Q) (hv kv : ℝ → Fin N → ℝ)
    (hh : ∀ t, HasDerivAt hv (A *ᵥ kv t) t) (hk : ∀ t, HasDerivAt kv (-(A *ᵥ hv t)) t) :
    ∃ (e : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
      hv t j = ∑ i, e j i * Real.sin (g i * t + β i) ∧
      kv t j = ∑ i, e j i * Real.cos (g i * t + β i) := by
  have project (v : Fin N → ℝ) (i : Fin N) : (Q *ᵥ A *ᵥ v) i = g i * (Q *ᵥ v) i := by
    rw [mulVec_mulVec, hQA, ← mulVec_mulVec, mulVec_diagonal]
  have modes (i : Fin N) : ∃ a b : ℝ, ∀ t,
      (Q *ᵥ hv t) i = a * Real.sin (g i * t + b) ∧
      (Q *ᵥ kv t) i = a * Real.cos (g i * t + b) := by
    apply single_mode (g i) (fun t => (Q *ᵥ hv t) i) (fun t => (Q *ᵥ kv t) i)
    · intro t
      have h := row_derivative Q i (hh t)
      rwa [project] at h
    · intro t
      have h := row_derivative Q i (hk t)
      rwa [mulVec_neg, Pi.neg_apply, project] at h
  choose r β h using modes
  refine ⟨fun j i => P j i * r i, β, fun t j => ?_⟩
  have recover (v : Fin N → ℝ) : v j = ∑ i, P j i * (Q *ᵥ v) i := by
    change v j = (P *ᵥ Q *ᵥ v) j
    rw [mulVec_mulVec, hPQ, one_mulVec]
  constructor
  · rw [recover (hv t)]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i t).1, mul_assoc]
  · rw [recover (kv t)]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i t).2, mul_assoc]

end PhyslibExt.EarthScience.SecularStability
