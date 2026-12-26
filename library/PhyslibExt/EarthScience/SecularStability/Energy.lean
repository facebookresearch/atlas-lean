/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-!
# Conserved weighted sums in a linear secular system

A positive diagonal symmetrizer gives a time-independent bound on each squared amplitude.

## i. Overview

For `h' = A k` and `k' = -A h`, differentiation of the weighted sum of squares
gives twice the difference of two values of the same symmetric bilinear form.
This works separately for the eccentricity and inclination variables in the
linear Lagrange–Laplace equations.

## ii. Key results

`weighted_energy` proves conservation and the component bounds directly from
the equations and weighted symmetry, without choosing a basis of modes.

## iii. Table of contents

- A. Symmetry of the weighted pairing
- B. Conservation and component bounds

## iv. References

- Mathlib, `Data.Matrix.Mul`, `Matrix.dotProduct_transpose_mulVec`.
- Mathlib, `Analysis.Calculus.Deriv.Add`, `HasDerivAt.fun_sum`.
- Mathlib, `Analysis.Calculus.MeanValue`, `is_const_of_deriv_eq_zero`.
-/

namespace PhyslibExt.EarthScience.SecularStability

open Matrix

/-! ## A. Symmetry of the weighted pairing -/

private lemma weighted_pairing {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {w : Fin N → ℝ}
    (hA : (diagonal w * A).IsSymm) (x y : Fin N → ℝ) :
    ∑ j, x j * (w j * (A *ᵥ y) j) = ∑ j, y j * (w j * (A *ᵥ x) j) := by
  have h := dotProduct_transpose_mulVec (diagonal w * A) x y
  rw [hA.eq] at h
  simpa only [← mulVec_mulVec, dotProduct, mulVec_diagonal] using h

/-! ## B. Conservation and component bounds -/

/-- Let the real matrix `A` have positive weights `w` such that `diagonal w * A` is symmetric.
For every solution of `h' = A k`, `k' = -A h` on the real line, the weighted sum of
`h j ^ 2 + k j ^ 2` stays equal to its initial value. Each squared amplitude is at most
that initial sum divided by its own weight. -/
public lemma weighted_energy {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ)
    (hw : ∀ j, 0 < w j) (hA : (Matrix.diagonal w * A).IsSymm) (hv kv : ℝ → Fin N → ℝ)
    (hh : ∀ t, HasDerivAt hv (A *ᵥ kv t) t) (hk : ∀ t, HasDerivAt kv (-(A *ᵥ hv t)) t) :
    ∀ t, (∑ j, w j * (hv t j ^ 2 + kv t j ^ 2)) =
      (∑ j, w j * (hv 0 j ^ 2 + kv 0 j ^ 2)) ∧
      ∀ j, hv t j ^ 2 + kv t j ^ 2 ≤
        (w j)⁻¹ * ∑ i, w i * (hv 0 i ^ 2 + kv 0 i ^ 2) := by
  let E (t : ℝ) := ∑ j, w j * (hv t j ^ 2 + kv t j ^ 2)
  have hd (s : ℝ) : HasDerivAt E 0 s := by
    have h (j : Fin N) : HasDerivAt (fun t => w j * (hv t j ^ 2 + kv t j ^ 2))
        (2 * (hv s j * (w j * (A *ᵥ kv s) j) - kv s j * (w j * (A *ᵥ hv s) j))) s := by
      have dh := hasDerivAt_pi.mp (hh s) j
      have dk := hasDerivAt_pi.mp (hk s) j
      simp only [pow_two]
      apply (((dh.mul dh).add (dk.mul dk)).const_mul (w j)).congr_deriv
      rw [Pi.neg_apply]
      ring
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)
    rwa [← Finset.mul_sum, Finset.sum_sub_distrib, weighted_pairing hA, sub_self, mul_zero] at hs
  intro t
  have he : E t = E 0 := is_const_of_deriv_eq_zero (f := E)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  refine ⟨he, fun j => (le_inv_mul_iff₀ (hw j)).mpr ?_⟩
  apply le_trans _ he.le
  exact Finset.single_le_sum (f := fun i => w i * (hv t i ^ 2 + kv t i ^ 2))
    (fun i _ => mul_nonneg (hw i).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (Finset.mem_univ j)

end PhyslibExt.EarthScience.SecularStability
