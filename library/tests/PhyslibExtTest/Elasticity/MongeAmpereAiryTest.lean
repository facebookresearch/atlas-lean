/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Elasticity.MongeAmpereAiry

/-!
# Monge–Ampère bracket and Airy stress checks

Concrete consumers of `PhyslibExt.Elasticity.MongeAmpereAiry`: the bracket of the quadratic
`(x² + y²)/2` with itself, and the Airy stress tensor of the cubic `x² y` and its divergence.

## i. Overview

These are elaboration and non-vacuity checks, not new results. The second derivatives of the two
polynomials are computed from their first derivatives.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. The bracket of a quadratic with itself
- B. The Airy stress tensor of `x² y`

## iv. References

- `PhyslibExt.Elasticity.MongeAmpereAiry`
-/

open ContinuousLinearMap Elasticity.MongeAmpereAiry

/-! ## A. The bracket of a quadratic with itself -/

/-- The first derivative of $w(x, y) = (x^2 + y^2)/2$ at $q$ is $q_1\,dx + q_2\,dy$. -/
private lemma fderiv_quad :
    fderiv ℝ (fun p : ℝ × ℝ ↦ (p.1 * p.1 + p.2 * p.2) / 2) =
      fun q ↦ q.1 • fst ℝ ℝ ℝ + q.2 • snd ℝ ℝ ℝ := by
  funext q
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fun_mul (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fun_mul (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have h := (h1.fun_add h2).mul_const (1 / 2 : ℝ)
  have hw : (fun p : ℝ × ℝ ↦ (p.1 * p.1 + p.2 * p.2) / 2) =
      fun p ↦ (p.1 * p.1 + p.2 * p.2) * (1 / 2) := by
    funext p
    ring
  rw [hw, h.fderiv]
  ext <;> simp <;> ring

/-- The second derivative of $w(x, y) = (x^2 + y^2)/2$ is the identity bilinear form. -/
private lemma fderiv_fderiv_quad (p : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ (p.1 * p.1 + p.2 * p.2) / 2) p =
      (fst ℝ ℝ ℝ).smulRight (fst ℝ ℝ ℝ) + (snd ℝ ℝ ℝ).smulRight (snd ℝ ℝ ℝ) := by
  rw [fderiv_quad]
  exact (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul_const (fst ℝ ℝ ℝ)).fun_add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).smul_const (snd ℝ ℝ ℝ))).fderiv

/-- For $w(x, y) = (x^2 + y^2)/2$, $\frac{1}{2}[w, w] = 1$ at every point. -/
example (p : ℝ × ℝ) :
    mongeAmpereBracket (fun p : ℝ × ℝ ↦ (p.1 * p.1 + p.2 * p.2) / 2)
      (fun p : ℝ × ℝ ↦ (p.1 * p.1 + p.2 * p.2) / 2) p / 2 = 1 := by
  rw [mongeAmpereBracket_self_div_two, fderiv_fderiv_quad]
  simp

/-! ## B. The Airy stress tensor of $x^2 y$ -/

/-- The first derivative of $\Phi(x, y) = x^2 y$ at $q$ is $2 q_1 q_2\,dx + q_1^2\,dy$. -/
private lemma fderiv_cubic :
    fderiv ℝ (fun p : ℝ × ℝ ↦ p.1 * p.1 * p.2) =
      fun q ↦ (2 * q.1 * q.2) • fst ℝ ℝ ℝ + (q.1 * q.1) • snd ℝ ℝ ℝ := by
  funext q
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fun_mul
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).fun_mul (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  rw [h.fderiv]
  ext <;> simp
  ring

/-- The second derivative of $\Phi(x, y) = x^2 y$ at $p$. -/
private lemma fderiv_fderiv_cubic (p : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ p.1 * p.1 * p.2) p =
      ((2 * p.2) • fst ℝ ℝ ℝ + (2 * p.1) • snd ℝ ℝ ℝ).smulRight (fst ℝ ℝ ℝ) +
        ((2 * p.1) • fst ℝ ℝ ℝ).smulRight (snd ℝ ℝ ℝ) := by
  rw [fderiv_cubic]
  have hc₁ : HasFDerivAt (fun q : ℝ × ℝ ↦ 2 * q.1 * q.2)
      ((2 * p.2) • fst ℝ ℝ ℝ + (2 * p.1) • snd ℝ ℝ ℝ) p := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul 2).fun_mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    convert h using 1
    ext <;> simp
    ring
  have hc₂ : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.1) ((2 * p.1) • fst ℝ ℝ ℝ) p := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fun_mul (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    convert h using 1
    ext <;> simp
    ring
  exact ((hc₁.smul_const (fst ℝ ℝ ℝ)).fun_add (hc₂.smul_const (snd ℝ ℝ ℝ))).fderiv

/-- For $\Phi(x, y) = x^2 y$, $\sigma(\Phi) = \begin{pmatrix} 0 & -2x \\ -2x & 2y \end{pmatrix}$. -/
example (p : ℝ × ℝ) :
    airyStress (fun p : ℝ × ℝ ↦ p.1 * p.1 * p.2) p = !![0, -(2 * p.1); -(2 * p.1), 2 * p.2] := by
  rw [airyStress, fderiv_fderiv_cubic]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Airy stress tensor of $\Phi(x, y) = x^2 y$ is divergence free, by the module's theorem
applied to a polynomial. -/
example (p : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ airyStress (fun p : ℝ × ℝ ↦ p.1 * p.1 * p.2) q 0 0) p (1, 0) +
        fderiv ℝ (fun q ↦ airyStress (fun p : ℝ × ℝ ↦ p.1 * p.1 * p.2) q 0 1) p (0, 1) = 0 ∧
      fderiv ℝ (fun q ↦ airyStress (fun p : ℝ × ℝ ↦ p.1 * p.1 * p.2) q 1 0) p (1, 0) +
        fderiv ℝ (fun q ↦ airyStress (fun p : ℝ × ℝ ↦ p.1 * p.1 * p.2) q 1 1) p (0, 1) = 0 :=
  airyStress_div_eq_zero (by fun_prop)
