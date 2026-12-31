/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coefficients of the linear secular equations

The matrices for eccentricity and inclination share a positive diagonal weight.

## i. Overview

For a pair of planets, multiplying a row by its circular angular momentum introduces
the square of the mean motion. Kepler's relation cancels the central mass factor.
The ratio for an exterior perturber leaves the reciprocal of the larger axis in
either order. This makes the two weighted off-diagonal entries equal.

## ii. Key results

- `weighted_symmetry` proves the symmetry of both weighted matrices.
- `secularLambda_pos` provides the positive weights for the spectral and energy arguments.

## iii. Table of contents

- A. Laplace coefficients and planetary parameters
- B. Pairwise symmetry

## iv. References

- [R. Fitzpatrick, *Introduction to Celestial Mechanics*
  (2nd ed., Secular evolution of planetary orbits, (10.59)–(10.70))][fitzpatricksecular]
  gives the ratios, mean motions and matrices for eight planets. The definitions below
  allow any finite number of planets. The weighted identities are derived here.
-/

open Matrix

namespace PhyslibExt.EarthScience.SecularStability

noncomputable section

/-! ## A. Laplace coefficients and planetary parameters -/

/-- Laplace coefficient.
$b_s^{(l)}(\alpha) = \frac{1}{\pi}\int_0^{2\pi}\frac{\cos(l\psi)}{\Delta^s}\,d\psi$ with
$\Delta = 1 - 2\alpha\cos\psi + \alpha^2$.
For distinct planets with positive, distinct semi-major axes, the ratio satisfies
$0 < \alpha < 1$.

Source: [R. Fitzpatrick, *Introduction to Celestial Mechanics*
(2nd ed., Appendix H, (H.52))][fitzpatricksecular]. -/
@[expose] public def laplaceCoeff (s : ℝ) (l : ℕ) (α : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
    Real.cos (l * ψ) / (1 - 2 * α * Real.cos ψ + α ^ 2) ^ s

/-- Semi-major-axis ratio. $\alpha_{jk} = \min(a_j, a_k)/\max(a_j, a_k)$.

Source: [R. Fitzpatrick, *Introduction to Celestial Mechanics*
(2nd ed., Secular evolution of planetary orbits, (10.59))][fitzpatricksecular]. -/
@[expose] public def axisRatio {N : ℕ} (a : Fin N → ℝ) (j k : Fin N) : ℝ :=
  min (a j) (a k) / max (a j) (a k)

/-- Exterior-perturber axis ratio. $\bar\alpha_{jk} = \alpha_{jk}$ if $a_j < a_k$ (perturber
exterior) and $\bar\alpha_{jk} = 1$ otherwise.

Source: [R. Fitzpatrick, *Introduction to Celestial Mechanics*
(2nd ed., Secular evolution of planetary orbits, (10.60))][fitzpatricksecular]. -/
@[expose] public def axisRatioBar {N : ℕ} (a : Fin N → ℝ) (j k : Fin N) : ℝ :=
  if a j < a k then axisRatio a j k else 1

/-- Secular eccentricity matrix. With
$c_{jk} = \frac{n_j}{4}\frac{m_k}{M + m_j}\alpha_{jk}\bar\alpha_{jk}$:
$A_{jj} = \sum_{k \ne j} c_{jk} b_{3/2}^{(1)}(\alpha_{jk})$ and
$A_{jk} = -c_{jk} b_{3/2}^{(2)}(\alpha_{jk})$ for $j \ne k$.

Source: [R. Fitzpatrick, *Introduction to Celestial Mechanics*
(2nd ed., Secular evolution of planetary orbits,
(10.59)–(10.62), (10.67)–(10.68))][fitzpatricksecular]. -/
@[expose] public def secularA {N : ℕ} (M : ℝ) (m a n : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k =>
    if j = k then
      n j / 4 * ∑ l ∈ Finset.univ.erase j,
        m l / (M + m j) * axisRatio a j l * axisRatioBar a j l *
          laplaceCoeff (3 / 2) 1 (axisRatio a j l)
    else
      -(n j / 4) * (m k / (M + m j)) * axisRatio a j k * axisRatioBar a j k *
        laplaceCoeff (3 / 2) 2 (axisRatio a j k)

/-- Secular inclination matrix. $B_{jj} = -A_{jj}$ and $B_{jk} = c_{jk} b_{3/2}^{(1)}(\alpha_{jk})$
for $j \ne k$, with $c_{jk} = \frac{n_j}{4}\frac{m_k}{M + m_j}\alpha_{jk}\bar\alpha_{jk}$.

Source: [R. Fitzpatrick, *Introduction to Celestial Mechanics*
(2nd ed., Secular evolution of planetary orbits,
(10.59)–(10.62), (10.69)–(10.70))][fitzpatricksecular]. -/
@[expose] public def secularB {N : ℕ} (M : ℝ) (m a n : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k =>
    if j = k then -secularA M m a n j j
    else
      (n j / 4) * (m k / (M + m j)) * axisRatio a j k * axisRatioBar a j k *
        laplaceCoeff (3 / 2) 1 (axisRatio a j k)

/-- Circular angular momenta. $\Lambda_j = m_j n_j a_j^2$. -/
@[expose] public def secularLambda {N : ℕ} (m a n : Fin N → ℝ) (j : Fin N) : ℝ :=
  m j * n j * a j ^ 2

/-! ## B. Pairwise symmetry -/

variable {N : ℕ}

/-- Positive masses, semi-major axes and mean motions give positive circular weights. -/
public lemma secularLambda_pos {m a n : Fin N → ℝ} (hm : ∀ j, 0 < m j)
    (ha : ∀ j, 0 < a j) (hn : ∀ j, 0 < n j) (j : Fin N) :
    0 < secularLambda m a n j :=
  mul_pos (mul_pos (hm j) (hn j)) (pow_pos (ha j) 2)

private lemma bar_div_axis {a : Fin N → ℝ} (ha : ∀ j, 0 < a j) (j k : Fin N) :
    axisRatioBar a j k / a j = 1 / max (a j) (a k) := by
  by_cases h : a j < a k
  · rw [axisRatioBar, ite_eq_left h, axisRatio, min_eq_left h.le, max_eq_right h.le]
    field_simp [(ha j).ne', (ha k).ne']
  · rw [axisRatioBar, ite_eq_right h, max_eq_left (le_of_not_gt h)]

private lemma pair_weight {G M : ℝ} {m a n : Fin N → ℝ} (hM : 0 < M)
    (hm : ∀ j, 0 < m j) (ha : ∀ j, 0 < a j)
    (hkep : ∀ j, n j ^ 2 * a j ^ 3 = G * (M + m j)) (j k : Fin N) (b : ℝ) :
    secularLambda m a n j *
        (n j / 4 * (m k / (M + m j)) * axisRatio a j k * axisRatioBar a j k * b) =
      G * m j * m k / 4 * axisRatio a j k * (1 / max (a j) (a k)) * b := by
  have h : n j ^ 2 * a j ^ 2 / (M + m j) = G / a j := by
    rw [div_eq_div_iff (add_pos hM (hm j)).ne' (ha j).ne', mul_assoc, ← pow_succ]
    exact hkep j
  unfold secularLambda
  rw [← bar_div_axis ha j k]
  calc
    _ = (n j ^ 2 * a j ^ 2 / (M + m j)) * (m j * m k / 4) *
          axisRatio a j k * axisRatioBar a j k * b := by ring
    _ = _ := by rw [h]; ring

/-- For positive central mass, planetary masses and semi-major axes, if the mean
motions satisfy Kepler's relation, multiplying either secular matrix on the left by
the diagonal of circular weights gives a symmetric matrix. -/
public lemma weighted_symmetry {G M : ℝ} {m a n : Fin N → ℝ} (hM : 0 < M)
    (hm : ∀ j, 0 < m j) (ha : ∀ j, 0 < a j)
    (hkep : ∀ j, n j ^ 2 * a j ^ 3 = G * (M + m j)) :
    (diagonal (secularLambda m a n) * secularA M m a n).IsSymm ∧
    (diagonal (secularLambda m a n) * secularB M m a n).IsSymm := by
  have hp := pair_weight hM hm ha hkep
  constructor <;> apply Matrix.IsSymm.ext <;> intro j k <;> rw [diagonal_mul, diagonal_mul]
  · by_cases he : j = k
    · subst k
      rfl
    simp only [secularA, ite_eq_right (Ne.symm he), ite_eq_right he]
    simp only [neg_mul, mul_neg, hp]
    unfold axisRatio
    rw [min_comm (a k), max_comm (a k)]
    ring
  · by_cases he : j = k
    · subst k
      rfl
    simp only [secularB, ite_eq_right (Ne.symm he), ite_eq_right he, hp]
    unfold axisRatio
    rw [min_comm (a k), max_comm (a k)]
    ring

end

end PhyslibExt.EarthScience.SecularStability
