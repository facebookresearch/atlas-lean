/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Polynomial.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.LinearAlgebra.Matrix.Charpoly.PositiveEigenvalue

/-!
# Hurwitz-unstable and D-unstable real matrices

A real square matrix is Hurwitz-unstable if it has a complex eigenvalue with positive real part,
and D-unstable if $AD$ is Hurwitz-unstable for some positive diagonal matrix $D$. These are
instability notions for the linearization at an equilibrium, in contrast to the Hurwitz stability
of `Matrix.IsHurwitz`. This file relates them to the characteristic polynomial
$p_A(t) = \det(tI - A)$: a $k \times k$ matrix with $\operatorname{sign} \det A = (-1)^{k-1}$ has a
positive real eigenvalue, and a matrix that is not Hurwitz-unstable has $p_A > 0$ on $(0, \infty)$
and $(-1)^k \det A \ge 0$.

## Main definitions

* `Matrix.IsHurwitzUnstable`: some complex eigenvalue has positive real part.
* `Matrix.IsDUnstable`: $AD$ is Hurwitz-unstable for some positive diagonal $D$.

## Main results

* `Matrix.exists_pos_mem_spectrum_of_neg_one_pow_succ_mul_det_pos`: a $k \times k$ real matrix
  with $(-1)^{k+1} \det A > 0$ has a positive real eigenvalue. This generalizes
  `Matrix.exists_pos_mem_spectrum_of_det_neg`, the case of even $k$.
* `Matrix.eval_charpoly_pos_of_not_isHurwitzUnstable` and
  `Matrix.neg_one_pow_mul_det_nonneg_of_not_isHurwitzUnstable`.
* `Matrix.IsHurwitzUnstable.isDUnstable`: Hurwitz-unstable matrices are D-unstable.

## References

* [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
  reaction networks*][vassena2023unstable]
-/

@[expose] public section

namespace Matrix

open Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Hurwitz-unstable matrices.** A real square matrix is *Hurwitz-unstable* if it has a complex
eigenvalue with positive real part.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (§2, p. 5)][vassena2023unstable]. -/
def IsHurwitzUnstable (A : Matrix n n ℝ) : Prop :=
  ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re

/-- **D-unstable matrices.** A real square matrix $A$ is *D-unstable* if $AD$ is Hurwitz-unstable
for some diagonal matrix $D$ with positive diagonal entries.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (§5, p. 10)][vassena2023unstable]. -/
def IsDUnstable (A : Matrix n n ℝ) : Prop :=
  ∃ d : n → ℝ, (∀ i, 0 < d i) ∧ (A * diagonal d).IsHurwitzUnstable

theorem ofReal_mem_spectrum_map_iff {A : Matrix n n ℝ} {μ : ℝ} :
    (μ : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔ μ ∈ spectrum ℝ A := by
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly, charpoly_map, IsRoot,
    IsRoot, ← Complex.coe_algebraMap, eval_map, eval₂_hom, Complex.coe_algebraMap,
    Complex.ofReal_eq_zero]

theorem isHurwitzUnstable_of_pos_mem_spectrum {A : Matrix n n ℝ} {μ : ℝ} (hμ : 0 < μ)
    (h : μ ∈ spectrum ℝ A) : A.IsHurwitzUnstable :=
  ⟨μ, ofReal_mem_spectrum_map_iff.mpr h, by simpa using hμ⟩

/-- **Empty matrices are not Hurwitz-unstable.** A real square matrix indexed by an empty type is
not Hurwitz-unstable. Corollary of `spectrum.of_subsingleton`.

Source: derived here. -/
theorem not_isHurwitzUnstable_of_isEmpty [IsEmpty n] (A : Matrix n n ℝ) :
    ¬ A.IsHurwitzUnstable := by
  simp [Matrix.IsHurwitzUnstable, spectrum.of_subsingleton]

/-- **Hurwitz-unstable matrices are D-unstable.** A Hurwitz-unstable real square matrix is
D-unstable.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (§5, p. 10)][vassena2023unstable]. -/
theorem IsHurwitzUnstable.isDUnstable {A : Matrix n n ℝ} (h : A.IsHurwitzUnstable) :
    A.IsDUnstable :=
  ⟨fun _ => 1, fun _ => one_pos, by rwa [diagonal_one, mul_one]⟩

/-- **The characteristic polynomial at zero.** For a $k \times k$ real matrix $A$, the
characteristic polynomial $p_A(t) = \det(tI - A)$ satisfies $p_A(0) = (-1)^k \det A$. Corollary of
`Matrix.eval_charpoly` and `Matrix.det_neg`.

Source: derived here. -/
theorem eval_zero_charpoly (A : Matrix n n ℝ) :
    A.charpoly.eval 0 = (-1) ^ Fintype.card n * A.det := by
  simp only [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg]

/-- A monic real polynomial that is negative at `0` has a positive root. -/
private theorem exists_pos_isRoot_of_eval_zero_neg {p : ℝ[X]} (hp : p.Monic) (h0 : p.eval 0 < 0) :
    ∃ y, 0 < y ∧ p.IsRoot y := by
  by_contra h
  push Not at h
  have hroots : ∀ y, p.IsRoot y → y < 0 := fun y hy =>
    lt_of_le_of_ne (not_lt.mp fun hpos => h y hpos hy) fun h' => by
      rw [h'] at hy
      exact h0.ne hy.eq_zero
  have := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hroots
    (by rw [hp.leadingCoeff]; exact zero_le_one)
  linarith

/-- **A determinant of sign $(-1)^{k-1}$ gives a positive real eigenvalue.** If a $k \times k$ real
matrix $A$ satisfies $(-1)^{k+1} \det A > 0$, that is, $\operatorname{sign} \det A = (-1)^{k-1}$,
then $A$ has a positive real eigenvalue. For even $k$ this is
`Matrix.exists_pos_mem_spectrum_of_det_neg`.

Source: derived here. -/
theorem exists_pos_mem_spectrum_of_neg_one_pow_succ_mul_det_pos {A : Matrix n n ℝ}
    (h : 0 < (-1) ^ (Fintype.card n + 1) * A.det) : ∃ μ : ℝ, 0 < μ ∧ μ ∈ spectrum ℝ A := by
  rcases Nat.even_or_odd (Fintype.card n) with hk | hk
  · rw [pow_succ, hk.neg_one_pow] at h
    exact exists_pos_mem_spectrum_of_det_neg hk (by linarith)
  · have h0 : A.charpoly.eval 0 < 0 := by
      rw [eval_zero_charpoly, hk.neg_one_pow]
      rw [pow_succ, hk.neg_one_pow] at h
      linarith
    obtain ⟨μ, hμ, hroot⟩ := exists_pos_isRoot_of_eval_zero_neg A.charpoly_monic h0
    exact ⟨μ, hμ, mem_spectrum_iff_isRoot_charpoly.mpr hroot⟩

/-- **Characteristic polynomials of matrices without unstable eigenvalues.** If a real square
matrix $A$ is not Hurwitz-unstable, its characteristic polynomial $p_A(t) = \det(tI - A)$ is
positive on $(0, \infty)$.

Source: derived here. -/
theorem eval_charpoly_pos_of_not_isHurwitzUnstable {A : Matrix n n ℝ}
    (h : ¬ A.IsHurwitzUnstable) {t : ℝ} (ht : 0 < t) : 0 < A.charpoly.eval t := by
  refine zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun y hy => ?_)
    (by rw [A.charpoly_monic.leadingCoeff]; exact zero_le_one)
  by_contra hle
  exact h (isHurwitzUnstable_of_pos_mem_spectrum (ht.trans_le (not_lt.mp hle))
    (mem_spectrum_iff_isRoot_charpoly.mpr hy))

/-- **Determinants of matrices without unstable eigenvalues.** If a $k \times k$ real matrix $A$
is not Hurwitz-unstable, then $(-1)^k \det A \ge 0$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (the proof of Lemma 20, p. 11)][vassena2023unstable], for the principal
submatrices of an unstable core. -/
theorem neg_one_pow_mul_det_nonneg_of_not_isHurwitzUnstable {A : Matrix n n ℝ}
    (h : ¬ A.IsHurwitzUnstable) : 0 ≤ (-1) ^ Fintype.card n * A.det := by
  rw [← eval_zero_charpoly]
  by_cases h0 : A.charpoly.IsRoot 0
  · rw [h0.eq_zero]
  refine (zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun y hy => ?_)
    (by rw [A.charpoly_monic.leadingCoeff]; exact zero_le_one)).le
  refine lt_of_le_of_ne (not_lt.mp fun hpos => h ?_) fun hy0 => h0 (by rwa [hy0] at hy)
  exact isHurwitzUnstable_of_pos_mem_spectrum hpos (mem_spectrum_iff_isRoot_charpoly.mpr hy)

end Matrix
