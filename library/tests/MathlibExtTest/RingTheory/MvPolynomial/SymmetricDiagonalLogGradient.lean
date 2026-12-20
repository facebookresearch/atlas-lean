/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.SymmetricDiagonalLogGradient
public import Mathlib.Basic.Complex.Basic

/-!
# Tests for the logarithmic gradient of a symmetric polynomial on the diagonal

Over the complex numbers: for $z_1 + z_2 - 2$, at its diagonal root $(1, 1)$, the logarithmic
gradient is the all-ones vector. The polynomial $z_1 + 2 z_2 - 3$ also vanishes at $(1, 1)$, but it
is not symmetric and its logarithmic gradient there is $(1, 2)$. For $(z_1 - z_2)^2$ the multiple is
zero at every diagonal point. In three variables the theorem applies to the second elementary
symmetric polynomial minus $3$, which vanishes at $(1, 1, 1)$.
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.MvPolynomial.SymmetricDiagonalLogGradient

open _root_.MvPolynomial MathlibExt.RingTheory.MvPolynomial

-- A polynomial in two variables that is unchanged by swapping them is symmetric.
private theorem isSymmetric_of_swap {Q : _root_.MvPolynomial (Fin 2) ℂ}
    (h : rename (Equiv.swap (0 : Fin 2) 1) Q = Q) : Q.IsSymmetric := by
  intro σ
  by_cases hσ : σ = 1
  · subst hσ
    exact rename_id_apply Q
  · have hs : σ = Equiv.swap 0 1 := by
      ext i
      have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      have hne : ¬ (σ 0 = 0 ∧ σ 1 = 1) := fun ⟨h0, h1⟩ =>
        hσ (Equiv.ext fun k => by fin_cases k <;> simp [h0, h1])
      fin_cases i <;> generalize ha : σ 0 = a at h01 hne <;> generalize hb : σ 1 = b at h01 hne <;>
        fin_cases a <;> fin_cases b <;> simp_all
    rw [hs, h]

-- The symmetric polynomial `z₁ + z₂ - 2` vanishes at `(1, 1)`.
private noncomputable abbrev Q₁ : _root_.MvPolynomial (Fin 2) ℂ := X 0 + X 1 - C 2

private theorem isSymmetric_Q₁ : IsSymmetric Q₁ :=
  isSymmetric_of_swap (by simp [Q₁, add_comm])

example : eval (fun _ => (1 : ℂ)) Q₁ = 0 := by norm_num [Q₁]

-- At that root the logarithmic gradient is the all-ones vector.
example : (fun j => (1 : ℂ) * eval (fun _ => (1 : ℂ)) (pderiv j Q₁)) = fun _ => 1 := by
  rw [diagonal_logGradient_eq_smul_one (by decide) isSymmetric_Q₁ 1]
  funext j
  simp [Q₁, pderiv_X]

-- Without symmetry the conclusion fails: `z₁ + 2 z₂ - 3` vanishes at `(1, 1)`, where its
-- logarithmic gradient is `(1, 2)`.
private noncomputable abbrev Q₂ : _root_.MvPolynomial (Fin 2) ℂ := X 0 + C 2 * X 1 - C 3

example : eval (fun _ => (1 : ℂ)) Q₂ = 0 := by norm_num [Q₂]

example : ¬ ((fun j => (1 : ℂ) * eval (fun _ => (1 : ℂ)) (pderiv j Q₂)) =
    ((1 : ℂ) * eval (fun _ => (1 : ℂ)) (pderiv 0 Q₂)) • fun _ => (1 : ℂ)) := by
  intro h
  have h1 := congrFun h 1
  norm_num [Q₂, pderiv_X, pderiv_C_mul] at h1

-- The multiple may be zero: for `(z₁ - z₂)²` it vanishes at every diagonal point.
private noncomputable abbrev Q₃ : _root_.MvPolynomial (Fin 2) ℂ := (X 0 - X 1) ^ 2

private theorem isSymmetric_Q₃ : IsSymmetric Q₃ :=
  isSymmetric_of_swap (by simp only [Q₃, map_pow, map_sub, rename_X]; simp; ring)

example (w : ℂ) : (fun j => w * eval (fun _ => w) (pderiv j Q₃)) = fun _ => 0 := by
  rw [diagonal_logGradient_eq_smul_one (by decide) isSymmetric_Q₃ w]
  funext j
  simp [Q₃, pderiv_X, Derivation.leibniz_pow]

-- In three variables: the second elementary symmetric polynomial minus `3` vanishes at
-- `(1, 1, 1)`, and the theorem applies to it there.
example : (fun j => (1 : ℂ) * eval (fun _ => (1 : ℂ))
      (pderiv j (esymm (Fin 3) ℂ 2 - C 3))) =
    ((1 : ℂ) * eval (fun _ => (1 : ℂ)) (pderiv 0 (esymm (Fin 3) ℂ 2 - C 3))) •
      fun _ => (1 : ℂ) :=
  diagonal_logGradient_eq_smul_one (by decide)
    ((esymm_isSymmetric (Fin 3) ℂ 2).sub (IsSymmetric.C 3)) 1

end MathlibExtTest.RingTheory.MvPolynomial.SymmetricDiagonalLogGradient
