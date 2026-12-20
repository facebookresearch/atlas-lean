/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.FrickeEigenformFunctionalEquation

/-! Tests for `MathlibExt.NumberTheory.ModularForms.FrickeEigenformFunctionalEquation`. -/

open Complex CongruenceSubgroup UpperHalfPlane
open scoped Real

namespace MathlibExtTest.FrickeEigenformFunctionalEquation

variable {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) (ε : ℂ)

-- The Mellin integral of `t ↦ f(it)` converges at every `s`.
example (hf : CuspForm.fricke N 2 f = ε • f) (s : ℂ) :
    MellinConvergent (fun t : ℝ ↦ f (ofComplex (Complex.I * t))) s :=
  (CuspForm.mellin_functional_equation_of_fricke_eq_smul f ε hf).1 s

-- `Λ(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt` is entire.
example (hf : CuspForm.fricke N 2 f = ε • f) :
    Differentiable ℂ (fun s : ℂ ↦
      (N : ℂ) ^ (s / 2) * mellin (fun t : ℝ ↦ f (ofComplex (Complex.I * t))) s) :=
  (CuspForm.mellin_functional_equation_of_fricke_eq_smul f ε hf).2.1

-- Agreement with the completed Dirichlet series where it converges absolutely.
example (hf : CuspForm.fricke N 2 f = ε • f) (s : ℂ)
    (hs : LSeriesSummable (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s) :
    (N : ℂ) ^ (s / 2) * mellin (fun t : ℝ ↦ f (ofComplex (Complex.I * t))) s =
      (2 * π) ^ (-s) * Gamma s * (N : ℂ) ^ (s / 2) *
        LSeries (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s :=
  (CuspForm.mellin_functional_equation_of_fricke_eq_smul f ε hf).2.2.1 s hs

-- The functional equation with the root number `w = -ε`: `Λ(f, 2 - s) = w Λ(f, s)`.
example (hf : CuspForm.fricke N 2 f = ε • f) (s : ℂ) :
    (N : ℂ) ^ ((2 - s) / 2) * mellin (fun t : ℝ ↦ f (ofComplex (Complex.I * t))) (2 - s) =
      -ε * ((N : ℂ) ^ (s / 2) * mellin (fun t : ℝ ↦ f (ofComplex (Complex.I * t))) s) := by
  have h := (CuspForm.mellin_functional_equation_of_fricke_eq_smul f ε hf).2.2.2 (2 - s)
  rwa [sub_sub_cancel] at h

-- For `ε = 1` the completed `L`-function is odd about `s = 1`: `Λ(f, 1) = 0`.
example (hf : CuspForm.fricke N 2 f = f) :
    (N : ℂ) ^ ((1 : ℂ) / 2) * mellin (fun t : ℝ ↦ f (ofComplex (Complex.I * t))) 1 = 0 := by
  have h := (CuspForm.mellin_functional_equation_of_fricke_eq_smul f 1
    (by rw [one_smul]; exact hf)).2.2.2 1
  rw [show (2 : ℂ) - 1 = 1 by norm_num] at h
  linear_combination h / 2

end MathlibExtTest.FrickeEigenformFunctionalEquation
