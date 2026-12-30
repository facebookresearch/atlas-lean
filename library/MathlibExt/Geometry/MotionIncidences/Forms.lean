/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Forms in projective coordinates

Compute the dimension of the homogeneous piece by counting multisets. Real
linear substitutions preserve homogeneity of the specified degree,
including when the substitution gives the zero polynomial.
-/

namespace MathlibExt.Geometry.MotionIncidences

/-- The real vector space of forms of degree `d` in `n` variables. -/
public abbrev Forms (n d : ℕ) := ↥(MvPolynomial.homogeneousSubmodule (Fin n) ℝ d)

/-- The degree-`d` piece in `n` variables is finite dimensional over the reals. -/
public theorem finite_forms (n d : ℕ) : Module.Finite ℝ (Forms n d) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n) ℝ d)

/-- By `Sym.card_sym_eq_choose`, the dimension of real forms of degree `d` in
`n + 1` variables is the binomial coefficient choosing `n` from `d + n`. -/
public theorem finrank_forms (n d : ℕ) :
    Module.finrank ℝ (Forms (n + 1) d) = (d + n).choose n := by
  classical
  unfold Forms
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  refine (Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℝ
    {x : Fin (n + 1) →₀ ℕ | x.degree = d})).trans ?_
  refine (Nat.card_congr (Sym.equivNatSum (Fin (n + 1)) d).symm).trans ?_
  rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin,
    show n + 1 + d - 1 = d + n by omega, ← Nat.choose_symm (Nat.le_add_right d n),
    Nat.add_sub_cancel_left]

/-- Six times the dimension of real quaternary forms of degree `d`. -/
public theorem six_finrank_forms (d : ℕ) :
    6 * Module.finrank ℝ (Forms 4 d) = (d + 1) * (d + 2) * (d + 3) := by
  rw [finrank_forms 3 d, show 6 = Nat.factorial 3 by decide,
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

variable {m n d : ℕ}

/-- The linear homogeneous polynomial representing a real linear functional. -/
@[expose] public noncomputable def linearForm (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.C (f (Pi.basisFun ℝ (Fin n) i)) * MvPolynomial.X i

/-- A real linear functional gives a homogeneous polynomial of degree one. -/
public theorem homogeneous_linearForm (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    (linearForm f).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ => MvPolynomial.isHomogeneous_C_mul_X _ _

/-- Evaluation of the polynomial of a real linear functional gives its value. -/
public theorem eval_linearForm (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (linearForm f) = f x := by
  have h := congrArg f ((Pi.basisFun ℝ (Fin n)).sum_repr x)
  simpa only [linearForm, map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm] using h

/-- Substitute the coordinate functions of a real linear map in a polynomial. -/
@[expose] public noncomputable def pull (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ :=
  MvPolynomial.bind₁ fun i => linearForm ((LinearMap.proj i).comp f)

/-- Evaluating a polynomial pulled back by a real linear map amounts to
applying the map before evaluation. -/
public theorem eval_pull (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (P : MvPolynomial (Fin n) ℝ)
    (x : Fin m → ℝ) : MvPolynomial.eval x (pull f P) = MvPolynomial.eval (f x) P := by
  unfold pull
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁]
  simp only [MvPolynomial.aeval_eq_eval, eval_linearForm, LinearMap.comp_apply,
    LinearMap.proj_apply]

/-- Linear substitution preserves homogeneity of degree `d`, by
`MvPolynomial.IsHomogeneous.aeval`. -/
public theorem homogeneous_pull (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {P : MvPolynomial (Fin n) ℝ} (hP : P.IsHomogeneous d) :
    (pull f P).IsHomogeneous d := by
  simpa only [one_mul] using! hP.aeval
    (fun i => linearForm ((LinearMap.proj i).comp f)) (fun _ => homogeneous_linearForm _)

end MathlibExt.Geometry.MotionIncidences
