/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.AlgebraicGeometry.AffineTangent

import MathlibExt.Analysis.Calculus.MvPolynomial

/-!
# Linearizing polynomial equations at the all-ones matrix

Matrices are functions on pairs of indices. Thus `1` is the constant array, even when the
matrix is square. `AtOnes.result` concerns the span of velocities of smooth paths, not the
possibly larger space cut out by the differentials.
-/

@[expose] public section

noncomputable section

namespace AtOnes

open MvPolynomial MathlibExt.AlgebraicGeometry.AffineTangent
open scoped ContDiff

/-- Row and column indices of a real rectangular array. -/
abbrev Entries (n m : ℕ) := Fin n × Fin m

variable {ι : Type*}

/-- The common zero set of a family of real polynomials. -/
def locus (P : Set (MvPolynomial ι ℝ)) : Set (ι → ℝ) :=
  {x | ∀ p ∈ P, eval x p = 0}

variable [Fintype ι]

/-- The real span of the velocities at zero of smooth paths in `locus P` through the
constant-one array. -/
def tangent (P : Set (MvPolynomial ι ℝ)) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {v | ∃ f : ℝ → ι → ℝ,
    ContDiff ℝ ∞ f ∧ (∀ t, f t ∈ locus P) ∧ f 0 = 1 ∧ HasDerivAt f v 0}

/-- `MathlibExt.AlgebraicGeometry.AffineTangent.differential` at the constant-one array. -/
abbrev lin (p : MvPolynomial ι ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ := differential p 1

private theorem monomialSum (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    lin p x = ∑ k ∈ p.support, p.coeff k * ∑ i, (k i : ℝ) * x i := by
  rw [lin, differential_apply]
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, pderiv_monomial, eval_monomial, Finsupp.prod, Pi.one_apply, one_pow,
    Finset.prod_const_one, mul_one, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

private theorem differentiate (f : ℝ → ι → ℝ) (v : ι → ℝ) (h : HasDerivAt f v 0)
    (base : f 0 = 1) (p : MvPolynomial ι ℝ) :
    HasDerivAt (fun t ↦ eval (f t) p) (lin p v) 0 := by
  simpa only [lin, differential_apply, base] using
    hasDerivWithinAt_univ.mp (p.hasDerivWithinAt_eval h.hasDerivWithinAt)

private theorem tangent_le (P : Set (MvPolynomial ι ℝ)) :
    tangent P ≤ ⨅ p ∈ P, LinearMap.ker (lin p) := by
  refine le_iInf fun p ↦ le_iInf fun hp ↦ Submodule.span_le.mpr ?_
  rintro v ⟨f, _, path, base, d⟩
  have h := differentiate f v d base p
  have he : (fun t ↦ eval (f t) p) = fun _ ↦ 0 := funext fun t ↦ path t p hp
  rw [he] at h
  exact LinearMap.mem_ker.mpr (h.unique (hasDerivAt_const _ _))

/-- Let `P` be a family of positive-degree real polynomial constraints on `n × m` arrays,
all satisfied at the constant-one array. The span of velocities of smooth paths in the common
zero set through this array lies in every linearized kernel. In the linear equation each
monomial contributes its coefficient times the sum of the entries counted with their exponents.
Constants contribute zero. In particular, `X a * X b - X c` gives `x a + x b - x c`.

The degree and base-point assumptions specify the setting: the differential also kills
constants, and each generating path already witnesses membership of the base point.
The differential is `MathlibExt.AlgebraicGeometry.AffineTangent.differential` at one, with
its action on path velocities given by `MvPolynomial.hasDerivWithinAt_eval`.

Source: Julia A. Shore, Jeremy G. Sumner and Barbara R. Holland, *The impracticalities of
multiplicatively-closed codon models: a retreat to linear alternatives*, Journal of Mathematical
Biology 81 (2020), pp. 549–573, https://doi.org/10.1007/s00285-020-01519-5 (not read; unverified).

Source: Julia A. Shore, Jeremy G. Sumner and Barbara R. Holland, *The impracticalities of
multiplicatively-closed codon models: a retreat to linear alternatives*, arXiv:1804.11249 (2018),
§3, definitions of the tangent space and linear version and lemma at the all-ones matrix,
https://doi.org/10.48550/arXiv.1804.11249 (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (MvPolynomial.as_sum, MvPolynomial.pderiv_monomial
and MvPolynomial.eval_monomial)][mathlib-v4-36-0]. -/
theorem result {n m : ℕ} (P : Set (MvPolynomial (Entries n m) ℝ))
    (_hp : ∀ p ∈ P, 1 ≤ p.totalDegree) (_hj : (1 : Entries n m → ℝ) ∈ locus P) :
    (tangent P ≤ ⨅ p ∈ P, LinearMap.ker (lin p)) ∧
    (∀ x ∈ tangent P, ∀ p ∈ P, (∑ k ∈ p.support, p.coeff k * ∑ i, (k i : ℝ) * x i) = 0) ∧
    ∀ (a b c : Entries n m) (x : Entries n m → ℝ), lin (X a * X b - X c) x = x a + x b - x c := by
  refine ⟨tangent_le P, ?_, ?_⟩
  · intro x hx p hp
    rw [← monomialSum]
    exact LinearMap.mem_ker.mp ((tangent_le P).trans (iInf_le_of_le p (iInf_le _ hp)) hx)
  · intro a b c x
    simp [lin, differential_sub, differential_mul, add_comm]

end AtOnes
