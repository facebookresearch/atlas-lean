/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Basic definitions for Bézout's theorem

Shared notions for the proof of Bézout's theorem in projective space: the Hilbert function of an
ideal of a polynomial ring, the maximal ideal and local ring of affine space at a point, and
linear forms.
-/

@[expose] public section

open MvPolynomial

namespace MathlibExt.AlgebraicGeometry.Bezout

/-- **Hilbert function of an ideal.** For a field $K$, a set $\sigma$ of variables, an ideal $I$ of
$K[X_\sigma]$ and $t \in \mathbb{N}$, the value $H_I(t)$ is the rank over $K$ of the space of
homogeneous polynomials of degree $t$ modulo those lying in $I$, taken to be $0$ when that space is
infinite-dimensional. When $\sigma$ is finite, $H_I(t)$ is the dimension over $K$ of that space. -/
noncomputable def hilbertFn {K σ : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) (t : ℕ) : ℕ :=
  Module.finrank K ((homogeneousSubmodule σ K t) ⧸
    (Submodule.comap (homogeneousSubmodule σ K t).subtype (I.restrictScalars K)))

/-- **Maximal ideal of a point.** For a field $K$ and $v \in K^m$, the ideal of
$K[X_0, \dots, X_{m-1}]$ of the polynomials vanishing at $v$. -/
noncomputable abbrev pointIdeal {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) :
    Ideal (MvPolynomial (Fin m) K) :=
  RingHom.ker (eval v)

instance pointIdeal_isMaximal {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) :
    (pointIdeal v).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun k => ⟨C k, by simp⟩

instance pointIdeal_isPrime {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) :
    (pointIdeal v).IsPrime :=
  (pointIdeal_isMaximal v).isPrime

/-- **Local ring of affine space at a point.** For a field $K$ and $v \in K^m$, the localization
of $K[X_0, \dots, X_{m-1}]$ at the maximal ideal of the polynomials vanishing at $v$. -/
noncomputable abbrev localRingAt {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) :=
  Localization.AtPrime (pointIdeal v)

/-- **Linear form.** For a field $K$ and $a \in K^m$, the linear form
$a_0 X_0 + \dots + a_{m-1} X_{m-1}$ in $K[X_0, \dots, X_{m-1}]$. -/
noncomputable def linearForm {K : Type*} [Field K] {m : ℕ} (a : Fin m → K) :
    MvPolynomial (Fin m) K :=
  ∑ j, C (a j) * X j

/-- **Homogeneity of a linear form.** For a field $K$ and $a \in K^m$, the linear form
$\sum_j a_j X_j$ is homogeneous of degree $1$. -/
theorem linearForm_isHomogeneous {K : Type*} [Field K] {m : ℕ} (a : Fin m → K) :
    (linearForm a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

end MathlibExt.AlgebraicGeometry.Bezout
