/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Squared invariants of three-square representations of ternary quartics

`MvPolynomial.finSuccEquiv ℝ 2` singles out the first variable $z$ and leaves the two
variables $x,y$ in the coefficient ring. The entries of a column are indexed from zero.
-/

open Polynomial

namespace TernaryQuartic

/-- **Squared invariants under orthogonal changes of the three squares.** Let $f_j$ be real
binary forms of degrees $j = 2,3,4$, with $f_2$ positive away from the origin. Suppose
$f = f_2 z^2 + f_3 z + f_4$ is nonnegative on $\mathbb R^3$ and $p$ is a column of real
ternary quadratic forms with $\sum_{i=0}^2 p_i^2 = f$. Forms are homogeneous polynomials,
including zero.

For every constant real orthogonal $3 \times 3$ matrix $T$, including the identity, one can
normalize $Tp$: there is another such matrix $S$ for which $(STp)_i = v_i z + w_i$, with
$v_i,w_i$ real binary forms of degrees one and two respectively and $v_0 = 0$. Orthogonality
means $T^{\mathsf T}T = I_3$ and likewise for $S$.

Writing $\xi = 2 w_0$ and $\eta = 2(v_1 w_2 - v_2 w_1)$, every such normalization gives the
same pair $(\xi^2,\eta^2)$, independent also of $T$. It satisfies
$\eta^2 + f_2 \xi^2 = 4 f_2 f_4 - f_3^2$.

Source: [A. Pfister and C. Scheiderer, *An elementary proof of Hilbert's theorem on ternary
quartics*, Journal of Algebra 371 (2012) (arXiv:1009.3144v1, §2.6, p. 8, and
Proposition 2.9(a), p. 9) (not read; unverified)][pfister2012ternary]. -/
public theorem_wanted exists_squared_invariants
    (f₂ f₃ f₄ : MvPolynomial (Fin 2) ℝ) (p : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (h₂ : f₂.IsHomogeneous 2) (h₃ : f₃.IsHomogeneous 3) (h₄ : f₄.IsHomogeneous 4)
    (hpos : ∀ u : Fin 2 → ℝ, u ≠ 0 → 0 < f₂.eval u)
    (hp : ∀ i, (p i).IsHomogeneous 2) :
    let asPoly := MvPolynomial.finSuccEquiv ℝ 2
    let f := asPoly.symm (C f₂ * X ^ 2 + C f₃ * X + C f₄)
    (∀ u : Fin 3 → ℝ, 0 ≤ f.eval u) → (∑ i, p i ^ 2) = f →
    let act (T : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :=
      (T.map MvPolynomial.C).mulVec q
    let normalized (q : Fin 3 → MvPolynomial (Fin 3) ℝ) (v w : Fin 3 → MvPolynomial (Fin 2) ℝ) :=
      v 0 = 0 ∧ (∀ i, (v i).IsHomogeneous 1) ∧ (∀ i, (w i).IsHomogeneous 2) ∧
        ∃ S ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ i, asPoly (act S q i) = C (v i) * X + C (w i)
    ∃ a b : MvPolynomial (Fin 2) ℝ, b + f₂ * a = 4 * f₂ * f₄ - f₃ ^ 2 ∧
      ∀ T ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
        (∃ v w, normalized (act T p) v w) ∧
        ∀ v w, normalized (act T p) v w →
          ((2 * w 0) ^ 2, (2 * (v 1 * w 2 - v 2 * w 1)) ^ 2) = (a, b)

end TernaryQuartic
