/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Holomorphic Morse normal form

A statement-only request. Let $\varphi$ be an analytic function of $m \ge 1$ complex variables
near the origin, with $\varphi(0) = 0$, zero derivative at the origin, and invertible Hessian
matrix $H$ of second partial derivatives at the origin. After an analytic change of coordinates
with analytic inverse that fixes the origin, $\varphi$ becomes the sum of squares
$y_1^2 + \dots + y_m^2$ near the origin, and the square of the Jacobian determinant of that
change of coordinates at the origin is $2^m / \det H$.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (§5.3, Lemma 5.9 and its proof, pp. 137–139)][pemantle2024acsv]
-/

@[expose] public section

namespace MathlibExt.SeveralComplexVariables

/-- **Holomorphic Morse lemma with the Jacobian determinant normalization.** Let $m \ge 1$ be an
integer, write points of $\mathbb{C}^m$ as $x = (x_1, \dots, x_m)$, and let
$\varphi : \mathbb{C}^m \to \mathbb{C}$ be analytic at $0$, that is, given by a convergent power
series on a neighbourhood of $0$. Suppose that $\varphi(0) = 0$, that the complex derivative
$D\varphi(0)$ is zero, and that the Hessian matrix
$H = \bigl(\partial_j \partial_k \varphi(0)\bigr)_{j,k=1}^{m}$, where $\partial_j$ is the complex
partial derivative with respect to $x_j$, is invertible: $\det H \ne 0$. Then there are open sets
$U, V \subseteq \mathbb{C}^m$ with $0 \in U$ and a homeomorphism $\psi : U \to V$ such that
$\psi$ is analytic at every point of $U$, its inverse $\psi^{-1} : V \to U$ is analytic at every
point of $V$ (so $\psi$ is a biholomorphism of $U$ onto $V$), $\psi(0) = 0$,
$\varphi(\psi(y)) = y_1^2 + \dots + y_m^2$ for every $y = (y_1, \dots, y_m) \in U$, and the
derivative $D\psi(0)$, a complex linear map of $\mathbb{C}^m$ to itself, satisfies
$(\det D\psi(0))^2 = 2^m / \det H$.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§5.3, Lemma 5.9, p. 137, and its proof, pp. 138–139)][pemantle2024acsv], stated there for the
function $\varphi$ of §5.3: the complex-analytic extension, to a neighbourhood of the origin in
$\mathbb{C}^m$, of a function analytic on a neighbourhood of the origin in $\mathbb{R}^m$, with
$\varphi(0) = 0$ and with nonnegative real part on that real neighbourhood, a sign condition
that the proof does not use. -/
theorem_wanted holomorphic_morse_normal_form (m : ℕ) (hm : 1 ≤ m)
    (φ : (Fin m → ℂ) → ℂ) (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0)
    (hcrit : fderiv ℂ φ 0 = 0) (H : Matrix (Fin m) (Fin m) ℂ)
    (hH : ∀ j k, H j k = fderiv ℂ (fderiv ℂ φ) 0 (Pi.single j 1) (Pi.single k 1))
    (hdet : H.det ≠ 0) :
    ∃ ψ : OpenPartialHomeomorph (Fin m → ℂ) (Fin m → ℂ),
      0 ∈ ψ.source ∧ ψ 0 = 0 ∧
        AnalyticOnNhd ℂ ψ ψ.source ∧ AnalyticOnNhd ℂ ψ.symm ψ.target ∧
        (∀ y ∈ ψ.source, φ (ψ y) = ∑ j, y j ^ 2) ∧
        (fderiv ℂ ψ 0).det ^ 2 = 2 ^ m / H.det

end MathlibExt.SeveralComplexVariables
