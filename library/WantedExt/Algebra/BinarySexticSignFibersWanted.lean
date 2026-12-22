/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Sign choices for solutions of a binary sextic equation

The target describes the fiber of coordinatewise squaring on ordered solutions.
-/

namespace MvPolynomial

/-- Let $f_2,f_3,f_4$ be real binary forms of degrees $2,3,4$ respectively, with
$f_2z^2+f_3z+f_4$ nonnegative on $\mathbb R^3$. Suppose $f_2$ is not the square of a real
linear form, $f_2$ does not divide $f_3$, and $D=4f_2f_4-f_3^2$ has no nonconstant square
divisor in $\mathbb R[x,y]$. Forms are homogeneous polynomials, including zero.

Pfister and Scheiderer state that for each solution $(\xi,\eta)$ of $\eta^2+f_2\xi^2=D$
in real binary forms of degrees $2,3$ respectively, the ordered solutions with squares
$(\xi^2,\eta^2)$ are exactly the four distinct pairs obtained by choosing the two signs
independently.

Source: [Albrecht Pfister and Claus Scheiderer, *An elementary proof of Hilbert's theorem on
ternary quartics*, Journal of Algebra 371 (2012), 1–25, doi:10.1016/j.jalgebra.2012.07.042
(arXiv:1009.3144v1, §2.7, p. 8)][pfister2012ternary] (not read; unverified). -/
theorem_wanted binarySexticSignFibers (f₂ f₃ f₄ : MvPolynomial (Fin 2) ℝ)
    (_hf₂ : f₂.IsHomogeneous 2) (_hf₃ : f₃.IsHomogeneous 3) (_hf₄ : f₄.IsHomogeneous 4)
    (_hnonneg : ∀ (p : Fin 2 → ℝ) (z : ℝ), 0 ≤ f₂.eval p * z ^ 2 + f₃.eval p * z + f₄.eval p)
    (_hnonsq : ¬ ∃ l : MvPolynomial (Fin 2) ℝ, l.IsHomogeneous 1 ∧ f₂ = l ^ 2)
    (_hndvd : ¬ f₂ ∣ f₃) (_hsqfree : Squarefree (4 * f₂ * f₄ - f₃ ^ 2))
    (ξ η : MvPolynomial (Fin 2) ℝ) (_hξ : ξ.IsHomogeneous 2) (_hη : η.IsHomogeneous 3)
    (_hsol : η ^ 2 + f₂ * ξ ^ 2 = 4 * f₂ * f₄ - f₃ ^ 2) :
    let fiber := {q : MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ |
      q.1.IsHomogeneous 2 ∧ q.2.IsHomogeneous 3 ∧
      q.2 ^ 2 + f₂ * q.1 ^ 2 = 4 * f₂ * f₄ - f₃ ^ 2 ∧
      q.1 ^ 2 = ξ ^ 2 ∧ q.2 ^ 2 = η ^ 2}
    fiber = {(ξ, η), (ξ, -η), (-ξ, η), (-ξ, -η)} ∧ fiber.ncard = 4

end MvPolynomial
