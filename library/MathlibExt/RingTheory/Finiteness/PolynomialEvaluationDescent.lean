/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Polynomial.Module.AEval

/-!
# Polynomial evaluation along a finite free cover

Let the indeterminate act on the two modules by their given endomorphisms.
Then `LinearMap.ofAEval` makes the cover linear over the polynomial ring.
-/

public section

open Polynomial

namespace Module

/-- Let $M$ be a module over a commutative ring $R$ with identity. For $n \ge 0$ and a family
$m_1,\ldots,m_n$ in $M$, suppose the linear map $\alpha : R^n \to M$ sending the standard basis
vectors to the corresponding $m_i$ is surjective. If $R$-linear endomorphisms $\varphi$ of $M$
and $\Phi$ of $R^n$ satisfy $\varphi\alpha = \alpha\Phi$, then $p(\varphi)\alpha = \alpha p(\Phi)$
for every $p \in R[X]$. Surjectivity specifies the cover; the identity itself follows from
intertwining.

Source: [A. Altman and S. Kleiman, *A Term of Commutative Algebra*
(1 September 2013 edition, §10.1, (10.1), p. 60)][altman2013term]. -/
theorem aeval_comp_piEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (m : Fin n → M) (_hsurj : Function.Surjective (piEquiv (Fin n) R M m))
    {φ : End R M} {Φ : End R (Fin n → R)}
    (h : φ ∘ₗ piEquiv (Fin n) R M m = piEquiv (Fin n) R M m ∘ₗ Φ) (p : R[X]) :
    aeval φ p ∘ₗ piEquiv (Fin n) R M m = piEquiv (Fin n) R M m ∘ₗ aeval Φ p := by
  let α := piEquiv (Fin n) R M m
  let f := LinearMap.ofAEval Φ ((AEval'.of φ).toLinearMap ∘ₗ α) (by
    intro x
    change AEval'.of φ (α (Φ x)) = (X : R[X]) • AEval'.of φ (α x)
    rw [AEval'.X_smul_of]
    exact congrArg (AEval'.of φ) (LinearMap.congr_fun h x).symm)
  exact LinearMap.ext fun x ↦ (map_smul f p (AEval'.of Φ x)).symm

end Module
