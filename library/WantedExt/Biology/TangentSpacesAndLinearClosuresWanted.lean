/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

public section

namespace WantedExt.Biology.TangentSpacesAndLinearClosuresWanted

/-- **Tangent spaces and linear closures.** Let $\mathcal A$ be the common zero set of a
family of real polynomials in the entries of an $n\times m$ real matrix. Assume every
term of every constraint has positive total degree, so the zero matrix lies in $\mathcal A$.
For $B\in\mathcal A$, let $T_B(\mathcal A)$ be the real span of the velocities $\gamma'(0)$
of smooth paths $\gamma:\mathbb R\to\mathcal A$ with $\gamma(0)=B$. Then
$T_B(\mathcal A)\subseteq\operatorname{span}_{\mathbb R}(\mathcal A)$ for every
$B\in\mathcal A$. If each constraint is homogeneous of some positive degree, which may
depend on the constraint, then $T_0(\mathcal A)=\operatorname{span}_{\mathbb R}(\mathcal A)$.

Source: Julia A. Shore, Jeremy G. Sumner and Barbara R. Holland, “The impracticalities
of multiplicatively-closed codon models: a retreat to linear alternatives,”
Journal of Mathematical Biology 81 (2020), 549–573, doi:10.1007/s00285-020-01519-5;
locations in arXiv:1804.11249v3, §3, Definition 2 and Lemma 1. -/
theorem_wanted tangentSpace_le_linearClosure_and_eq_at_zero_of_homogeneous
    (n m : ℕ) (P : Set (MvPolynomial (Fin n × Fin m) ℝ))
    (_hpos : ∀ p ∈ P, 0 ∉ p.support) :
    let A : Set (Matrix (Fin n) (Fin m) ℝ) :=
      {B | ∀ p ∈ P, MvPolynomial.eval (fun ij : Fin n × Fin m => B ij.1 ij.2) p = 0}
    let T (B : Matrix (Fin n) (Fin m) ℝ) : Submodule ℝ (Matrix (Fin n) (Fin m) ℝ) :=
      Submodule.span ℝ {v : Matrix (Fin n) (Fin m) ℝ |
        ∃ γ : ℝ → Matrix (Fin n) (Fin m) ℝ,
          γ 0 = B ∧ (∀ t : ℝ, γ t ∈ A) ∧
            ∀ (i : Fin n) (j : Fin m),
              (∀ k : ℕ, ContDiff ℝ k (fun t : ℝ => γ t i j)) ∧
                HasDerivAt (fun t : ℝ => γ t i j) (v i j) 0}
    (∀ B ∈ A, T B ≤ Submodule.span ℝ A) ∧
      ((∀ p ∈ P, ∃ d : ℕ, 0 < d ∧ p.IsHomogeneous d) → T 0 = Submodule.span ℝ A)

end WantedExt.Biology.TangentSpacesAndLinearClosuresWanted
