/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Span.Defs
public import MathlibExt.AlgebraicGeometry.TangentSpace

namespace MvPolynomial

/-- **Real direction of the logarithmic gradient.** Let $H$ have real coefficients in
$n \ge 1$ variables. At a zero $w \in \mathbb C^n$ with all coordinates nonzero, suppose
$\nabla H(w) \ne 0$. Let $K$ be the complex tangent space to $H = 0$ at $w$ and let $L$
consist of the vectors $(i t_j w_j)_j$ for $t \in \mathbb R^n$. If the real span of
$K \cup L$ is a proper subspace of $\mathbb C^n$, there are a nonzero complex number
$\gamma$ and a real vector $v \in \mathbb R^n$ with $w_j \partial_j H(w) = \gamma v_j$
for every $j$.

Source: The linear algebra step in [R. Pemantle, M. C. Wilson and S. Melczer,
*Analytic Combinatorics in Several Variables* (expanded second edition, §6.4, p. 175 and
proof of Theorem 6.44(b), pp. 176–177)][pemantle2024acsv]. The authors use minimality to
obtain the failure of the two tangent spaces to span; here it is a hypothesis. -/
public theorem_wanted exists_real_direction_of_log_gradient :
    ∀ n : ℕ, 1 ≤ n → ∀ (H : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ),
      let F := H.map (algebraMap ℝ ℂ)
      let g := fun j => eval w (pderiv j F)
      let K : Set (Fin n → ℂ) := tangentSpacePoly F w
      let L := Set.range fun (t : Fin n → ℝ) (j : Fin n) => Complex.I * (t j : ℂ) * w j
      (∀ j, w j ≠ 0) → eval w F = 0 → g ≠ 0 → Submodule.span ℝ (K ∪ L) ≠ ⊤ →
        ∃ γ : ℂ, γ ≠ 0 ∧ ∃ v : Fin n → ℝ, ∀ j, w j * g j = γ * (v j : ℂ)

end MvPolynomial
