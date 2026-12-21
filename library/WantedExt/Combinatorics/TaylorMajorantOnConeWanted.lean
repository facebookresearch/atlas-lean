/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Basic

/-!
# A Taylor majorant on a cone
-/

namespace MathlibExt.SeveralComplexVariables

open scoped Topology

/-- **Taylor majorant relative to a homogeneous polynomial.** Let $d \ge 1$ and $\alpha \ge 0$
be integers. Suppose $A$ is a nonzero homogeneous polynomial of degree $\alpha$ on $\mathbb C^d$.
Let $K$ be closed and stable under scaling by nonnegative real numbers, with $A(x) \ne 0$ at
all nonzero points of $K$. Let $R$ be holomorphic near zero and write $b_m$ for its Taylor
coefficients there. Assume $b_m = 0$ for $|m| \le \alpha$, where $|m|$ is the total degree.

There is an $\varepsilon > 0$ such that for $\|x\|_\infty < \varepsilon$ the series
$\sum_{|m| \ge \alpha+1} b_m x^m$ sums absolutely to $R(x)$. If also $x \in K$ and
$\|x\|_\infty > 0$, then
$$\sum_{|m| \ge \alpha+1} \frac{|b_m x^m|}{|A(x)|} \le \tfrac12, \qquad
  |R(x)/A(x)| \le \tfrac12, \qquad A(x)+R(x) \ne 0.$$

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(expanded second edition, proof of Lemma 11.36, authors' PDF p. 380)][pemantle2024acsv].
The proof uses local absolute convergence and gives the majorant estimate; it does not prove
local absolute convergence or state the separate triangle inequality bound on $|R(x)/A(x)|$. -/
public theorem_wanted exists_taylor_majorant_le_half_on_cone
    {d α : ℕ} (hd : 1 ≤ d) (A : MvPolynomial (Fin d) ℂ) (hA : A ≠ 0)
    (hhom : A.IsHomogeneous α) (K : Set (Fin d → ℂ)) (hclosed : IsClosed K)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K)
    (hne : ∀ x ∈ K, x ≠ 0 → MvPolynomial.eval x A ≠ 0)
    (R : (Fin d → ℂ) → ℂ) (hR : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ R x)
    (horder : ∀ m : Fin d →₀ ℕ, m.degree ≤ α → taylorCoeff R m = 0) :
    let term (x : Fin d → ℂ) (m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree}) :=
      taylorCoeff R m.val * m.val.prod fun i k => x i ^ k
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin d → ℂ, ‖x‖ < ε →
      HasSum (term x) (R x) ∧ Summable (fun m => ‖term x m‖) ∧
      (x ∈ K → 0 < ‖x‖ →
        (∑' m, ‖term x m‖ / ‖MvPolynomial.eval x A‖) ≤ 1 / 2 ∧
        ‖R x / MvPolynomial.eval x A‖ ≤ 1 / 2 ∧ MvPolynomial.eval x A + R x ≠ 0)

end MathlibExt.SeveralComplexVariables
