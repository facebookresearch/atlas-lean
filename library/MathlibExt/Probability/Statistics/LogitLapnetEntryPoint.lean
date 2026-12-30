/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LogitLapnetEntry
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Entry point of the Laplacian-net logistic regularization path
-/

public section

namespace MathlibExt.Probability.Statistics.LogitLapnet

open Matrix

open Classical in
/-- Let $X$ be the real $n$ by $p$ expression matrix after standardization, $y$ a binary response
and $G$ a simple graph on the $p$ genes with every degree at least one. No particular centering
or scaling convention is needed for $X$. Count each edge once with unit weight, dividing each
endpoint coefficient by the square root of its own degree before squaring the difference.

For $\lambda \ge 0$ and $0 < \alpha \le 1$, add $\lambda\alpha$ times the $\ell_1$ norm and
$\lambda(1-\alpha)$ times this normalized Laplacian energy to the summed logistic loss without
an intercept. The zero vector minimizes this criterion if and only if $\lambda \ge \lambda_0$,
where $\lambda_0 = \|X^\top(y-\tfrac12\mathbf{1})\|_\infty/\alpha$. Moreover,
$\lambda_0 \le (2\|X^\top y\|_\infty + \|X^\top\mathbf{1}\|_\infty)/(2\alpha)$.
The equivalence is derived here; the citation concerns the criterion and upper bound.

Source: [W. Zhang, Y.-W. Wan, G. I. Allen, K. Pang, M. L. Anderson and Z. Liu,
*Molecular pathway identification using biological network-regularized logistic models*
(Materials and methods, Eqs. (1)–(4), Lemma 2 and Additional file 1,
Eqs. (15)–(18)) (not read; unverified)][zhang2013lapnet]. -/
theorem entryPoint {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : {y : Fin n → ℝ // ∀ i, y i = 0 ∨ y i = 1})
    (G : {G : SimpleGraph (Fin p) // ∀ v, 1 ≤ G.degree v})
    {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) (hα' : α ≤ 1) :
    let edge := (Fintype.equivFin G.val.edgeSet).symm
    let net : Network p (Fintype.card G.val.edgeSet) :=
      ⟨fun i => (edge i).val.out.1, fun i => (edge i).val.out.2, fun _ => 1⟩
    let lam₀ := ‖nullScore X y.val‖ / α
    (IsMinOn (objective net X y.val (lam * α) (lam * (1 - α))) Set.univ 0 ↔ lam₀ ≤ lam) ∧
      lam₀ ≤ (2 * ‖Xᵀ *ᵥ y.val‖ + ‖Xᵀ *ᵥ (1 : Fin n → ℝ)‖) / (2 * α) :=
  ⟨isMinOn_zero_iff_threshold _ X y.val hlam hα hα', threshold_le_triangle X y.val hα⟩

end MathlibExt.Probability.Statistics.LogitLapnet
