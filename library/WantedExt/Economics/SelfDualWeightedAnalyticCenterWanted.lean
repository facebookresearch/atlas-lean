/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.WeightedAnalyticCenter

/-!
# Existence of a self-dual weighted analytic center

When the feasible set is bounded and contains a strictly positive point, and the dual satisfies
a sign condition, some weights in the simplex admit a self-dual weighted analytic center whose
first $l$ dual coordinates are those weights (`exists_selfDual_weightedAnalyticCenter`).

## References

* [Y. Ye, *A path to the Arrow–Debreu competitive market equilibrium*][yeArrowDebreuPath]
  (not read; unverified)
-/

public section

namespace WantedExt.Economics

open Domains.Economics Matrix

/-- **Existence of a self-dual weighted analytic center.** Let $A$ be an $m \times n$ real matrix
of full row rank, let $1 \le l \le m$, and let $b = (e, 0)$, with $e \in \mathbb{R}^l$ the vector
of ones. Assume:

* the feasible set $\{x \ge 0 : Ax = b\}$ is bounded and contains a point $x^0$ with every
  coordinate positive;
* every $y$ with $A^{\top} y \ge 0$ has $y_1, \dots, y_l \ge 0$.

Then there are weights $w_1, \dots, w_l \ge 0$ with $\sum_{j \le l} w_j = 1$ and a self-dual
weighted analytic center $(x, y, s)$ with $y_j = w_j$ for $j \le l$, that is,

$$s_j x_j = y_j \ (j \le l), \qquad s_j x_j = 0 \ (j > l), \qquad s = A^{\top} y, \qquad Ax = b,
\qquad x, s \ge 0.$$

Here the self-dual weighted analytic centers are the second component of the value of
`weightedAnalyticCenter A hA l hl hlm` (`.1.2`), and the weights are indexed by `Fin l`.

Source: as stated on the repository page `existence-of-a-self-dual-weighted-analytic-center.md`
in the folder `self-dual-weighted-analytic-centers/` of
`graph/roadmap/Economics/general-equilibrium/computational-market-equilibrium/`, which credits
[Y. Ye, *A path to the Arrow–Debreu competitive market equilibrium* (Section 3.1, Theorem 4 and
its proof, pages 15–16)][yeArrowDebreuPath] (not read; unverified). -/
theorem_wanted exists_selfDual_weightedAnalyticCenter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) (l : ℕ) (hl : 1 ≤ l) (hlm : l ≤ m)
    (hbdd : Bornology.IsBounded {x : Fin n → ℝ |
      0 ≤ x ∧ A *ᵥ x = fun i : Fin m => if (i : ℕ) < l then (1 : ℝ) else 0})
    (hpos : ∃ x₀ : Fin n → ℝ, (∀ j, 0 < x₀ j) ∧
      A *ᵥ x₀ = fun i : Fin m => if (i : ℕ) < l then (1 : ℝ) else 0)
    (hdual : ∀ y : Fin m → ℝ, 0 ≤ Aᵀ *ᵥ y → ∀ i : Fin m, (i : ℕ) < l → 0 ≤ y i) :
    ∃ w : Fin l → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∃ (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ),
        (x, y, s) ∈ (weightedAnalyticCenter A hA l hl hlm).1.2 ∧
          ∀ j : Fin l, y ⟨j, j.isLt.trans_le hlm⟩ = w j

end WantedExt.Economics
