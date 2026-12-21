/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Normed.Series.NormalConvergence
public import MathlibExt.Analysis.SeveralComplexVariablesShared
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # A separating series along a hull-fixed compact exhaustion -/

@[expose] public section

open Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.SeveralComplexVariablesShared

namespace MathlibExt.SeveralComplexVariables

/-- **A separating series along a hull-fixed compact exhaustion.** Let $U \subsetneq \mathbb{C}^n$
be a holomorphically convex domain: a nonempty connected open set such that the holomorphic hull
relative to $U$ of every compact subset of $U$ is compact, where the hull of $K \subseteq U$
consists of those $z \in U$ with $|h(z)| \le \sup_K |h|$ for every holomorphic $h$ on $U$. Suppose
$K_1 \subsetneq K_2 \subsetneq \cdots$ are nonempty compact subsets of $U$, each equal to its hull
relative to $U$, and every compact subset of $U$ is contained in some $K_j$. Fix $p_1 \in K_1$ and
$p_j \in K_j \setminus K_{j-1}$ for $j \ge 2$, with $p_j \to p \in \partial U$. Then there are
holomorphic functions $f_j$ on $U$, $j \ge 1$, with $f_1 = 1$, such that for every $j \ge 2$

$$\sup_{K_{j-1}} |f_j| \le 2^{-j}, \qquad |f_j(p_j)| \ge j + \Big|\sum_{k<j} f_k(p_j)\Big|,$$

and the partial sums $\sum_{k=1}^m f_k$ converge uniformly on every compact subset of $U$ to a
holomorphic function $f$ on $U$ with $|f(p_j)| \ge j - 1$ for every $j \ge 1$; in particular
$|f(p_j)| \to \infty$. The supremum of $|f_j|$ over $K_{j-1}$ is taken in $[0, \infty]$. The
sequences are indexed by the natural numbers, and their terms at $0$ are neither constrained nor
used.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§2.6, proof of Theorem 2.6.3,
implication (iii) to (i), p. 101; Definition 2.6.1, p. 98; Exercise 2.6.14,
p. 102)][lebl2026scv]. -/
public theorem_wanted exists_separating_series_of_hull_exhaustion {n : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsPseudoconvexDomain n U) (hU_ne : U ≠ Set.univ)
    (K : ℕ → Set (Fin n → ℂ)) (hK_nonempty : ∀ j ≥ 1, (K j).Nonempty)
    (hK_compact : ∀ j ≥ 1, IsCompact (K j)) (hK_sub : ∀ j ≥ 1, K j ⊆ U)
    (hK_hull : ∀ j ≥ 1, {z ∈ U | ∀ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h U →
      ‖h z‖ ≤ sSup ((fun w ↦ ‖h w‖) '' K j)} = K j)
    (hK_strict : ∀ j ≥ 1, K j ⊂ K (j + 1))
    (hK_exhaust : ∀ L ⊆ U, IsCompact L → ∃ j ≥ 1, L ⊆ K j)
    (p : ℕ → Fin n → ℂ) (hp_one : p 1 ∈ K 1) (hp : ∀ j ≥ 2, p j ∈ K j \ K (j - 1))
    (q : Fin n → ℂ) (hq : q ∈ frontier U) (hpq : Tendsto p atTop (𝓝 q)) :
    ∃ f : ℕ → (Fin n → ℂ) → ℂ, (∀ j ≥ 1, DifferentiableOn ℂ (f j) U) ∧ f 1 = 1 ∧
      (∀ j : ℕ, 2 ≤ j → supNormOn (f j) (K (j - 1)) ≤ (2⁻¹ : ℝ≥0∞) ^ j ∧
        (j : ℝ) + ‖∑ k ∈ Finset.Ico 1 j, f k (p j)‖ ≤ ‖f j (p j)‖) ∧
      ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F U ∧
        (∀ L ⊆ U, IsCompact L →
          TendstoUniformlyOn (fun m z ↦ ∑ k ∈ Finset.Icc 1 m, f k z) F atTop L) ∧
        (∀ j : ℕ, 1 ≤ j → (j : ℝ) - 1 ≤ ‖F (p j)‖) ∧ Tendsto (fun j ↦ ‖F (p j)‖) atTop atTop

end MathlibExt.SeveralComplexVariables
