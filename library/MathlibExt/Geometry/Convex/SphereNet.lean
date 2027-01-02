/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Probability.RandomBernoulliMatrices.OpNorm
import Mathlib.Tactic.Linarith

/-! # Small nets on the Euclidean unit sphere

For `0 < δ < 1`, the unit sphere of `ℝᵏ` has a `δ`-net of at most `(4/δ)ᵏ` of its own points,
where distances are chord lengths. The proof specializes the volumetric net of a bounded set,
`MathlibExt.Probability.RandomBernoulliMatrices.exists_net`, whose bound is `(1 + 2/δ)ᵏ`.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry* (Lecture 9, the net bound
  immediately before Lemma 9.2, pp. 48–49)][ball1997elementary] (not read; unverified).
-/

public section

namespace MathlibExt.Geometry.Convex

open Metric

/-- **Small nets on the Euclidean unit sphere.** For every natural number $k$ and every real
$\delta$ with $0 < \delta < 1$, there is a finite set $N$ of points of the unit sphere
$S^{k-1} = \{x \in \mathbb{R}^k : |x| = 1\}$ with at most $(4/\delta)^k$ elements such that every
$\theta \in S^{k-1}$ has some $\psi \in N$ with $|\theta - \psi| \le \delta$. Here $|\cdot|$ is the
Euclidean norm. For $k = 0$ the sphere is empty and the claim is trivial.

Source: [K. Ball, *An Elementary Introduction to Modern Convex Geometry* (Lecture 9, the net bound
immediately before Lemma 9.2, pp. 48–49)][ball1997elementary] (not read; unverified). -/
theorem exists_finset_sphere_net (k : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin k)),
      (N : Set (EuclideanSpace ℝ (Fin k))) ⊆ sphere 0 1 ∧ (N.card : ℝ) ≤ (4 / δ) ^ k ∧
        ∀ θ ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1, ∃ ψ ∈ N, ‖θ - ψ‖ ≤ δ := by
  obtain ⟨N, hN, hcard, hnet⟩ := Probability.RandomBernoulliMatrices.exists_net
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (S := sphere 0 1) (Set.subset_univ _)
    zero_le_one (fun x hx => (mem_sphere_zero_iff_norm.mp hx).le) hδ0
  rw [finrank_top, finrank_euclideanSpace_fin] at hcard
  refine ⟨N, hN, hcard.trans (pow_le_pow_left₀ (by positivity) ?_ k), hnet⟩
  rw [le_div_iff₀ hδ0, add_mul, div_mul_cancel₀ _ hδ0.ne']
  linarith

end MathlibExt.Geometry.Convex
