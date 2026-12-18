/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- **Picard criterion for a compact operator.** Let $A:H_1\to H_2$ be compact and linear
between real Hilbert spaces, with singular system $(s_i,u_i,v_i)$ indexed by an initial
segment $I$ of the natural numbers (possibly empty or infinite). The positive singular values
are nonincreasing and tend to zero in the infinite case. The left and right vectors form
orthonormal bases of $\overline{\operatorname{ran} A}$ and $(\ker A)^\perp$, respectively,
with $Av_i=s_i u_i$ and $A^*u_i=s_i v_i$. Write $P$ for the orthogonal projection onto
$\overline{\operatorname{ran} A}$ and $b_i(y)=\langle y,u_i\rangle/s_i$.

For $y\in H_2$, the equation $Ax=y$ is solvable exactly when $Py=y$ and
$\sum_{i\in I}|b_i(y)|^2<\infty$. In that case $x^\dagger=\sum_{i\in I}b_i(y)v_i$
converges in norm, and the solution set is $x^\dagger+\ker A$. The vector $x^\dagger$ lies
in $(\ker A)^\perp$ and uniquely minimizes the norm among all solutions. Perturbing $y$ by
$\delta u_i$, for $\delta>0$, perturbs this minimizer by $(\delta/s_i)v_i$. If the range
is infinite-dimensional, the map taking exact data to their minimum-norm solutions is unbounded.

For each $k\ge 1$, retaining only the first $k$ terms (all available terms if there are fewer)
gives a bounded linear map of the data. It gives the unique minimum-norm solution for the data
orthogonally projected onto the span of the retained left singular vectors.

Source: C. Clason, [*Regularization of Inverse Problems*](https://arxiv.org/abs/2001.00617v2),
8 February 2021, §3.1, Definition 3.2, Lemma 3.4, Theorem 3.5 and Corollary 3.8; §3.2,
Theorem 3.10, (3.13)–(3.14) and the subsequent discussion of noise (pp. 23–24).

Source: B. Jin, [*Computational Inverse Problems*, Lecture 2](https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect2.pdf),
autumn 2024, slide 5 (solvability and the solution set), slides 6–7 (truncation). -/
theorem_wanted picard_criterion
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (hA : IsCompactOperator A) (I : Set ℕ) (hI : IsLowerSet I)
    (s : I → ℝ) (u : I → H₂) (v : I → H₁) (hs : ∀ i, 0 < s i) (hmono : Antitone s)
    (hlim : Tendsto s cofinite (𝓝 0)) (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hleft : (Submodule.span ℝ (Set.range u)).topologicalClosure = A.range.topologicalClosure)
    (hright : (Submodule.span ℝ (Set.range v)).topologicalClosure = A.kerᗮ)
    (hAv : ∀ i, A (v i) = s i • u i) (hAu : ∀ i, A.adjoint (u i) = s i • v i) (y : H₂) :
    let b (z : H₂) (i : I) := inner ℝ z (u i) / s i
    let m (z : H₂) := ∑' i, b z i • v i
    letI := Submodule.topologicalClosure.completeSpace A.range
    ((∃ x, A x = y) ↔ y = A.range.topologicalClosure.starProjection y ∧
      Summable (fun i => (b y i) ^ 2)) ∧
    ((∃ x, A x = y) → HasSum (fun i => b y i • v i) (m y) ∧ m y ∈ A.kerᗮ ∧
      (∀ x, A x = y ↔ ∃ x₀ ∈ A.ker, x = m y + x₀) ∧
      (∀ x, A x = y → x ≠ m y → ‖m y‖ < ‖x‖) ∧
      ∀ i (δ : ℝ), 0 < δ → m (y + δ • u i) = m y + (δ / s i) • v i) ∧
    (¬ FiniteDimensional ℝ A.range → ∀ C : ℝ, ∃ z ∈ A.range, C * ‖z‖ < ‖m z‖) ∧
    (∀ k : ℕ, 0 < k →
      let F := (Finset.range k).preimage (fun i : I => (i : ℕ)) Subtype.val_injective.injOn
      ∃ R : H₂ →L[ℝ] H₁, (∀ z, R z = ∑ i ∈ F, b z i • v i) ∧
        let p := ∑ i ∈ F, inner ℝ y (u i) • u i
        A (R y) = p ∧ ∀ x, A x = p → x ≠ R y → ‖R y‖ < ‖x‖)

end ContinuousLinearMap
