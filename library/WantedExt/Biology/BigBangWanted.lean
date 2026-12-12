/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.BigBang.BrownianEstimator
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Big bang, Brownian information, and root-state consistency -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Domains.Biology.Phylogenetics.BigBang

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]

/-- For nested rooted trees of uniformly bounded height, with the number of sampled tips
tending to infinity, the big bang condition is equivalent to divergence of `1ᵀ Vₙ⁻¹ 1`.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2 and Theorem 1, first bullet](https://arxiv.org/abs/2111.07445v1). -/
theorem_wanted bigBang_iff_tendsto_information (T : ∀ n, Tree (V n))
    (hNested : Nested T) (hHeight : BoundedHeight T)
    (hTips : Tendsto (fun n => (T n).leaves.card) atTop atTop) :
    BigBangCondition T ↔ Tendsto (fun n => information (T n).covariance) atTop atTop

/-- At fixed positive Brownian scale, nested trees of uniformly bounded height with growing
sample size admit a consistent estimator of the real root trait exactly when the big bang
condition holds.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2 and Theorems 1–3](https://arxiv.org/abs/2111.07445v1). -/
theorem_wanted consistentlyEstimable_brownian_iff (T : ∀ n, Tree (V n))
    (hNested : Nested T) (hHeight : BoundedHeight T)
    (hTips : Tendsto (fun n => (T n).leaves.card) atTop atTop) (σ : ℝ) (hσ : 0 < σ) :
    ConsistentlyEstimable (fun n μ => (T n).brownianLaw μ σ) (fun μ => μ) ↔ BigBangCondition T

/-- For a regular finite-state CTMC along nested trees of uniformly bounded height with
growing sample size, a regular CTMC with at least two states has a consistent root classifier
exactly when the big bang condition holds. The state space is the finite measurable space of
distinguishable states.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, Lemma 2 and Theorem 1](https://arxiv.org/abs/2111.07445v1).

The source's necessity argument compares distinct root states. A singleton state space does
not need a big bang condition, as the constant classifier always reports the root state. -/
theorem_wanted consistentlyClassifies_discrete_iff (T : ∀ n, Tree (V n))
    (hNested : Nested T) (hHeight : BoundedHeight T)
    (hTips : Tendsto (fun n => (T n).leaves.card) atTop atTop)
    {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Matrix S S ℝ) (hQ : IsRegularDiscrete Q) :
    ConsistentlyClassifies (fun n a => (T n).discreteLaw Q a) (fun a => a) ↔ BigBangCondition T

/-- At fixed positive Brownian scale, the root threshold state for nonzero liabilities is
consistently classifiable from thresholded leaves exactly when the big bang condition holds
for nested trees of uniformly bounded height with growing sample size.

Source: Ho and Dinh, [arXiv:2111.07445v1, Theorems 4–5](https://arxiv.org/abs/2111.07445v1).

The source's sufficiency proof treats the two signs by assuming without loss of generality
that the sign is positive; it does not treat zero root liability. -/
theorem_wanted consistentlyClassifies_threshold_iff (T : ∀ n, Tree (V n))
    (hNested : Nested T) (hHeight : BoundedHeight T)
    (hTips : Tendsto (fun n => (T n).leaves.card) atTop atTop) (σ : ℝ) (hσ : 0 < σ) :
    ConsistentlyClassifies (fun n (μ : {μ : ℝ // μ ≠ 0}) => (T n).thresholdLaw μ.val σ)
      (fun μ => Tree.thresholdState μ.val) ↔ BigBangCondition T

/-- The Brownian root MLE itself is consistent exactly when its information diverges. The
sample grows without bound, the trees are nested, and their heights need not be bounded.

Source: Ho and Dinh, [arXiv:2111.07445v1, Lemma 1 and §4](https://arxiv.org/abs/2111.07445v1). -/
theorem_wanted rootEstimate_consistent_iff (T : ∀ n, Tree (V n)) (hNested : Nested T)
    (hTips : Tendsto (fun n => (T n).leaves.card) atTop atTop) (σ : ℝ) (hσ : 0 < σ) :
    (∀ μ ε : ℝ, 0 < ε → Tendsto
      (fun n => ((T n).brownianLaw μ σ).real
        {y | ε ≤ |rootEstimate (T n).covariance (fun i => y i) - μ|}) atTop (𝓝 0)) ↔
      Tendsto (fun n => information (T n).covariance) atTop atTop

/-- If the Brownian information stays bounded along a sequence with growing sample size,
then there is no consistent estimator of the root threshold state from thresholded observations,
even just for nonzero liabilities. Tree heights need not be bounded.

Source: Ho and Dinh, [arXiv:2111.07445v1, Theorem 4 and §4](https://arxiv.org/abs/2111.07445v1). -/
theorem_wanted not_consistentlyClassifies_threshold_of_bounded_information
    (T : ∀ n, Tree (V n)) (hNested : Nested T)
    (hTips : Tendsto (fun n => (T n).leaves.card) atTop atTop) (σ : ℝ) (hσ : 0 < σ)
    (hBound : ∃ C : ℝ, ∀ n, information (T n).covariance ≤ C) :
    ¬ ConsistentlyClassifies (fun n (μ : {μ : ℝ // μ ≠ 0}) => (T n).thresholdLaw μ.val σ)
      (fun μ => Tree.thresholdState μ.val)

/-- Bounded height cannot be dropped from the equivalence of the big bang condition and
diverging Brownian information: there is a nested sequence of stars, with `n+1` leaves in
tree `n`, satisfying the big bang condition with bounded information.

Source: Ho and Dinh, [arXiv:2111.07445v1, §4, the nested star example](https://arxiv.org/abs/2111.07445v1). -/
theorem_wanted exists_nested_star_bigBang_bounded_information :
    ∃ T : ∀ n, Tree (Fin (n + 2)), Nested T ∧ ¬ BoundedHeight T ∧
      (∀ n, ∀ a b, (T n).graph.Adj a b ↔ a = (T n).root ∧ b ≠ (T n).root) ∧
      BigBangCondition T ∧ ∃ C : ℝ, ∀ n, information (T n).covariance ≤ C

/-- There is a nested sequence of unbounded-height stars, sampled with `n+1` leaves in tree
`n`, for which both the big bang condition and divergent Brownian information hold but the
symmetric two-state continuous-time chain has no consistent root classifier.

Source: Ho and Dinh, [arXiv:2111.07445v1, §4, Theorem 6](https://arxiv.org/abs/2111.07445v1).

The rate-one symmetric generator is a choice of time scale for the counterexample. -/
theorem_wanted exists_nested_star_bigBang_information_not_discrete :
    ∃ T : ∀ n, Tree (Fin (n + 2)), Nested T ∧ ¬ BoundedHeight T ∧
      (∀ n, ∀ a b, (T n).graph.Adj a b ↔ a = (T n).root ∧ b ≠ (T n).root) ∧
      BigBangCondition T ∧ Tendsto (fun n => information (T n).covariance) atTop atTop ∧
      ¬ ConsistentlyClassifies
        (fun n (a : Fin 2) => (T n).discreteLaw !![-1, 1; 1, -1] a) (fun a => a)

end Domains.Biology.Phylogenetics.BigBang
