/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.MLSupertree.Risk

/-! # Consistency and rate of maximum-likelihood supertree reconstruction -/

open Filter Finset MeasureTheory
open scoped Topology

@[expose] public section

namespace Domains.Biology.Phylogenetics.MLSupertree

variable {S : Type} [Fintype S] [DecidableEq S]
variable [∀ A : Finset S, MeasurableSpace (Tree A)]
variable {g₀ : ℝ}

/-- The maximum likelihood is attained on the bounded BHV tree space, which includes
unresolved trees. This is a statement about maximizers, not about a particular tie-breaking
rule.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2 and §3.2](https://arxiv.org/abs/2105.01723v1).

Attainment is derived from the stated compact geometry and continuous log likelihood. -/
theorem_wanted exists_mle (M : Model S g₀) (hg₀ : 0 < g₀)
    (hLip : M.LocalLogLipschitz) {L : ℕ → Finset S} {k : ℕ} (y : Sample L k) :
    ∃ T : BoundedTree (univ : Finset S) g₀, M.IsMLE y T

/-- Uniform risk concentration on bounded BHV space: for every confidence level there is
one constant valid for all `k ≥ 3`, and the bound holds simultaneously for all candidates.

Source: Ho and Dinh, [arXiv:2105.01723v1, Lemma 3.4](https://arxiv.org/abs/2105.01723v1).

The failure bound is stated in real outer probability, so no measurability assumption on the
supremum over candidate trees is needed in the statement. -/
theorem_wanted uniform_risk_tail (M : Model S g₀) (hg₀ : 0 < g₀)
    (truth : BoundedTree (univ : Finset S) g₀) (L : ℕ → Finset S)
    (hpos : M.Positive) (hLip : M.LocalLogLipschitz) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≥ 3,
      (M.sampleLaw truth L k).real {y : Sample L k | ∃ T,
        C * Real.log k / Real.sqrt k < |M.risk truth T y - M.meanRisk truth T L k|} ≤ δ

/-- Weak quartet coverage, identifiability, and the local KL lower bound on the observed
leaf sets give the source's rate for the ML supertree. The probability bound applies to the
existence of any maximizer outside the claimed error radius, and hence to any measurable
choice of maximizer. The threshold in sample size can depend on `δ`.

Source: Ho and Dinh, [arXiv:2105.01723v1, Theorem 1 and Remark 2.3](https://arxiv.org/abs/2105.01723v1).

At least four taxa are implicit in the proof's quartet separation step; with fewer taxa the
covering condition is vacuous. The exponent `m` is the one in the KL bound as in §3.3. -/
theorem_wanted mle_rate (M : Model S g₀) (hg₀ : 0 < g₀) (hTaxa : 4 ≤ Fintype.card S)
    (R : Restrictions S) (truth : BoundedTree (univ : Finset S) g₀)
    (hresolved : truth.val.Resolved) (L : ℕ → Finset S) (γ m : ℝ)
    (hcover : WeakCover L γ) (hid : M.Identifiable R truth)
    (hpos : M.Positive) (hLip : M.LocalLogLipschitz) (hGrowth : M.KLGrowth R truth L m)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K,
      (M.sampleLaw truth L k).real {y : Sample L k | ∃ T, M.IsMLE y T ∧
        C * (Real.log k / (k : ℝ) ^ (γ - 1 / 2)) ^ (1 / m) < truth.val.bhvDistance T.val} ≤ δ

/-- The ML supertree converges in probability without assuming a power-law lower bound on
KL. The failure probability for any maximizer outside each fixed open error ball tends to
zero. This implies convergence in probability of every measurable sequence of maximizers.

Source: Ho and Dinh, [arXiv:2105.01723v1, Corollary 1 and §3.3](https://arxiv.org/abs/2105.01723v1).

At least four taxa are implicit in the quartet argument. -/
theorem_wanted mle_consistent (M : Model S g₀) (hg₀ : 0 < g₀) (hTaxa : 4 ≤ Fintype.card S)
    (R : Restrictions S) (truth : BoundedTree (univ : Finset S) g₀)
    (hresolved : truth.val.Resolved) (L : ℕ → Finset S) (γ : ℝ)
    (hcover : WeakCover L γ) (hid : M.Identifiable R truth)
    (hpos : M.Positive) (hLip : M.LocalLogLipschitz) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k => (M.sampleLaw truth L k).real {y : Sample L k | ∃ T,
      M.IsMLE y T ∧ ε ≤ truth.val.bhvDistance T.val}) atTop (𝓝 0)

end Domains.Biology.Phylogenetics.MLSupertree
