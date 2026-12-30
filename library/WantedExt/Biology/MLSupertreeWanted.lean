/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.MLSupertree.Risk

/-!
# Consistency and rate of maximum-likelihood supertree reconstruction

`Domains.Biology.Phylogenetics.MLSupertree.Attainment` proves `exists_mle`. The remaining targets
below are `uniform_risk_tail`, `mle_rate`, and `mle_consistent`.
-/

open Filter Finset MeasureTheory
open scoped Topology

@[expose] public section

namespace Domains.Biology.Phylogenetics.MLSupertree

variable {S : Type} [Fintype S] [DecidableEq S]
variable [∀ A : Finset S, MeasurableSpace (Tree A)]
variable {g₀ : ℝ}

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
