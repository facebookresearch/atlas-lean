/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Probability.Process.ContactProcess

/-!
# Ordering of the survival thresholds of the contact process on a homogeneous tree

Let `n ≥ 2` and let `T` be an infinite tree in which every vertex has `n + 1` neighbours, with a
root `ρ`. For the contact process on `T`, built from its graphical representation in
`MathlibExt.Probability.Process.ContactProcess`, the survival thresholds of R. Pemantle,
*The contact process on trees*, Ann. Probab. 20 (1992), Definitions 1.1, satisfy
`λ₁ ≤ λ_a ≤ λ_b ≤ λ₂`.
-/

@[expose] public section

namespace ProbabilityTheory.ContactProcess

/-- **Ordering of the survival thresholds on a homogeneous tree** (R. Pemantle, *The contact
process on trees*, Ann. Probab. 20 (1992), §1, after Definitions 1.1). Let `n ≥ 2` and let `G` be
an infinite tree in which every vertex has `n + 1` neighbours, with root `ρ`. Then the thresholds
`λ₁ = lambda1 G ρ`, `λ_a = lambdaA G ρ`, `λ_b = lambdaB G ρ` and `λ₂ = lambda2 G ρ` of the
contact process on `G` satisfy `λ₁ ≤ λ_a ≤ λ_b ≤ λ₂`. -/
public theorem_wanted lambda1_le_lambdaA_le_lambdaB_le_lambda2 {V : Type*} [Infinite V]
    (G : SimpleGraph V) {n : ℕ} (hn : 2 ≤ n) (hG : G.IsTree)
    (hdeg : ∀ v, (G.neighborSet v).ncard = n + 1) (ρ : V) :
    lambda1 G ρ ≤ lambdaA G ρ ∧ lambdaA G ρ ≤ lambdaB G ρ ∧ lambdaB G ρ ≤ lambda2 G ρ

end ProbabilityTheory.ContactProcess
