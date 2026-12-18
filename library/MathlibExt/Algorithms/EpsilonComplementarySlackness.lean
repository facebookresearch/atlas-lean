/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algorithms.AssignmentDualGap
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Epsilon-complementary slackness for the assignment problem

For integer costs and integer object prices, the row potential of a person is the least
price-adjusted cost over all objects. A permutation and prices satisfy epsilon-complementary
slackness when every person's assigned adjusted cost is within the tolerance of that row
potential.
-/

@[expose] public section

namespace AssignmentDual

/-- **Row potential induced by object prices.** For integer costs `c` and object prices `p`,
the row potential of person `i` is $\min_k (c(i,k) + p(k))$. -/
def rowPotential {n : ℕ} (c : Fin n → Fin n → ℤ) (p : Fin n → ℤ) (i : Fin n) : ℤ :=
  Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun k ↦ c i k + p k

/-- **Epsilon-complementary slackness for the square assignment problem.** For integer costs
`c`, integer object prices `p`, a permutation `σ` and a real tolerance `ε`: `ε ≥ 0`, and for
every person `i` the assigned adjusted cost `c i (σ i) + p (σ i)` is at most
`rowPotential c p i + ε`. -/
def epsilonComplementarySlackness {n : ℕ} (c : Fin n → Fin n → ℤ) (p : Fin n → ℤ)
    (σ : Equiv.Perm (Fin n)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ i, ((c i (σ i) + p (σ i) : ℤ) : ℝ) ≤ (rowPotential c p i : ℝ) + ε

end AssignmentDual
