/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import Mathlib.Data.Set.Pairwise.Lattice

/-!
# Reachable states in root reconstruction

Fan and Roch's downstream-disjointness condition concerns *distinct possible root states*.
When every state can reach every other, the condition is equivalent to having at most one
possible root state, not unconditionally false.
-/

@[expose] public section

namespace ProbabilityTheory.RootReconstruction

/-- For a real matrix `Q` on a finite state set, `j` is reachable from `i` when the `(i,j)`
entry of `exp (t Q)` is strictly positive for some strictly positive time `t`.
For a rate matrix these are the positive-probability transitions.
Sources: Fan and Roch, *Necessary and sufficient conditions for consistent root reconstruction
in Markov models on trees*, arXiv:1707.05702v3, §1.1, after Definition 4. -/
noncomputable def reachableStates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (i : ι) : Set ι :=
  {j | ∃ t : ℝ, 0 < t ∧ 0 < ctmcTransition Q t i j}

/-- For a real matrix `Q` on a finite state space, suppose each ordered pair `(i, j)` has
positive `(i, j)` entry in `exp (t Q)` for some `t > 0`. The downstream sets of candidate
states in `s` are then pairwise disjoint exactly when `s` contains at most one state.
This includes the empty set.
Sources: Derived here from Fan and Roch, *Necessary and sufficient conditions for consistent
root reconstruction in Markov models on trees*, arXiv:1707.05702v3, Theorem 1(a). -/
theorem pairwiseDisjoint_reachableStates_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hReach : ∀ i j, j ∈ reachableStates Q i) (s : Set ι) :
    s.PairwiseDisjoint (reachableStates Q) ↔ s.Subsingleton := by
  constructor
  · intro h i hi j hj
    exact Set.pairwiseDisjoint_iff.mp h hi hj ⟨i, hReach i i, hReach j i⟩
  · intro h
    exact h.pairwise _

end ProbabilityTheory.RootReconstruction
