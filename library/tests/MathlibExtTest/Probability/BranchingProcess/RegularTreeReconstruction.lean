/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.RegularTreeReconstruction
import Mathlib.Tactic.NormNum

/-! # Threshold and channel checks for the regular three-state tree -/

namespace MathlibExtTest.Probability.BranchingProcess.RegularTreeReconstruction

open ProbabilityTheory.ThreeStateBroadcast WantedExt.Probability Filter
open scoped ENNReal Topology

-- At the most negative admissible correlation, branching five is supercritical;
-- branching four is exactly critical and is not covered by the implication.
private lemma negative_admissible : Admissible (-(1/2 : ℝ)) := admissible_iff.mpr (by norm_num)

example : ¬(1 < (4 : ℝ) * (-(1/2 : ℝ))^2) := by norm_num

example : ∃ a : ℝ, 0 < a ∧ Tendsto
    (fun h => advantage (-(1/2 : ℝ)) negative_admissible (PMF.pure 5) h) atTop (𝓝 a) :=
  threeStateReconstruction_regularTree_aboveKestenStigum 5 _ negative_admissible (by norm_num)

-- A perfect channel transmits the root unchanged. At every depth on a binary tree
-- its observation is the multiset with two copies of the preceding observation.
private noncomputable def monochrome : (n : ℕ) → Spin → Observation n
  | 0, i => Observation.leaf i
  | n+1, i => Observation.node n (Multiset.replicate 2 (monochrome n i))

private lemma iid_pure {α : Type*} (a : α) (b : ℕ) :
    iidMultiset (PMF.pure a) b = PMF.pure (Multiset.replicate b a) := by
  induction b with
  | zero => simp
  | succ b ih => rw [iidMultiset_succ, PMF.pure_bind, ih, PMF.pure_map, Multiset.replicate_succ]

private lemma perfect_law (h : Admissible 1) (n : ℕ) (i : Spin) :
    observationLaw 1 h (PMF.pure 2) n i = PMF.pure (monochrome n i) := by
  induction n with
  | zero => rw [observationLaw_zero]; rfl
  | succ n ih => rw [observationLaw_succ, PMF.pure_bind, channel_one, PMF.pure_bind, ih, iid_pure,
      PMF.pure_map]; rfl

private lemma mono_inj (n : ℕ) : Function.Injective (monochrome n) := by
  induction n with
  | zero => exact Observation.leaf.injective
  | succ n ih =>
    intro i j eq
    have h := (Observation.node n).injective eq
    change Multiset.replicate 2 (monochrome n i) = Multiset.replicate 2 (monochrome n j) at h
    have mem : monochrome n i ∈ Multiset.replicate 2 (monochrome n j) := h ▸ (by simp)
    exact ih (by simpa using mem)

-- The posterior on this observation is a point mass at the actual root, not a
-- distribution on an ordered labelling of the leaves.
example (h : Admissible 1) (n : ℕ) (i : Spin) :
    posterior (observationLaw 1 h (PMF.pure 2) n) (monochrome n i) = PMF.pure i := by
  classical
  let L := observationLaw 1 h (PMF.pure 2) n
  have atoms (j : Spin) : L j (monochrome n i) = if j = i then 1 else 0 := by
    dsimp only [L]; rw [perfect_law, PMF.pure_apply]; simp [(mono_inj n).eq_iff, eq_comm]
  have marg : marginal L (monochrome n i) = uniformSpin i := by
    rw [marginal_apply]; simp [atoms, mul_ite]
  have non : marginal L (monochrome n i) ≠ 0 := by rw [marg, uniformSpin_apply]; positivity
  ext j; change posterior L _ j = _
  rw [posterior_apply_of_marginal_ne_zero L non, joint_apply, atoms, marg, PMF.pure_apply]
  by_cases eq : j = i
  · subst j; simp only [ite_true, mul_one]
    exact ENNReal.div_self (marg ▸ non) (uniformSpin.apply_ne_top i)
  · simp [eq]

end MathlibExtTest.Probability.BranchingProcess.RegularTreeReconstruction
