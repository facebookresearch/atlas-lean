/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.TreeSearch
import CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests

/-!
# Bandit tree search tests

On the binary tree of depth `2` (seven nodes, four leaves): the number of nodes and of children,
the leaves below a node of depth `1`, the path to a leaf, and the uniqueness of a trajectory from
its leaf. On a history of three rounds playing the leaves `2`, `3` and `2`: the visit counts of the
nodes, the empirical means of the node above the leaves `2` and `3` and the identity with the
means of its leaves, and the independence of the horizon. Allowed leaves: before any round every
leaf is allowed, since all bounds are `+∞` (ties); after one round at leaf `0` the unvisited right
child of the root is preferred, so leaf `0` is no longer allowed; for the depth `0` the only leaf is
allowed; a bandit tree search exists for constant bounds, and in the reward-stack model it plays
allowed leaves almost surely. On the bandit with point-mass rewards `0.2`, `0.5`, `0.9` and `0.4`
at the four leaves: the values and gaps of nodes and the pseudo-regret of the history above,
computed by round and by leaf. On the ternary tree of depth `2`: `13` nodes and three children
of the root.
-/

namespace CSLibExtTest.MachineLearning.Bandit.TreeSearch

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.Bandit.TreeSearch Cslib.MachineLearning.Bandit.TreeSearch.Node

/-! ## The binary tree of depth 2 -/

/-- The node of depth `1` and index `1`, the right child of the root. -/
def right : Node 2 2 := ⟨1, 1⟩

/-- The node of depth `1` and index `0`, the left child of the root. -/
def left : Node 2 2 := ⟨1, 0⟩

/-- The binary tree of depth `2` has `2 ^ 3 - 1 = 7` nodes. -/
example : Fintype.card (Node 2 2) = 7 := by rw [card_node_two]; norm_num

/-- The same count by the general formula `1 + 2 + 4`. -/
example : Fintype.card (Node 2 2) = 7 := by rw [card_node]; decide

/-- The root has two children. -/
example : #({c | IsChild c root} : Finset (Node 2 2)) = 2 := card_children (by decide)

/-- The right child of the root has the leaves `2` and `3` below it. -/
example : leaves right = {2, 3} := by decide

/-- The leaves below the root are all four leaves, and the leaves below a leaf are itself. -/
example : leaves (root : Node 2 2) = univ := leaves_root
example : leaves (leaf 3 : Node 2 2) = {3} := leaves_leaf 3

/-- The path to leaf `3` goes through the right child of the root. -/
example : pathNode (3 : Fin (2 ^ 2)) 1 = right := by decide

/-- The trajectory root, right child, leaf `3` is the path to leaf `3`. -/
example : (![root, right, leaf 3] : Fin 3 → Node 2 2) = fun d ↦ pathNode 3 d := by
  funext d
  refine eq_pathNode_of_isChild (fun d ↦ ?_) (by decide) d
  fin_cases d <;> decide

/-! ## Visit counts and empirical means -/

/-- Three rounds: leaf `2` with reward `1`, leaf `3` with reward `0`, leaf `2` with reward `1/2`. -/
noncomputable def hist : History (2 ^ 2) 3 := ![(2, 1), (3, 0), (2, 1 / 2)]

/-- All three trajectories pass through the right child of the root, none through the left one,
and the root is visited in every round. -/
example : visitCount right hist = 3 := by decide
example : visitCount left hist = 0 := by decide
example : visitCount root hist = 3 := visitCount_root hist

/-- The visit count of the right child is the sum of the counts of its leaves, `2 + 1`. -/
example : visitCount right hist = pullCount 2 hist + pullCount 3 hist := by
  rw [visitCount_eq_sum_pullCount, show leaves right = {2, 3} by decide, sum_pair (by decide)]

/-- Leaf `2` has the rewards `1` and `1/2`, of mean `3/4`. -/
theorem nthReward_hist_two_zero : nthReward 2 hist 0 = 1 := by
  simp [nthReward, Fin.sum_univ_three, hist, pullCount_eq_sum, Fin.take_apply]

theorem nthReward_hist_two_one : nthReward 2 hist 1 = 1 / 2 := by
  simp [nthReward, Fin.sum_univ_three, hist, pullCount_eq_sum, Fin.take_apply]

theorem nthReward_hist_three_zero : nthReward 3 hist 0 = 0 := by
  simp [nthReward, Fin.sum_univ_three, hist, pullCount_eq_sum, Fin.take_apply]

theorem nodeMean_leaf_two : nodeMean hist 2 (leaf 2) = 3 / 4 := by
  rw [nodeMean_leaf, histMean, sum_range_succ, sum_range_one, nthReward_hist_two_zero,
    nthReward_hist_two_one]
  norm_num

/-- The rewards of the rounds through the right child are `1`, `0` and `1/2`: their mean, times
`3`, is `3/2`, which is `2 · (3/4) + 1 · 0` from its two leaves. -/
example : (visitCount right hist : ℝ) * nodeMean hist (visitCount right hist) right =
    2 * (3 / 4) + 1 * 0 := by
  rw [visitCount_mul_nodeMean, show leaves right = {2, 3} by decide, sum_pair (by decide),
    show pullCount 2 hist = 2 by decide, show pullCount 3 hist = 1 by decide]
  rw [← nodeMean_leaf, nodeMean_leaf_two, histMean, sum_range_one, nthReward_hist_three_zero]
  norm_num

/-- The mean of the first two rewards through the right child is the same read off the first two
rounds or off all three. -/
example : nodeMean (Fin.take 2 (by decide) hist) 2 right = nodeMean hist 2 right :=
  nodeMean_take _ right hist (by decide)

/-! ## Allowed leaves -/

/-- Before any round every node is unvisited, so every bound is `+∞` and, the two children of
each internal node being tied, every leaf is allowed. -/
example (B : ∀ t, History (2 ^ 2) t → Node 2 2 → ℝ) (j : Fin (2 ^ 2)) :
    IsAllowedLeaf (treeBound B (default : History (2 ^ 2) 0)) j := by
  intro d c _
  simp [treeBound, visitCount]

/-- One round at leaf `0` with reward `1`. -/
noncomputable def once : History (2 ^ 2) 1 := ![(0, 1)]

/-- After one round at leaf `0`, the right child of the root is still unvisited, of bound `+∞`,
while the left child is visited, of a real bound: leaf `0` is no longer allowed, whatever the
bounds. -/
example (B : ∀ t, History (2 ^ 2) t → Node 2 2 → ℝ) : ¬ IsAllowedLeaf (treeBound B once) 0 := by
  intro h
  have h0 := h 0 right (by decide)
  have hr : visitCount right once = 0 := by decide
  have hl : visitCount (pathNode (0 : Fin (2 ^ 2)) 1) once = 1 := by decide
  simp [treeBound, hr] at h0
  omega

/-- For the depth `0` the tree has one node, the root, which is the only leaf, and it is
allowed for all bounds. -/
example : Fintype.card (Node 3 0) = 1 := by rw [card_node]; rfl
example (b : Node 3 0 → WithTop ℝ) (j : Fin (3 ^ 0)) : IsAllowedLeaf b j := fun d ↦ d.elim0

/-- For constant bounds a bandit tree search exists, and in the reward-stack model of any bandit
it plays an allowed leaf in every round almost surely. -/
example (ν : StochasticBandit (2 ^ 2)) (n : ℕ) (t : Fin n) : ∃ π : Policy (2 ^ 2),
    ∀ᵐ p ∂rewardStackLaw ν π n, IsAllowedLeaf
      (treeBound (fun _ _ _ ↦ (0 : ℝ)) (Fin.take t t.isLt.le p.2)) (p.2 t).1 := by
  obtain ⟨f, hf, -, hπ⟩ := exists_isBanditTreeSearch (D := 2) (K := 2)
    (B := fun _ _ _ ↦ (0 : ℝ)) fun _ _ ↦ measurable_const
  exact ⟨_, ae_isAllowedLeaf_rewardStackLaw ν (fun _ _ ↦ measurable_const) hπ t⟩

/-! ## Values, gaps and the pseudo-regret -/

/-- Point-mass rewards `0.2`, `0.5`, `0.9` and `0.4` at the leaves `0`, `1`, `2` and `3`. -/
noncomputable def ν : StochasticBandit (2 ^ 2) := diracBandit ![0.2, 0.5, 0.9, 0.4]

theorem mean_ν (i : Fin (2 ^ 2)) : ν.mean i = ![0.2, 0.5, 0.9, 0.4] i := by
  simp [StochasticBandit.mean, ν, diracBandit]

theorem hasFiniteMeans_ν : ν.HasFiniteMeans := fun _ ↦ integrable_dirac (by simp)

theorem maxMean_ν : ν.maxMean = 0.9 := by
  refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> norm_num [mean_ν]
  · simpa [mean_ν] using ν.mean_le_maxMean 2

/-- The value of the left child of the root is `max(0.2, 0.5) = 0.5`, so its gap is `0.4`. -/
example : nodeGap ν left = 0.4 := by
  rw [nodeGap, nodeValue_root, maxMean_ν, nodeValue]
  have : (leaves left).sup' (leaves_nonempty left) ν.mean = 0.5 := by
    refine le_antisymm (sup'_le _ _ fun j hj ↦ ?_) ?_
    · rw [show leaves left = {0, 1} by decide] at hj
      rcases mem_insert.1 hj with rfl | hj
      · norm_num [mean_ν]
      · rw [mem_singleton.1 hj]; norm_num [mean_ν]
    · calc (0.5 : ℝ) = ν.mean 1 := by simp [mean_ν]
        _ ≤ _ := le_sup' ν.mean (show (1 : Fin (2 ^ 2)) ∈ leaves left by decide)
  rw [this]
  norm_num

/-- The right child of the root has the optimal leaf `2` below it: its gap is `0`. -/
example : nodeGap ν right = 0 :=
  (nodeGap_eq_zero_iff ν right).2 ⟨2, by decide, by rw [maxMean_ν]; simp [mean_ν]⟩

/-- The pseudo-regret of the history above, by round: `0 + 0.5 + 0`. -/
example : pseudoRegret ν hist = 0.5 := by
  rw [pseudoRegret_eq_sum_nodeGap, Fin.sum_univ_three]
  simp only [nodeGap_leaf, maxMean_ν, hist]
  norm_num [mean_ν]

/-- The same, by leaf: leaf `2` is played twice with gap `0` and leaf `3` once with gap `0.5`. -/
example : pseudoRegret ν hist = 0.5 := by
  rw [pseudoRegret_eq_sum_visitCount_mul_nodeGap]
  change ∑ j : Fin 4, _ = _
  rw [Fin.sum_univ_four]
  simp only [visitCount_leaf, nodeGap_leaf, maxMean_ν,
    show pullCount 0 hist = 0 by decide, show pullCount 1 hist = 0 by decide,
    show pullCount 2 hist = 2 by decide, show pullCount 3 hist = 1 by decide]
  norm_num [mean_ν]

/-- The expected pseudo-regret in the reward-stack model is the regret, for every policy. -/
example (π : Policy (2 ^ 2)) (n : ℕ) :
    ∫ p, pseudoRegret ν p.2 ∂rewardStackLaw ν π n = regret ν π n :=
  integral_pseudoRegret_eq_regret ν π hasFiniteMeans_ν n

/-! ## A ternary tree -/

/-- The ternary tree of depth `2` has `1 + 3 + 9 = 13` nodes, and its root has three children. -/
example : Fintype.card (Node 3 2) = 13 := by rw [card_node]; decide
example : #({c | IsChild c root} : Finset (Node 3 2)) = 3 := card_children (by decide)

end CSLibExtTest.MachineLearning.Bandit.TreeSearch
