/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.HOORandomTies
import CSLibExtTest.MachineLearning.OptimisticOptimization.HOOPlaysTests

/-!
# Tests for HOO with random tie-breaking

The tie-breaking rules given by coins are `0` outside the rounds and depths that the coins cover,
round `n + 1` and depth `n` for the coins of the first `n` rounds, and inside them the child
`(h + 1, 2i − Z)` of the source for the coin `Z`, the reversed coin with children counted from
`0`.

In round 1, only the root is in `𝒯_0` and both its children have B-value `+∞`, so the tie-breaking
rule of round 1 chooses the node played. With given rules, each child of the root is played in
round 1 either surely or never; in the run with random tie-breaking, the coins of the first round
consist of one coin, at the root, and each child of the root has expected count `1/2`, for any tree
of coverings, parameters, point kernels and noisy evaluations.

On the closed dyadic tree of coverings of `[0, 1]`, with `ν₁ = 2`, `ρ = 1/2` and `ν₂ = 1/2`, the
noisy evaluations whose reward at `x` is `x` and the left endpoints as points, the node `(2, 0)`,
of region `[0, 1/4]`, has suboptimality `3/4 > 2 (1/2)^2`, so all the hypotheses of the bound hold:
in the run with random tie-breaking, HOO plays below it at most `128 log n + 4` times in expectation
in the first `n ≥ 1` rounds.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open MeasureTheory Cslib.MachineLearning.OptimisticOptimization
  Cslib.MachineLearning.OptimisticOptimization.HOO

/-! ## The tie-breaking rules given by coins -/

/-- A round after the coins: the rule is `0`. -/
example (n : ℕ) (c : Coins n) (a : Node 2) : coinRule c n a = 0 := by
  simp [coinRule]

/-- A node of depth `n`, beyond the coins: the rule is `0`. -/
example (n t : ℕ) (c : Coins n) (i : Fin (2 ^ n)) : coinRule c t ⟨n, i⟩ = 0 := by
  simp [coinRule]

/-- The last round and the deepest node that the coins cover: the rule is the reversed coin. -/
example (n : ℕ) (c : Coins (n + 1)) (i : Fin (2 ^ n)) :
    coinRule c n ⟨n, i⟩ = (c (Fin.last n) (Fin.last n) i).rev :=
  coinRule_of_lt c (Nat.lt_succ_self n) (a := ⟨n, i⟩) (Nat.lt_succ_self n)

/-! ## Round 1 -/

/-- The only coin of the first round, at the root. -/
def coinsOneEquiv : Coins 1 ≃ Fin 2 where
  toFun c := c 0 0 ⟨0, by simp⟩
  invFun k := fun _ _ _ ↦ k
  left_inv c := by
    funext t h i
    obtain rfl : t = 0 := Subsingleton.elim _ _
    obtain rfl : h = 0 := Subsingleton.elim _ _
    obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (by
      have hi : (i : ℕ) < 1 := by simp
      exact Nat.lt_one_iff.1 hi)
    rfl
  right_inv _ := rfl

/-- Round 1: the tie-breaking rule of round 1 chooses the child of the root that is played. -/
theorem count_root_child_round_one (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : Fin 1 → ℝ)
    (k : Fin 2) :
    count (nodes ν₁ ρ τ y) (Node.root.child k) = if τ 0 Node.root = k then 1 else 0 := by
  have hz : ∀ y₀ : Fin 0 → ℝ, hooNode ν₁ ρ τ 0 y₀ = Node.root.child (τ 0 Node.root) := by
    intro y₀
    have htree : tree (nodes ν₁ ρ τ y₀) = {Node.root} := by simp [tree]
    have hc : ∀ k, Node.root.child k ∉ tree (nodes ν₁ ρ τ y₀) := fun k ↦ by
      rw [htree, Finset.mem_singleton]; exact Node.child_ne_root _ _
    have hn : nextChild (τ 0) (hooBValue ν₁ ρ τ y₀) Node.root =
        Node.root.child (τ 0 Node.root) := by
      unfold nextChild hooBValue
      rw [bValue_of_not_mem _ (hc 0), bValue_of_not_mem _ (hc 1)]
      simp
    rw [hooNode_eq, descend_of_mem _ _ (root_mem_tree _), hn, descend_of_not_mem _ _ (hc _)]
  have hns : nodes ν₁ ρ τ y = fun _ ↦ Node.root.child (τ 0 Node.root) :=
    funext fun t ↦ by rw [Subsingleton.elim t 0]; exact hz _
  rw [hns]
  generalize τ 0 Node.root = j
  fin_cases j <;> fin_cases k <;> decide

/-- In the run with random tie-breaking, each child of the root has expected count `1/2` after
round 1. -/
example {X : Type*} [MeasurableSpace X] (T : TreeOfCoverings X) (ν₁ ρ : ℝ) (κ : PointKernels T)
    (ν : NoisyEvaluations X) (k : Fin 2) :
    ∫ p, (count (nodes ν₁ ρ (coinRule p.1) (rewards p.2)) (Node.root.child k) : ℝ)
      ∂coinRun T ν₁ ρ κ ν 1 = 1 / 2 := by
  have hcount : ∀ (c : Coins 1) (η : History X 1),
      (count (nodes ν₁ ρ (coinRule c) (rewards η)) (Node.root.child k) : ℝ) =
        if (coinsOneEquiv c).rev = k then 1 else 0 := fun c η ↦ by
    have e : coinRule c 0 Node.root = (coinsOneEquiv c).rev := by
      rw [coinRule_of_lt c Nat.one_pos (a := Node.root) Nat.one_pos]
      rfl
    rw [count_root_child_round_one, e]
    split_ifs <;> simp
  rw [integral_coinRun
    (measurable_from_prod_countable_right fun c ↦ measurable_count_nodes ν₁ ρ (coinRule c) _ 1)
    (C := 1) fun p ↦ by rw [hcount]; split_ifs <;> simp]
  simp only [hcount, integral_const, probReal_univ, one_smul]
  rw [integral_coinLaw, Fintype.sum_equiv coinsOneEquiv _
    (fun j ↦ if j.rev = k then (1 : ℝ) else 0) fun _ ↦ rfl, Fintype.card_congr coinsOneEquiv]
  fin_cases k <;> simp <;> decide

/-! ## All the hypotheses hold -/

/-- All the hypotheses hold for the node `(2, 0)`: in the run with random tie-breaking, HOO plays
below it at most `128 log n + 4` times in expectation in the first `n ≥ 1` rounds. -/
example (n : ℕ) (hn : 1 ≤ n) :
    ∫ p, (count (nodes 2 (1 / 2) (coinRule p.1) (rewards p.2)) nodeTwoZero : ℝ)
      ∂coinRun closedDyadicTree 2 (1 / 2) leftKernels identityEvals n ≤
      128 * Real.log n + 4 := by
  have hrho : (2 : ℝ) * (1 / 2) ^ ((nodeTwoZero.1 : ℕ) : ℝ) = 1 / 2 := by
    rw [Real.rpow_natCast]
    norm_num [nodeTwoZero]
  have hsup : ⨆ x : closedDyadicTree.region nodeTwoZero.1 nodeTwoZero.2,
      meanPayoff identityEvals x = 1 / 4 := iSup_region_two_zero
  have h := integral_count_coinRun_le (ν₂ := 1 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩
    (by norm_num) closedDyadicTree_shrinksGeometrically identityEvals_isWeaklyLipschitz
    leftKernels (a := nodeTwoZero) (by rw [hrho, hsup, bestMeanPayoff_identityEvals]; norm_num) hn
  rw [hrho, hsup, bestMeanPayoff_identityEvals] at h
  convert h using 2
  norm_num
  ring

end CSLibExtTest.MachineLearning.OptimisticOptimization
