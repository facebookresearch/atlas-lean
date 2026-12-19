/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.PairBasedSTDP

/-! # Tests for pair-based spike-timing-dependent plasticity -/

namespace DomainsTest.Biology.Neuroscience.PairBasedSTDP

open WantedExt.Biology.PairBasedSTDPWanted MeasureTheory

private theorem hPairs : ([(0, 1), (2, 1), (0, 3), (2, 3)] : List (ℝ × ℝ)).Perm
    ([0, 2].product [1, 3]) := by
  have hprod : ([0, 2] : List ℝ).product ([1, 3] : List ℝ) =
      ([(0, 1), (0, 3), (2, 1), (2, 3)] : List (ℝ × ℝ)) := rfl
  rw [hprod]
  exact List.Perm.cons (0, 1) (List.Perm.swap (0, 3) (2, 1) [(2, 3)])

private theorem hChron : List.Pairwise
    (fun p q : ℝ × ℝ => applicationTime p ≤ applicationTime q)
    [(0, 1), (2, 1), (0, 3), (2, 3)] := by
  rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
  refine ⟨?_, ?_, ?_, ?_, List.Pairwise.nil⟩
  · intro a' ha'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl <;> norm_num [applicationTime]
  · intro a' ha'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl <;> norm_num [applicationTime]
  · intro a' ha'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    subst ha'
    norm_num [applicationTime]
  · intro a' ha'
    simp only [List.not_mem_nil] at ha'

private theorem concrete :
    let W := learningWindow 2 1 3 2
    (∀ s : ℝ, 0 < s → W s = 2 * Real.exp (-s / 3)) ∧
    (∀ s : ℝ, s < 0 → W s = -1 * Real.exp (s / 2)) ∧
    W 0 = 0 ∧
    Integrable W ∧
    (∫ s : ℝ, W s) = 2 * 3 - 1 * 2 ∧
    ((([(0, 1), (2, 1), (0, 3), (2, 3)] : List (ℝ × ℝ)).map
      (fun pair => W (pair.2 - pair.1))).sum =
      ([1, 3].map (fun tPost => ([0, 2].map (fun tPre => W (tPost - tPre))).sum)).sum) ∧
    weightAfter W 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] 0 = 1 ∧
    (∀ i : Fin ([(0, 1), (2, 1), (0, 3), (2, 3)] : List (ℝ × ℝ)).length,
      weightAfter W 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] (i.val + 1) =
        min 5 (max 0 (weightAfter W 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] i.val +
          W ((([(0, 1), (2, 1), (0, 3), (2, 3)] :
            List (ℝ × ℝ))[i.val]'i.isLt).2 -
            (([(0, 1), (2, 1), (0, 3), (2, 3)] : List (ℝ × ℝ))[i.val]'i.isLt).1)))) ∧
    (∀ n : ℕ, n ≤ ([(0, 1), (2, 1), (0, 3), (2, 3)] : List (ℝ × ℝ)).length →
      weightAfter W 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] n ∈ Set.Icc 0 5) ∧
    (∀ t : ℝ, weightAt W 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] t =
      weightAfter W 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)]
        ((([(0, 1), (2, 1), (0, 3), (2, 3)] : List (ℝ × ℝ)).takeWhile
          (fun pair => decide (applicationTime pair ≤ t)))).length) :=
  pair_based_stdp_learning_window 2 1 3 2 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) [0, 2] [1, 3] [(0, 1), (2, 1), (0, 3), (2, 3)]
    hPairs hChron 1 (by norm_num [Set.mem_Icc])

-- A causal pre-before-post pair is potentiated by the positive window branch.
example : learningWindow 2 1 3 2 1 = 2 * Real.exp (-1 / 3) := by
  obtain ⟨hpos, -⟩ := concrete
  exact hpos 1 (by norm_num)

-- An anticausal post-before-pre pair is depressed by the negative window branch.
example : learningWindow 2 1 3 2 (-1) = -1 * Real.exp (-1 / 2) := by
  obtain ⟨-, hneg, -⟩ := concrete
  exact hneg (-1) (by norm_num)

-- Simultaneous spikes give no update.
example : learningWindow 2 1 3 2 0 = 0 := by
  obtain ⟨-, -, hzero, -⟩ := concrete
  exact hzero

-- The window is integrable.
example : Integrable (learningWindow 2 1 3 2) := by
  obtain ⟨-, -, -, hInt, -⟩ := concrete
  exact hInt

-- The total integral is `2 * 3 - 1 * 2 = 4`.
example : (∫ s : ℝ, learningWindow 2 1 3 2 s) = 4 := by
  obtain ⟨-, -, -, -, hval, -⟩ := concrete
  norm_num at hval
  exact hval

-- The all-to-all double sum over two presynaptic and two postsynaptic spikes unfolds to
-- the four pair increments: three potentiations and one depression.
example : ([1, 3].map fun tPost =>
      ([0, 2].map fun tPre => learningWindow 2 1 3 2 (tPost - tPre)).sum).sum =
    2 * Real.exp (-1 / 3) + -1 * Real.exp (-1 / 2) + 2 * Real.exp (-3 / 3) +
      2 * Real.exp (-1 / 3) := by
  obtain ⟨hpos, hneg, -, -, -, hsum, -, -, -, -⟩ := concrete
  rw [← hsum]
  have h1 : learningWindow 2 1 3 2 1 = 2 * Real.exp (-1 / 3) := hpos 1 (by norm_num)
  have h2 : learningWindow 2 1 3 2 (-1) = -1 * Real.exp (-1 / 2) := hneg (-1) (by norm_num)
  have h3 : learningWindow 2 1 3 2 3 = 2 * Real.exp (-3 / 3) := hpos 3 (by norm_num)
  norm_num [List.map_cons, List.sum_cons, List.sum_nil, h1, h2, h3]
  ring

-- With no increments applied, the weight is the initial weight.
example : weightAfter (learningWindow 2 1 3 2) 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] 0
    = 1 := by
  obtain ⟨-, -, -, -, -, -, h0, -⟩ := concrete
  exact h0

-- The first scheduled increment applies the `(0, 1)` pair update with clipping.
example : weightAfter (learningWindow 2 1 3 2) 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] 1 =
    min 5 (max 0 (1 + learningWindow 2 1 3 2 1)) := by
  obtain ⟨-, -, -, -, -, -, h0, hstep, -, -⟩ := concrete
  have h := hstep ⟨0, by decide⟩
  simpa [h0] using h

-- Partial and complete clipped weights stay in `[0, 5]`.
example : weightAfter (learningWindow 2 1 3 2) 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] 2 ∈
    Set.Icc 0 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, hbound, -⟩ := concrete
  exact hbound 2 (by decide)

example : weightAfter (learningWindow 2 1 3 2) 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] 4 ∈
    Set.Icc 0 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, hbound, -⟩ := concrete
  exact hbound 4 (by decide)

-- At time `2` the two pairs with later spike at most `2` have been applied.
example : weightAt (learningWindow 2 1 3 2) 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] 2 =
    weightAfter (learningWindow 2 1 3 2) 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, htime⟩ := concrete
  have e1 : decide (applicationTime (0, 1) ≤ 2) = true := by
    apply decide_eq_true
    norm_num [applicationTime]
  have e2 : decide (applicationTime (2, 1) ≤ 2) = true := by
    apply decide_eq_true
    norm_num [applicationTime]
  have e3 : decide (applicationTime (0, 3) ≤ 2) = false := by
    apply decide_eq_false
    norm_num [applicationTime]
  have htw : (([(0, 1), (2, 1), (0, 3), (2, 3)] : List (ℝ × ℝ)).takeWhile
      fun pair => decide (applicationTime pair ≤ 2)) = [(0, 1), (2, 1)] := by
    simp [e1, e2, e3]
  have hlen : (([(0, 1), (2, 1), (0, 3), (2, 3)] : List (ℝ × ℝ)).takeWhile
      fun pair => decide (applicationTime pair ≤ 2)).length = 2 := by
    simp [htw]
  have h := htime 2
  rw [hlen] at h
  exact h

-- At time `0` no pair has occurred, so the weight is still the initial weight.
example : weightAt (learningWindow 2 1 3 2) 5 1 [(0, 1), (2, 1), (0, 3), (2, 3)] 0
    = 1 := by
  obtain ⟨-, -, -, -, -, -, h0, -, -, htime⟩ := concrete
  have e : decide (applicationTime (0, 1) ≤ 0) = false := by
    apply decide_eq_false
    norm_num [applicationTime]
  have htw : (([(0, 1), (2, 1), (0, 3), (2, 3)] : List (ℝ × ℝ)).takeWhile
      fun pair => decide (applicationTime pair ≤ 0)) = [] := by
    simp [e]
  have hlen : (([(0, 1), (2, 1), (0, 3), (2, 3)] : List (ℝ × ℝ)).takeWhile
      fun pair => decide (applicationTime pair ≤ 0)).length = 0 := by
    simp [htw]
  have h := htime 0
  rw [hlen, h0] at h
  exact h

end DomainsTest.Biology.Neuroscience.PairBasedSTDP
