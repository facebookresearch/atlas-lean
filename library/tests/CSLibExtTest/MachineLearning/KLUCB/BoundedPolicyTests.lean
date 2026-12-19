/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.KLUCB.BoundedPolicy

/-!
# Tests for kl-UCB with rewards in [0, 1]

* The index: an arm never pulled has index `1`, even for a negative schedule; a mean above `1` is
  clipped to `1`, with index `1`; a mean below `0` is clipped to `0`, with index below `1`; with a
  negative level the index of the mean `1/2` is `1/2`; a reward in `[0, 1]` is not clipped.
* The property: with one arm every policy follows kl-UCB; after the empty history any law on the
  arms is allowed; after a history in which two arms have equal indices, any law on them is
  allowed.
* The least-index instance: it follows kl-UCB, so the almost sure statements apply to it; after a
  tie it pulls the least arm; on reward stacks it pulls arms `0`, `1`, `2` first, and after an
  arm that always pays `1` and an arm that always pays `0` it pulls the first; its choices are
  measurable.
-/

namespace CSLibExtTest.MachineLearning.KLUCB.Bounded

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.KLUCB MathlibExt.InformationTheory
open scoped ENNReal

/-! ## The index -/

/-- `boundedKLIndex_of_pullCount_eq_zero`: with no pull the index is `1`, even for a negative
schedule. -/
example : boundedKLIndex (fun _ ↦ -1) (default : History 2 0) 0 = 1 :=
  boundedKLIndex_of_pullCount_eq_zero _ (by simp [pullCount])

/-- One round of arm `0`, with reward `y`. -/
noncomputable def one (y : ℝ) : History 2 1 :=
  Fin.snoc (default : History 2 0) ((0 : Fin 2), y)

theorem pullCount_one (y : ℝ) : pullCount (0 : Fin 2) (one y) = 1 := by
  simp only [one, pullCount_snoc]
  simp [pullCount]

theorem histMean_one (y : ℝ) : histMean (one y) 1 0 = y := by
  simp only [histMean, one, nthReward_snoc]
  simp [nthReward, pullCount]

/-- A mean above `1` is clipped to `1`, whose index is `1`. -/
example (f : ℕ → ℝ) : boundedKLIndex f (one 2) 0 = 1 := by
  rw [boundedKLIndex, pullCount_one, histMean_one,
    Set.projIcc_of_right_le _ (by norm_num : (1 : ℝ) ≤ 2)]
  exact klIndex_one 1 (f 1)

/-- A mean below `0` is clipped to `0`; after one pull its index is below `1`, whatever the
schedule. -/
example (f : ℕ → ℝ) : boundedKLIndex f (one (-1)) 0 < 1 := by
  rw [boundedKLIndex, pullCount_one, histMean_one,
    Set.projIcc_of_le_left _ (by norm_num : (-1 : ℝ) ≤ 0)]
  exact klIndex_lt_one (f 1) (fun h ↦ absurd (congrArg Subtype.val h) (by norm_num)) one_ne_zero

/-- `coe_projIcc_histMean`: the reward `1/2` is not clipped. -/
example : (Set.projIcc (0 : ℝ) 1 zero_le_one (histMean (one (1 / 2)) 1 0) : ℝ) = 1 / 2 := by
  rw [coe_projIcc_histMean (fun u _ ↦ ?_) 1, histMean_one]
  rw [Subsingleton.elim u (Fin.last 0), one, Fin.snoc_last]
  norm_num

/-- A negative level acts as `0`: after one pull with reward `1/2`, the index is `1/2`. -/
example : (boundedKLIndex (fun _ ↦ -1) (one (1 / 2)) 0 : ℝ) = 1 / 2 := by
  set p : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 2) with hp
  have hp' : (p : ℝ) = 1 / 2 := by
    rw [hp, Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
  have hk : klIndex p 1 (-1) = p := by
    refine le_antisymm (klIndex_le_of_forall fun q hq ↦ ?_) (le_klIndex p 1 (-1))
    rw [Nat.cast_one, one_mul, ENNReal.ofReal_of_nonpos (by norm_num), nonpos_iff_eq_zero,
      binaryRelativeEntropy_eq_zero_iff] at hq
    exact hq.symm.le
  rw [boundedKLIndex, pullCount_one, histMean_one, ← hp, hk, hp']

/-! ## The property -/

/-- With one arm, every policy follows kl-UCB, whatever the schedule. -/
example (f : ℕ → ℝ) (π : Policy 1) : IsBoundedKLUCB f π where
  unplayed t h ht := by
    obtain rfl : t = 0 := by omega
    exact ae_of_all _ fun i ↦ by simp [pullCount]
  maximal t h ht := ae_of_all _ fun i j ↦ by rw [Subsingleton.elim j i]

/-- After the empty history every arm is unpulled, so any law on the arms meets the first
condition: the order of the first pulls is free. -/
example (μ : Measure (Fin 3)) : ∀ᵐ i ∂μ, pullCount i (default : History 3 0) = 0 :=
  ae_of_all _ fun i ↦ by simp [pullCount]

/-- Two rounds, arm `0` then arm `1`, both with reward `1/2`. -/
noncomputable def hTie : History 2 2 :=
  Fin.snoc (Fin.snoc (default : History 2 0) ((0 : Fin 2), (1 / 2 : ℝ))) ((1 : Fin 2), (1 / 2 : ℝ))

theorem pullCount_hTie (i : Fin 2) : pullCount i hTie = 1 := by
  simp only [hTie, pullCount_snoc]
  fin_cases i <;> simp [pullCount]

theorem histMean_hTie (i : Fin 2) : histMean hTie 1 i = 1 / 2 := by
  simp only [histMean, hTie, nthReward_snoc, pullCount_snoc]
  fin_cases i <;> simp [nthReward, pullCount]

theorem boundedKLIndex_hTie (f : ℕ → ℝ) (i : Fin 2) :
    boundedKLIndex f hTie i = boundedKLIndex f hTie 0 := by
  rw [boundedKLIndex, boundedKLIndex, pullCount_hTie i, pullCount_hTie 0, histMean_hTie i,
    histMean_hTie 0]

/-- Ties are free: when the two arms have equal indices, any law on them meets the second
condition. -/
example (f : ℕ → ℝ) (μ : Measure (Fin 2)) :
    ∀ᵐ i ∂μ, ∀ j, boundedKLIndex f hTie j ≤ boundedKLIndex f hTie i :=
  ae_of_all _ fun i j ↦ by rw [boundedKLIndex_hTie f i, boundedKLIndex_hTie f j]

/-! ## The least-index instance -/

/-- `isBoundedKLUCB_boundedKLUCB` and `IsBoundedKLUCB.ae_pullCount_take_eq_one`: under every
bandit with two arms, the instance almost surely pulls each arm once in the first two of three
rounds. -/
example (f : ℕ → ℝ) (ν : StochasticBandit 2) :
    ∀ᵐ h ∂canonicalLaw ν (boundedKLUCB f) 3, ∀ i, pullCount i (Fin.take 2 (by norm_num) h) = 1 :=
  (isBoundedKLUCB_boundedKLUCB f).ae_pullCount_take_eq_one ν (by norm_num)

/-- `IsBoundedKLUCB.ae_boundedKLIndex_le_take`: the third round almost surely pulls an arm of
largest index. -/
example (f : ℕ → ℝ) (ν : StochasticBandit 2) :
    ∀ᵐ h ∂canonicalLaw ν (boundedKLUCB f) 3, ∀ j,
      boundedKLIndex f (Fin.take 2 (by norm_num) h) j ≤
        boundedKLIndex f (Fin.take 2 (by norm_num) h) (h 2).1 := by
  filter_upwards [(isBoundedKLUCB_boundedKLUCB f).ae_boundedKLIndex_le_take ν 3] with h hh
  exact hh 2 le_rfl

/-- The least-index instance breaks the tie toward arm `0`. -/
example (f : ℕ → ℝ) : boundedKLArm f hTie = 0 := by
  have hm : (List.finRange 2).argmax (fun i ↦ (boundedKLIndex f hTie i : ℝ)) = some 0 := by
    refine List.argmax_eq_some_iff.2 ⟨List.mem_finRange 0,
      fun a _ ↦ by rw [boundedKLIndex_hTie f a], fun a _ _ ↦ ?_⟩
    rw [List.idxOf_finRange, List.idxOf_finRange, Fin.val_zero]
    exact Nat.zero_le _
  rw [boundedKLArm, dite_eq_right (by norm_num), hm, Option.getD_some]

/-- `boundedKLArm_detRun_of_lt`: on any stacks of three arms, the second round pulls arm `1`. -/
example (f : ℕ → ℝ) (x : ℕ → Fin 3 → ℝ) :
    boundedKLArm f (detRun (fun _ h ↦ boundedKLArm f h) x 1) = 1 :=
  boundedKLArm_detRun_of_lt f x (by norm_num)

/-- `pullCount_detRun_boundedKLArm_of_le`: after two of three rounds, arm `2` is unpulled. -/
example (f : ℕ → ℝ) (x : ℕ → Fin 3 → ℝ) :
    pullCount 2 (detRun (fun _ h ↦ boundedKLArm f h) x 2) = 0 := by
  rw [pullCount_detRun_boundedKLArm_of_le f x 2 (by norm_num)]
  rfl

/-- Stacks on which arm `0` always pays `1` and arm `1` always pays `0`. -/
def xAB : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0

/-- `boundedKLIndex_detRun` and `boundedKLIndex_le_boundedKLArm`: after the two first rounds,
arm `0` has index `1` and arm `1` an index below `1`, so the third round pulls arm `0`. -/
example (f : ℕ → ℝ) : boundedKLArm f (detRun (fun _ h ↦ boundedKLArm f h) xAB 2) = 0 := by
  set H := detRun (fun _ h ↦ boundedKLArm f h) xAB 2 with hH
  have hc : ∀ i : Fin 2, pullCount i H = 1 := fun i ↦ by
    rw [hH, pullCount_detRun_boundedKLArm_of_le f xAB i le_rfl]
    exact ite_eq_left i.isLt
  have h0 : boundedKLIndex f H 0 = 1 := by
    rw [hH, boundedKLIndex_detRun, ← hH, hc 0]
    have hm : (∑ m ∈ range 1, xAB m 0) / ((1 : ℕ) : ℝ) = 1 := by simp [xAB]
    rw [hm, Set.projIcc_right]
    exact klIndex_one 1 (f 2)
  have h1 : boundedKLIndex f H 1 < 1 := by
    rw [hH, boundedKLIndex_detRun, ← hH, hc 1]
    have hm : (∑ m ∈ range 1, xAB m 1) / ((1 : ℕ) : ℝ) = 0 := by simp [xAB]
    rw [hm, Set.projIcc_left]
    exact klIndex_lt_one (f 2) (fun h ↦ absurd (congrArg Subtype.val h) (by norm_num)) one_ne_zero
  by_contra hne
  have harm : boundedKLArm f H = 1 := by
    rcases Fin.exists_fin_two.1 ⟨boundedKLArm f H, rfl⟩ with h | h
    · exact absurd h hne
    · exact h
  have := boundedKLIndex_le_boundedKLArm f H le_rfl 0
  rw [harm, h0] at this
  exact absurd (lt_of_le_of_lt this h1) (lt_irrefl _)

/-- `measurable_boundedKLArm`: the event that arm `0` is pulled after three rounds is
measurable. -/
example (f : ℕ → ℝ) : MeasurableSet {h : History 2 3 | boundedKLArm f h = 0} :=
  measurable_boundedKLArm f 3 (measurableSet_singleton 0)

end CSLibExtTest.MachineLearning.KLUCB.Bounded
