/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.TreeSwapCountable

/-!
# Tests for TreeSwap over a countable set of actions

* The class of constant utilities with values in `[0, 1]` is convex, and every learner has external
  regret `0` against it. With the actions `ℕ` and a learner that always plays a geometric
  distribution, which charges every action, the general form of the bound gives swap regret at most
  `3 / d`: for `d = 1` with a horizon beyond `M ^ d`, for `M = 2`, `d = 3` and `T = 5`, where the
  levels with blocks of `4` and `2` rounds end on an unfinished block, and for `M = 3`, `d = 2` and
  `T = 4`. The source's form, with that learner for every horizon and `M ^ (d - 1) ≤ T ≤ M ^ d`,
  gives the same for `M = 2`, `d = 3` and `T = 5`.
* A learner that plays the point mass at the number of averages it has received tells the levels
  apart: after two rounds with `M = d = 2`, the level with blocks of two rounds has received one
  average and the level with blocks of one round, which has just begun anew, none, so TreeSwap puts
  mass `1/2` on each of `0` and `1`. With one level and `M = 2`, the level begins anew after two
  rounds and then receives the third utility alone.
* With that learner, one level, `M = 2` and the utilities `1` at `1` and then `1` at `0`, TreeSwap
  plays the point masses at `0` and then `1`, and exchanging `0` and `1` gains `1` per round.
* For `M ≤ 1` the construction still defines a distribution: for `M = 1` every level receives the
  empty list, and for `M = 0` the deepest level receives the whole history and the others the
  empty list.
-/

namespace MathlibExtTest.GameTheory.TreeSwapCountable

open MathlibExt.GameTheory.CountableRegret
open MathlibExt.GameTheory.Regret (treeSwapFeedback treeSwapFeedback_length treeSwapBlockSize
  treeSwapRestartSize)
open scoped ENNReal

/-- The constant utilities with values in `[0, 1]`. -/
def constants : Set (ℕ → ℝ) := {g | ∃ c ∈ Set.Icc (0 : ℝ) 1, g = fun _ => c}

theorem convex_constants : Convex ℝ constants := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ a b ha hb hab
  refine ⟨a * c + b * c', ⟨by nlinarith [hc.1, hc'.1], by nlinarith [hc.2, hc'.2]⟩, ?_⟩
  funext s
  simp

theorem constants_mem_Icc : ∀ g ∈ constants, ∀ s, g s ∈ Set.Icc (0 : ℝ) 1 := by
  rintro _ ⟨c, hc, rfl⟩ s
  exact hc

/-- The geometric distribution on `ℕ` with masses `2⁻¹ ^ (n + 1)`, which charges every action. -/
noncomputable def geom : PMF ℕ :=
  ⟨fun n => (2⁻¹ : ℝ≥0∞) ^ (n + 1), by
    rw [CompleteLattice.summable.hasSum_iff]
    simp_rw [pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

theorem geom_pos (n : ℕ) : 0 < geom n := by
  change 0 < (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  exact ENNReal.pow_pos (by norm_num) _

/-- The learner that always plays the geometric distribution. -/
noncomputable def alwaysGeom : List (ℕ → ℝ) → PMF ℕ := fun _ => geom

theorem utility_const (x : PMF ℕ) (c : ℝ) : utility (fun _ => c) x = c := by
  unfold utility
  rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq x.apply_ne_top, x.tsum_coe, ENNReal.toReal_one,
    one_mul]

/-- Against constant utilities, every learner has external regret `0`. -/
theorem externalRegret_constants {M : ℕ} (A : List (ℕ → ℝ) → PMF ℕ) (g : Fin M → ℕ → ℝ)
    (hg : ∀ j, g j ∈ constants) :
    externalRegret (fun j : Fin M => A ((List.ofFn g).take j)) g ≤ 0 := by
  choose c hc hgc using hg
  have h : ∀ s, (∑ t, (g t s - utility (g t) (A ((List.ofFn g).take t)))) / M = 0 := by
    intro s
    have : ∀ t, g t s - utility (g t) (A ((List.ofFn g).take t)) = 0 := fun t => by
      rw [hgc t, utility_const]
      simp
    simp [this]
  unfold externalRegret
  have h' : (fun s => (∑ t, (g t s - utility (g t) (A ((List.ofFn g).take t)))) / (M : ℝ)) =
      fun _ => (0 : ℝ) := funext h
  rw [h', ciSup_const]

/-- With one level and a horizon `T = 5` beyond `M ^ d = 2`: swap regret at most `3`. -/
example (f : Fin 5 → ℕ → ℝ) (hf : ∀ t, f t ∈ constants) :
    swapRegret (fun t : Fin 5 => treeSwap alwaysGeom 2 1 le_rfl ((List.ofFn f).take t)) f ≤
      0 + 3 / (1 : ℕ) :=
  treeSwap_swapRegret_le_of_learner convex_constants constants_mem_Icc alwaysGeom
    (externalRegret_constants alwaysGeom) le_rfl le_rfl (by norm_num) f hf

/-- With `M = 2`, `d = 3` and `T = 5`, between `M ^ (d - 1) = 4` and `M ^ d = 8`: the levels with
blocks of `4` and `2` rounds end on an unfinished block, and the swap regret does not exceed `1`. -/
example (f : Fin 5 → ℕ → ℝ) (hf : ∀ t, f t ∈ constants) :
    swapRegret (fun t : Fin 5 => treeSwap alwaysGeom 2 3 (by norm_num) ((List.ofFn f).take t))
      f ≤ 0 + 3 / (3 : ℕ) :=
  treeSwap_swapRegret_le_of_learner convex_constants constants_mem_Icc alwaysGeom
    (externalRegret_constants alwaysGeom) le_rfl (by norm_num) (by norm_num) f hf

/-- With `M = 3`, `d = 2` and `T = 4`, between `M ^ (d - 1) = 3` and `M ^ d = 9`. -/
example (f : Fin 4 → ℕ → ℝ) (hf : ∀ t, f t ∈ constants) :
    swapRegret (fun t : Fin 4 => treeSwap alwaysGeom 3 2 (by norm_num) ((List.ofFn f).take t))
      f ≤ 0 + 3 / (2 : ℕ) :=
  treeSwap_swapRegret_le_of_learner convex_constants constants_mem_Icc alwaysGeom
    (externalRegret_constants alwaysGeom) (by norm_num) (by norm_num) (by norm_num) f hf

/-- The source's form, with a learner for every horizon and `M ^ (d - 1) ≤ T ≤ M ^ d`: with
`M = 2`, `d = 3` and `T = 5`, the swap regret is at most `1`. -/
example (f : Fin 5 → ℕ → ℝ) (hf : ∀ t, f t ∈ constants) :
    swapRegret (fun t : Fin 5 => treeSwap alwaysGeom 2 3 (by norm_num) ((List.ofFn f).take t))
      f ≤ 0 + 3 / (3 : ℕ) :=
  treeSwap_swapRegret_le convex_constants constants_mem_Icc (fun _ => alwaysGeom) (fun _ => 0)
    (fun _ _ => externalRegret_constants alwaysGeom) le_rfl (by norm_num) (by norm_num)
    (by norm_num) f hf

/-- TreeSwap's distribution charges every action when its learner does: here, after any history,
TreeSwap plays the geometric distribution itself. -/
example (h : List (ℕ → ℝ)) (n : ℕ) : 0 < treeSwap alwaysGeom 2 3 (by norm_num) h n := by
  unfold treeSwap
  rw [PMF.bind_apply]
  refine lt_of_lt_of_le ?_ (le_tsum _ ⟨0, by norm_num⟩)
  simp only [alwaysGeom, PMF.ofFintype_apply]
  exact ENNReal.mul_pos (by simp) (geom_pos n).ne'

/-! ## A learner that counts its averages -/

/-- The learner that plays the point mass at the number of averages it has received. -/
noncomputable def countUpdates : List (ℕ → ℝ) → PMF ℕ := fun h => PMF.pure h.length

/-- After two rounds with `M = d = 2`, the level with blocks of two rounds has one average and the
level with blocks of one round, begun anew, has none: TreeSwap puts mass `1/2` on `0`. -/
example (h : List (ℕ → ℝ)) (hh : h.length = 2) :
    treeSwap countUpdates 2 2 (by norm_num) h 0 = 2⁻¹ := by
  simp [treeSwap, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two, PMF.ofFintype_apply,
    countUpdates, PMF.pure_apply, treeSwapFeedback_length, treeSwapBlockSize, hh]

/-- The same mixture puts mass `1/2` on `1`. -/
example (h : List (ℕ → ℝ)) (hh : h.length = 2) :
    treeSwap countUpdates 2 2 (by norm_num) h 1 = 2⁻¹ := by
  simp [treeSwap, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two, PMF.ofFintype_apply,
    countUpdates, PMF.pure_apply, treeSwapFeedback_length, treeSwapBlockSize, hh]

/-- With one level and `M = 2`, the level begins anew after two rounds: after three rounds it has
received the third utility alone. -/
example (f₀ f₁ f₂ : ℕ → ℝ) : treeSwapFeedback 2 1 0 [f₀, f₁, f₂] = [f₂] := by
  apply List.ext_getElem?
  intro j
  simp only [treeSwapFeedback, List.getElem?_ofFn]
  generalize hb : treeSwapBlockSize 2 1 0 = b
  have hb1 : b = 1 := by rw [← hb]; rfl
  subst hb1
  rcases j with _ | j
  · simp [treeSwapRestartSize]
  · simp

-- With one level and `M = 2`, TreeSwap plays the point mass at the number of rounds since its
-- level began anew.
theorem treeSwap_countUpdates (h : List (ℕ → ℝ)) :
    treeSwap countUpdates 2 1 le_rfl h = PMF.pure (h.length % 2) := by
  ext a
  simp [treeSwap, countUpdates, treeSwapFeedback_length, treeSwapBlockSize]

/-- The utility `1` at `1`, then the utility `1` at `0`. -/
noncomputable def flip : Fin 2 → ℕ → ℝ :=
  ![fun s => if s = 1 then 1 else 0, fun s => if s = 0 then 1 else 0]

/-- The exchange of `0` and `1`. -/
def swap01 (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i

/-- TreeSwap plays the point masses at `0` and then `1`, and exchanging `0` and `1` gains `1` per
round: the normalized gain of this exchange is `1`. -/
example : (∑' i, ∑ t : Fin 2,
      (treeSwap countUpdates 2 1 le_rfl ((List.ofFn flip).take t) i).toReal *
        (flip t (swap01 i) - flip t i)) / 2 = 1 := by
  simp_rw [treeSwap_countUpdates]
  have h : ∀ i : ℕ, ∑ t : Fin 2, ((PMF.pure (((List.ofFn flip).take t).length % 2)) i).toReal *
      (flip t (swap01 i) - flip t i) = if i = 0 ∨ i = 1 then 1 else 0 := by
    intro i
    rw [Fin.sum_univ_two]
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i <;> simp [flip, swap01, PMF.pure_apply]
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      simp [flip, swap01, PMF.pure_apply, h0, h1]
  rw [tsum_congr h, tsum_eq_sum (s := {0, 1}) (fun i hi => by simp at hi; simp [hi]),
    Finset.sum_pair (by norm_num)]
  norm_num

/-! ## Degenerate branching -/

/-- For `M = 1`, every level receives the empty list. -/
example (h : List (ℕ → ℝ)) (k : Fin 3) : treeSwapFeedback 1 3 k h = [] := by
  rw [← List.length_eq_zero_iff, treeSwapFeedback_length, Nat.mod_one]

/-- For `M = 0`, the levels above the deepest one receive the empty list. -/
example (h : List (ℕ → ℝ)) : treeSwapFeedback 0 3 1 h = [] := by
  rw [← List.length_eq_zero_iff, treeSwapFeedback_length]
  simp [treeSwapBlockSize]

/-- For `M = 0`, the deepest level receives the whole history. -/
example (h : List (ℕ → ℝ)) : treeSwapFeedback 0 3 2 h = h := by
  apply List.ext_getElem?
  intro j
  simp only [treeSwapFeedback, List.getElem?_ofFn]
  generalize hb : treeSwapBlockSize 0 3 2 = b
  have hb1 : b = 1 := by rw [← hb]; rfl
  subst hb1
  by_cases hj : j < h.length
  · simp [hj, List.getD_eq_getElem?_getD, treeSwapRestartSize]
  · simp [hj]

end MathlibExtTest.GameTheory.TreeSwapCountable
