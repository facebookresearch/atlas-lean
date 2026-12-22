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
* In one round on `ℕ`, with the geometric distribution played and utility `1` only at action `0`,
  the swap regret, a supremum over all maps `ℕ → ℕ`, is `1/2`, attained by the map sending every
  action to `0`, which is no permutation.
* A learner that plays action `1` before any feedback and action `0` afterwards has external regret
  at most `1 / n` over `n` rounds against the convex class of utilities in `[0, 1]` largest at
  action `0`, which holds nonconstant utilities. With `M = 5` and `d = 4` the bound is
  `1/5 + 3/4 = 19/20`, below `1`: by the documented theorem for `T = 130`, within the source's
  range, and by the general form for `T = 640`, after the root level has begun anew; in both, the
  levels with blocks of `125` and `25` rounds end on an unfinished block.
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

/-! ## The swap regret of one round -/

/-- The utility `1` at action `0` and `0` at every other action. -/
noncomputable def atZero : ℕ → ℝ := fun s => if s = 0 then 1 else 0

theorem geom_toReal (n : ℕ) : (geom n).toReal = (2⁻¹ : ℝ) ^ (n + 1) := by
  change ((2⁻¹ : ℝ≥0∞) ^ (n + 1)).toReal = _
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

theorem summable_geom : Summable fun n => (geom n).toReal :=
  ENNReal.summable_toReal geom.tsum_coe_ne_top

theorem tsum_geom : ∑' n, (geom n).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq geom.apply_ne_top, geom.tsum_coe, ENNReal.toReal_one]

theorem summable_geom_mul (u : ℕ → ℝ) (hu : ∀ s, u s ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun n => (geom n).toReal * u n :=
  summable_geom.of_nonneg_of_le (fun n => mul_nonneg ENNReal.toReal_nonneg (hu n).1)
    (fun n => mul_le_of_le_one_right ENNReal.toReal_nonneg (hu n).2)

theorem atZero_mem (s : ℕ) : atZero s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold atZero
  split_ifs <;> norm_num

-- The gain of a swap `π` in the one-round instance: the mass that `π` sends to `0`, minus the
-- mass `1/2` of `0`.
theorem gain_atZero (π : ℕ → ℕ) :
    ∑' i, (geom i).toReal * (atZero (π i) - atZero i) =
      ∑' i, (geom i).toReal * atZero (π i) - 1 / 2 := by
  have h0 : ∑' i, (geom i).toReal * atZero i = 1 / 2 := by
    rw [tsum_eq_single 0 (fun i hi => by simp [atZero, hi])]
    simp [atZero, geom_toReal]
  simp_rw [mul_sub]
  rw [(summable_geom_mul _ fun i => atZero_mem (π i)).tsum_sub
    (summable_geom_mul _ atZero_mem), h0]

theorem gain_atZero_le (π : ℕ → ℕ) : ∑' i, (geom i).toReal * atZero (π i) - 1 / 2 ≤ 1 / 2 := by
  have h : ∑' i, (geom i).toReal * atZero (π i) ≤ ∑' i, (geom i).toReal :=
    (summable_geom_mul _ fun i => atZero_mem (π i)).tsum_le_tsum
      (fun i => mul_le_of_le_one_right ENNReal.toReal_nonneg (atZero_mem (π i)).2) summable_geom
  rw [tsum_geom] at h
  linarith

/-- In one round on `ℕ`, play the geometric distribution and give utility `1` only to action `0`:
the swap regret is `1/2`, attained by the swap that sends every action to `0`, which is no
permutation. -/
example : swapRegret (fun _ : Fin 1 => geom) (fun _ : Fin 1 => atZero) = 1 / 2 := by
  have h : swapRegret (fun _ : Fin 1 => geom) (fun _ : Fin 1 => atZero) =
      ⨆ π : ℕ → ℕ, (∑' i, (geom i).toReal * atZero (π i) - 1 / 2) := by
    unfold swapRegret
    refine iSup_congr fun π => ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, div_one]
    exact gain_atZero π
  rw [h]
  refine le_antisymm (ciSup_le gain_atZero_le) ?_
  refine le_ciSup_of_le ⟨1 / 2, ?_⟩ (fun _ => 0) ?_
  · rintro _ ⟨π, rfl⟩
    exact gain_atZero_le π
  · simp [atZero, tsum_geom]
    norm_num

/-! ## The bound with a learner that uses its feedback -/

/-- The utilities with values in `[0, 1]` that are largest at action `0`. -/
def peakAtZero : Set (ℕ → ℝ) := {g | (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ s, g s ≤ g 0}

theorem convex_peakAtZero : Convex ℝ peakAtZero := by
  rintro g ⟨hg, hg0⟩ g' ⟨hg', hg0'⟩ a b ha hb hab
  refine ⟨fun s => ⟨?_, ?_⟩, fun s => ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · nlinarith [(hg s).1, (hg' s).1]
  · nlinarith [(hg s).2, (hg' s).2]
  · nlinarith [hg0 s, hg0' s]

/-- The learner that plays action `1` before any feedback and action `0` once it has some. -/
noncomputable def oneThenZero : List (ℕ → ℝ) → PMF ℕ :=
  fun h => if h = [] then PMF.pure 1 else PMF.pure 0

theorem utility_pure (g : ℕ → ℝ) (a : ℕ) : utility g (PMF.pure a) = g a := by
  unfold utility
  rw [tsum_eq_single a (fun s hs => by simp [PMF.pure_apply, hs])]
  simp [PMF.pure_apply]

/-- Over `n ≥ 1` rounds on `peakAtZero`, its normalized external regret is at most `1 / n`: only
its first round, on action `1`, can lose, and by at most `1`. -/
theorem externalRegret_oneThenZero {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℕ → ℝ)
    (hg : ∀ j, g j ∈ peakAtZero) :
    externalRegret (fun j : Fin n => oneThenZero ((List.ofFn g).take j)) g ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold externalRegret
  refine ciSup_le fun s => ?_
  rw [div_le_div_iff_of_pos_right hn']
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  have h0 : oneThenZero ((List.ofFn g).take ((0 : Fin (m + 1)) : ℕ)) = PMF.pure 1 := by
    simp [oneThenZero]
  have hj : ∀ j : Fin m, oneThenZero ((List.ofFn g).take ((j.succ : Fin (m + 1)) : ℕ)) =
      PMF.pure 0 := by
    intro j
    simp [oneThenZero]
  simp only [h0, hj, utility_pure]
  have hfirst : g 0 s - g 0 1 ≤ 1 := by linarith [((hg 0).1 s).2, ((hg 0).1 1).1]
  have hrest : ∑ j : Fin m, (g j.succ s - g j.succ 0) ≤ 0 :=
    Finset.sum_nonpos fun j _ => by linarith [(hg j.succ).2 s]
  linarith

/-- Within the source's range, with `M = 5`, `d = 4` and `T = 130`, between `5 ^ 3 = 125` and
`5 ^ 4 = 625`, so that the levels with blocks of `125` and `25` rounds end on an unfinished block:
the documented theorem, with that learner for every horizon `n` and the bound `1 / n`, gives swap
regret at most `1/5 + 3/4 = 19/20`, below `1`. -/
theorem swapRegret_le_inRange (f : Fin 130 → ℕ → ℝ) (hf : ∀ t, f t ∈ peakAtZero) :
    swapRegret (fun t : Fin 130 => treeSwap oneThenZero 5 4 (by norm_num) ((List.ofFn f).take t))
      f ≤ 19 / 20 := by
  have h := treeSwap_swapRegret_le convex_peakAtZero (fun g hg => hg.1) (fun _ => oneThenZero)
    (fun n : ℕ => (1 : ℝ) / n) (fun n hn g hg => externalRegret_oneThenZero hn g hg)
    (M := 5) (d := 4) (T := 130) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f hf
  refine h.trans (le_of_eq ?_)
  norm_num

/-- After a restart, with `M = 5`, `d = 4` and `T = 640`, beyond `5 ^ 4 = 625`, so that the root
level has begun anew and the levels with blocks of `125` and `25` rounds again end on an
unfinished block: the documented theorem cannot express this horizon, and its general form, with
the learner for `5` rounds and the bound `1/5`, gives the same `19/20`. -/
theorem swapRegret_le_afterRestart (f : Fin 640 → ℕ → ℝ) (hf : ∀ t, f t ∈ peakAtZero) :
    swapRegret (fun t : Fin 640 => treeSwap oneThenZero 5 4 (by norm_num) ((List.ofFn f).take t))
      f ≤ 19 / 20 := by
  have h := treeSwap_swapRegret_le_of_learner convex_peakAtZero (fun g hg => hg.1) oneThenZero
    (fun g hg => externalRegret_oneThenZero (n := 5) (by norm_num) g hg) (d := 4) (T := 640)
    (by norm_num) (by norm_num) (by norm_num) f hf
  refine h.trans (le_of_eq ?_)
  norm_num

/-- Nonconstant utilities in that class: in round `t`, utility `1` at the actions up to `t % 3`
and `0` beyond. -/
noncomputable def steps (T : ℕ) : Fin T → ℕ → ℝ := fun t s => if s ≤ (t : ℕ) % 3 then 1 else 0

theorem steps_mem (T : ℕ) (t : Fin T) : steps T t ∈ peakAtZero := by
  refine ⟨fun s => ?_, fun s => ?_⟩ <;> unfold steps <;> split_ifs <;> simp_all

/-- With these utilities the bound holds below `1` in both regimes. -/
example : swapRegret (fun t : Fin 130 => treeSwap oneThenZero 5 4 (by norm_num)
      ((List.ofFn (steps 130)).take t)) (steps 130) < 1 :=
  (swapRegret_le_inRange _ (steps_mem 130)).trans_lt (by norm_num)

example : swapRegret (fun t : Fin 640 => treeSwap oneThenZero 5 4 (by norm_num)
      ((List.ofFn (steps 640)).take t)) (steps 640) < 1 :=
  (swapRegret_le_afterRestart _ (steps_mem 640)).trans_lt (by norm_num)

end MathlibExtTest.GameTheory.TreeSwapCountable
