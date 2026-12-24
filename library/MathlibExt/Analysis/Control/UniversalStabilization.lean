/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.StateSwitchingFeedback
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Feedback stabilises every system with uncertainty below `3/2 + √2`

This file proves the positive half of Xie and Guo's theorem on how much uncertainty feedback can
deal with, as stated in [L. Guo, *Exploring the capability and limits of the feedback mechanism*
(Theorem 4.1(i), p. 790)][guo2003feedback]: for `L < 3/2 + √2`, one feedback law keeps
`|y_t| + |u_t|` bounded for every unknown `f` with generalized Lipschitz quasi-norm at most `L`,
every bounded noise and every initial value (`exists_feedback_bddAbove_of_lt`).

The law is `stateSwitchingFeedback (-1) 0`, the law of Guo's Remark 4.1 with a negative
threshold, so that it never switches to the tracking feedback: `u_0 = 0` and, for `t ≥ 1`,
`u_t = -(y_{i+1} - u_i) + (m_t + M_t) / 2`, where `y_i`, `i < t`, is the earlier output nearest
to `y_t` (`nearestNeighborEstimate`) and `m_t`, `M_t` are the least and largest outputs up to
time `t`.

The analysis follows [S. Yao, *Universal Stabilization with Six Records*
(eqs. (11)–(17))][yao2026sixrecords], with every past output kept instead of six records. Let
`B_t = M_t - m_t` and let `H_t` be the largest one-step increase of `B` up to time `t`. Every
point of `[m_t, M_t]` is within `H_t` of an output observed so far, so for `t ≥ 1` the earlier
output nearest to `y_t` is within `H_t` of it. If `|f x - f x'| ≤ α (|x - x'| + a)` with
`2 ≤ α < 3/2 + √2` and the noise is bounded by `W`, the next output is therefore within
`α H_t + α a + 2 W` of the midpoint `(m_t + M_t) / 2`, which bounds the growth of `B`.

Yao derives the boundedness of `B` from a growth lemma of Xie and Guo, which a direct argument
replaces here. Fix `β` with `α < β < 3/2 + √2` and `δ = (-4β² + 12β - 1) / (8β)`, which is
positive because `2 ≤ β < 3/2 + √2`. If `H` is unbounded, then from some time on
`(β - α) H_t > α a + 2 W`, and every new record of the increments raises a lower bound `ρ` for
the ratio `B / H` to `ρ + δ`. No record can occur once `ρ ≥ 2β`, so `H` is bounded after all,
and then so is `B`. The outputs stay within `B` of `y_0`, and the plant equation bounds the
controls.

## References

* [L. Guo, *Exploring the capability and limits of the feedback mechanism*][guo2003feedback]
* [S. Yao, *Universal Stabilization with Six Records*][yao2026sixrecords]
-/

open Set MeasureTheory

namespace MathlibExt.Analysis.Control.FeedbackCapabilityWanted

/-! ### The nearest-neighbor estimate and the law -/

/-- The index that `nearestNeighborEstimate` selects: the least index of an earlier observation
nearest to the last one. -/
private noncomputable def nnIndex {n : ℕ} (y : Fin (n + 2) → ℝ) : Fin (n + 1) :=
  (ofLex ((Finset.univ.image fun i : Fin (n + 1) =>
    toLex (|y (Fin.last (n + 1)) - y i.castSucc|, i)).min' (Finset.univ_nonempty.image _))).2

private theorem nearestNeighborEstimate_eq {n : ℕ} (y : Fin (n + 2) → ℝ)
    (u : Fin (n + 1) → ℝ) : nearestNeighborEstimate y u = y (nnIndex y).succ - u (nnIndex y) :=
  rfl

private theorem nnIndex_spec {n : ℕ} (y : Fin (n + 2) → ℝ) (j : Fin (n + 1)) :
    toLex (|y (Fin.last (n + 1)) - y (nnIndex y).castSucc|, nnIndex y) ≤
      toLex (|y (Fin.last (n + 1)) - y j.castSucc|, j) := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.min'_mem _ (Finset.univ_nonempty.image
    fun i : Fin (n + 1) => toLex (|y (Fin.last (n + 1)) - y i.castSucc|, i)))
  have hidx : nnIndex y = k := by
    simp only [nnIndex, ← hk]
    rfl
  rw [hidx, hk]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

private theorem nnIndex_eq_iff {n : ℕ} (y : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    nnIndex y = i ↔ ∀ j, toLex (|y (Fin.last (n + 1)) - y i.castSucc|, i) ≤
      toLex (|y (Fin.last (n + 1)) - y j.castSucc|, j) := by
  refine ⟨fun h => h ▸ nnIndex_spec y, fun h => ?_⟩
  exact congrArg (fun p => (ofLex p).2) (le_antisymm (nnIndex_spec y i) (h (nnIndex y)))

/-- The earlier observation that `nearestNeighborEstimate` selects is nearest to the last one. -/
private theorem abs_sub_nnIndex_le {n : ℕ} (y : Fin (n + 2) → ℝ) (j : Fin (n + 1)) :
    |y (Fin.last (n + 1)) - y (nnIndex y).castSucc| ≤ |y (Fin.last (n + 1)) - y j.castSucc| := by
  rcases Prod.Lex.toLex_le_toLex.1 (nnIndex_spec y j) with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

private theorem toLex_le_toLex_iff {n : ℕ} {a b : ℝ} {i j : Fin (n + 1)} :
    toLex (a, i) ≤ toLex (b, j) ↔ a < b ∨ a ≤ b ∧ i ≤ j := by
  rw [Prod.Lex.toLex_le_toLex]
  refine ⟨fun h => h.imp_right fun h => ⟨h.1.le, h.2⟩, fun h => ?_⟩
  rcases h with h | ⟨h, hij⟩
  · exact Or.inl h
  · rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hij⟩

private theorem measurable_abs_sub {n : ℕ} (a b : Fin n) :
    Measurable fun y : Fin n → ℝ => |y a - y b| :=
  continuous_abs.measurable.comp ((measurable_pi_apply a).fun_sub (measurable_pi_apply b))

private theorem measurable_nnIndex (n : ℕ) : Measurable (nnIndex (n := n)) := by
  have hd : ∀ j : Fin (n + 1), Measurable fun y : Fin (n + 2) → ℝ =>
      |y (Fin.last (n + 1)) - y j.castSucc| := fun j => measurable_abs_sub _ _
  refine measurable_to_countable' fun i => ?_
  have h : nnIndex ⁻¹' {i} = ⋂ j, ({y | |y (Fin.last (n + 1)) - y i.castSucc| <
      |y (Fin.last (n + 1)) - y j.castSucc|} ∪ ({y | |y (Fin.last (n + 1)) - y i.castSucc| ≤
      |y (Fin.last (n + 1)) - y j.castSucc|} ∩ {_y | i ≤ j})) := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_union, mem_inter_iff,
      mem_ofPred_eq, nnIndex_eq_iff, toLex_le_toLex_iff]
  rw [h]
  exact MeasurableSet.iInter fun j => (measurableSet_lt (hd i) (hd j)).union
    ((measurableSet_le (hd i) (hd j)).inter (MeasurableSet.const _))

private theorem measurable_nearestNeighborEstimate {n : ℕ}
    {U : (Fin (n + 2) → ℝ) → Fin (n + 1) → ℝ} (hU : ∀ i, Measurable fun y => U y i) :
    Measurable fun y => nearestNeighborEstimate y (U y) := by
  simp only [nearestNeighborEstimate_eq]
  have hF : Measurable fun p : (Fin (n + 2) → ℝ) × Fin (n + 1) => p.1 p.2.succ - U p.1 p.2 :=
    measurable_from_prod_countable_left fun i => (measurable_pi_apply _).fun_sub (hU i)
  exact hF.comp (measurable_id.prodMk (measurable_nnIndex n))

private theorem measurable_min'_image {α ι : Type*} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
    {g : ι → α → ℝ} (hg : ∀ i, Measurable (g i)) :
    Measurable fun x => (Finset.univ.image fun i => g i x).min' (Finset.univ_nonempty.image _) := by
  have h : ∀ x, (Finset.univ.image fun i => g i x).min' (Finset.univ_nonempty.image _) =
      Finset.univ.inf' Finset.univ_nonempty g x := fun x => by
    rw [Finset.min'_eq_inf', Finset.inf'_image, Finset.inf'_apply]
    rfl
  simp only [h]
  exact Finset.inf'_induction _ _ (fun _ ha _ hb => ha.inf hb) fun i _ => hg i

private theorem measurable_max'_image {α ι : Type*} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
    {g : ι → α → ℝ} (hg : ∀ i, Measurable (g i)) :
    Measurable fun x => (Finset.univ.image fun i => g i x).max' (Finset.univ_nonempty.image _) := by
  have h : ∀ x, (Finset.univ.image fun i => g i x).max' (Finset.univ_nonempty.image _) =
      Finset.univ.sup' Finset.univ_nonempty g x := fun x => by
    rw [Finset.max'_eq_sup', Finset.sup'_image, Finset.sup'_apply]
    rfl
  simp only [h]
  exact Finset.measurable_sup' _ fun i _ => hg i

/-- Every map `stateSwitchingFeedback ε r t` is Borel measurable. -/
private theorem measurable_stateSwitchingFeedback (ε : ℝ) (r : ℕ → ℝ) (t : ℕ) :
    Measurable (stateSwitchingFeedback ε r t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | n
    · rw [show stateSwitchingFeedback ε r 0 = fun _ => 0 from
        funext (stateSwitchingFeedback_zero ε r)]
      exact measurable_const
    · rw [show stateSwitchingFeedback ε r (n + 1) = _ from
        funext (stateSwitchingFeedback_succ ε r n)]
      have hU : ∀ i : Fin (n + 1), Measurable fun y : Fin (n + 2) → ℝ =>
          stateSwitchingFeedback ε r i.val fun j : Fin (i.val + 1) =>
            y (Fin.castLE (by omega) j) := fun i =>
        (ih i.val (by omega)).comp (Measurable.of_eval fun j => measurable_pi_apply _)
      have hd : ∀ i : Fin (n + 1), Measurable fun y : Fin (n + 2) → ℝ =>
          |y (Fin.last (n + 1)) - y i.castSucc| := fun i => measurable_abs_sub _ _
      dsimp only
      exact (measurable_nearestNeighborEstimate hU).fun_neg.fun_add
        (Measurable.ite (measurableSet_lt measurable_const (measurable_min'_image hd))
          (((measurable_min'_image measurable_pi_apply).fun_add
            (measurable_max'_image measurable_pi_apply)).div_const 2) measurable_const)

/-! ### Running extremes -/

/-- The least of `y 0, …, y n`. -/
private noncomputable def runMin (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => y 0
  | n + 1 => min (runMin y n) (y (n + 1))

/-- The largest of `y 0, …, y n`. -/
private noncomputable def runMax (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => y 0
  | n + 1 => max (runMax y n) (y (n + 1))

private theorem runMin_le (y : ℕ → ℝ) {k t : ℕ} (hk : k ≤ t) : runMin y t ≤ y k := by
  induction t with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact le_rfl
  | succ t ih =>
    by_cases h : k ≤ t
    · exact (min_le_left _ _).trans (ih h)
    · obtain rfl : k = t + 1 := by omega
      exact min_le_right _ _

private theorem le_runMax (y : ℕ → ℝ) {k t : ℕ} (hk : k ≤ t) : y k ≤ runMax y t := by
  induction t with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact le_rfl
  | succ t ih =>
    by_cases h : k ≤ t
    · exact (ih h).trans (le_max_left _ _)
    · obtain rfl : k = t + 1 := by omega
      exact le_max_right _ _

private theorem runMin_le_runMax (y : ℕ → ℝ) (t : ℕ) : runMin y t ≤ runMax y t :=
  (runMin_le y (Nat.zero_le t)).trans (le_runMax y (Nat.zero_le t))

private theorem exists_runMin_eq (y : ℕ → ℝ) (t : ℕ) : ∃ k ≤ t, runMin y t = y k := by
  induction t with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨k, hk, hk'⟩ := ih
    rcases min_choice (runMin y t) (y (t + 1)) with h | h
    · exact ⟨k, by omega, h.trans hk'⟩
    · exact ⟨t + 1, le_rfl, h⟩

private theorem exists_runMax_eq (y : ℕ → ℝ) (t : ℕ) : ∃ k ≤ t, runMax y t = y k := by
  induction t with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨k, hk, hk'⟩ := ih
    rcases max_choice (runMax y t) (y (t + 1)) with h | h
    · exact ⟨k, by omega, h.trans hk'⟩
    · exact ⟨t + 1, le_rfl, h⟩

private theorem min'_image_eq_runMin (y : ℕ → ℝ) (t : ℕ) :
    (Finset.univ.image fun k : Fin (t + 1) => y k).min' (Finset.univ_nonempty.image _) =
      runMin y t := by
  refine le_antisymm ?_ (Finset.le_min' _ _ _ fun z hz => ?_)
  · obtain ⟨k, hk, hk'⟩ := exists_runMin_eq y t
    rw [hk']
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun k : Fin (t + 1) => y k)
      (Finset.mem_univ ⟨k, by omega⟩))
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    exact runMin_le y (by omega)

private theorem max'_image_eq_runMax (y : ℕ → ℝ) (t : ℕ) :
    (Finset.univ.image fun k : Fin (t + 1) => y k).max' (Finset.univ_nonempty.image _) =
      runMax y t := by
  refine le_antisymm (Finset.max'_le _ _ _ fun z hz => ?_) ?_
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    exact le_runMax y (by omega)
  · obtain ⟨k, hk, hk'⟩ := exists_runMax_eq y t
    rw [hk']
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k : Fin (t + 1) => y k)
      (Finset.mem_univ ⟨k, by omega⟩))

/-- In a closed loop driven by `stateSwitchingFeedback ε r` with `ε < 0`, the control at time
`n + 1` is `u_i - y_{i+1}` plus the midpoint of the outputs observed so far, for an earlier output
`y_i` nearest to `y_{n+1}`. -/
private theorem exists_control_eq {ε : ℝ} (hε : ε < 0) (r : ℕ → ℝ) {y u : ℕ → ℝ}
    (hu : ∀ t, u t = stateSwitchingFeedback ε r t fun i => y i) (n : ℕ) :
    ∃ i ≤ n, u (n + 1) = u i - y (i + 1) + (runMin y (n + 1) + runMax y (n + 1)) / 2 ∧
      ∀ k ≤ n, |y (n + 1) - y i| ≤ |y (n + 1) - y k| := by
  refine ⟨nnIndex fun k : Fin (n + 2) => y k, by omega, ?_,
    fun k hk => abs_sub_nnIndex_le (fun k : Fin (n + 2) => y k) ⟨k, by omega⟩⟩
  rw [hu (n + 1), stateSwitchingFeedback_succ]
  dsimp only
  rw [ite_eq_left (hε.trans_le (Finset.le_min' _ _ _ fun z hz => ?_))]
  · simp only [Fin.val_castLE, nearestNeighborEstimate_eq, min'_image_eq_runMin,
      max'_image_eq_runMax]
    rw [← hu]
    simp only [Fin.val_succ]
    ring
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
    exact abs_nonneg _

/-! ### Nearest neighbors and the observed range -/

/-- The width `B_t = M_t - m_t` of the range observed up to time `t`. -/
private noncomputable def rangeWidth (y : ℕ → ℝ) (t : ℕ) : ℝ := runMax y t - runMin y t

/-- The largest one-step increase `H_t` of the observed width up to time `t`. -/
private noncomputable def maxIncr (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max (maxIncr y t) (rangeWidth y (t + 1) - rangeWidth y t)

private theorem rangeWidth_nonneg (y : ℕ → ℝ) (t : ℕ) : 0 ≤ rangeWidth y t :=
  sub_nonneg.mpr (runMin_le_runMax y t)

private theorem rangeWidth_le_succ (y : ℕ → ℝ) (t : ℕ) :
    rangeWidth y t ≤ rangeWidth y (t + 1) :=
  sub_le_sub (le_max_left _ _) (min_le_left _ _)

/-- Every point of the observed range is within `H_t` of an observed output. -/
private theorem exists_near_of_mem (y : ℕ → ℝ) (t : ℕ) {z : ℝ} (h1 : runMin y t ≤ z)
    (h2 : z ≤ runMax y t) : ∃ k ≤ t, |z - y k| ≤ maxIncr y t := by
  induction t generalizing z with
  | zero =>
    have hz : z = y 0 := le_antisymm h2 h1
    exact ⟨0, le_rfl, by simp [hz, maxIncr]⟩
  | succ t ih =>
    by_cases hz : runMin y t ≤ z ∧ z ≤ runMax y t
    · obtain ⟨k, hk, hk'⟩ := ih hz.1 hz.2
      exact ⟨k, by omega, hk'.trans (le_max_left _ _)⟩
    · refine ⟨t + 1, le_rfl, le_max_of_le_right ?_⟩
      have hmM := runMin_le_runMax y t
      simp only [rangeWidth, runMin, runMax] at h1 h2 ⊢
      rcases not_and_or.mp hz with h | h
      · rw [not_le] at h
        have hx : y (t + 1) ≤ z := (min_le_iff.mp h1).resolve_left (not_le.mpr h)
        rw [min_eq_right (hx.trans h.le), max_eq_left (by linarith), abs_le]
        constructor <;> linarith
      · rw [not_le] at h
        have hx : z ≤ y (t + 1) := (le_max_iff.mp h2).resolve_left (not_le.mpr h)
        rw [max_eq_right (h.le.trans hx), min_eq_left (by linarith), abs_le]
        constructor <;> linarith

/-- Some earlier output, hence the nearest one, is within `H_{t+1}` of `y (t + 1)`. -/
private theorem exists_near_succ (y : ℕ → ℝ) (t : ℕ) :
    ∃ k ≤ t, |y (t + 1) - y k| ≤ maxIncr y (t + 1) := by
  have hmM := runMin_le_runMax y t
  by_cases hz : runMin y t ≤ y (t + 1) ∧ y (t + 1) ≤ runMax y t
  · obtain ⟨k, hk, hk'⟩ := exists_near_of_mem y t hz.1 hz.2
    exact ⟨k, hk, hk'.trans (le_max_left _ _)⟩
  · rcases not_and_or.mp hz with h | h
    · rw [not_le] at h
      obtain ⟨k, hk, hk'⟩ := exists_runMin_eq y t
      refine ⟨k, hk, le_max_of_le_right ?_⟩
      simp only [rangeWidth, runMin, runMax]
      rw [min_eq_right h.le, max_eq_left (by linarith), abs_le]
      constructor <;> linarith
    · rw [not_le] at h
      obtain ⟨k, hk, hk'⟩ := exists_runMax_eq y t
      refine ⟨k, hk, le_max_of_le_right ?_⟩
      simp only [rangeWidth, runMin, runMax]
      rw [max_eq_right h.le, min_eq_left (by linarith), abs_le]
      constructor <;> linarith

/-- The width grows at most by the amount by which the next output is farther from the midpoint
than half the width. -/
private theorem rangeWidth_succ_sub_le (y : ℕ → ℝ) (s : ℕ) :
    rangeWidth y (s + 1) - rangeWidth y s ≤
      max 0 (|y (s + 1) - (runMin y s + runMax y s) / 2| - rangeWidth y s / 2) := by
  have hmM := runMin_le_runMax y s
  simp only [rangeWidth, runMin, runMax]
  rcases le_total (y (s + 1)) (runMax y s) with h1 | h1
  · rcases le_total (runMin y s) (y (s + 1)) with h2 | h2
    · rw [max_eq_left h1, min_eq_left h2]
      exact le_max_of_le_left (by linarith)
    · rw [max_eq_left h1, min_eq_right h2]
      refine le_max_of_le_right ?_
      rw [abs_of_nonpos (by linarith)]
      linarith
  · rw [max_eq_right h1, min_eq_left (hmM.trans h1)]
    refine le_max_of_le_right ?_
    rw [abs_of_nonneg (by linarith)]
    linarith

/-! ### Growth of the observed range -/

/-- The quadratic `-4α² + 12α - 1`, with roots `3/2 ± √2`, is positive for `2 ≤ α < 3/2 + √2`. -/
private theorem quadratic_pos {α : ℝ} (hα2 : 2 ≤ α) (hα : α < 3 / 2 + √2) :
    0 < -4 * α ^ 2 + 12 * α - 1 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  nlinarith

private theorem monotone_of_eq_max {B H : ℕ → ℝ}
    (hH : ∀ t, H (t + 1) = max (H t) (B (t + 1) - B t)) : Monotone H :=
  monotone_nat_of_le_succ fun t => (le_max_left _ _).trans_eq (hH t).symm

/-- Let `2 ≤ α < 3/2 + √2`, `0 ≤ ρ`, `0 < H` and `ρ H ≤ B`. If the next increment `b` is a new
record, `H < b`, with `b ≤ α H - B / 2`, then `(ρ + δ) b ≤ B + b` for
`δ = (-4α² + 12α - 1) / (8α)`: after the record the ratio of the width to the largest increment
is at least `ρ + δ`. -/
private theorem add_mul_le_add_of_record {α ρ B H b : ℝ} (hα2 : 2 ≤ α) (hα : α < 3 / 2 + √2)
    (hρ : 0 ≤ ρ) (hH : 0 < H) (hB : ρ * H ≤ B) (hb : H < b) (hbα : b ≤ α * H - B / 2) :
    (ρ + (-4 * α ^ 2 + 12 * α - 1) / (8 * α)) * b ≤ B + b := by
  have hκ := quadratic_pos hα2 hα
  set δ := (-4 * α ^ 2 + 12 * α - 1) / (8 * α) with hδ
  have hδα : δ * (8 * α) = -4 * α ^ 2 + 12 * α - 1 := by
    rw [hδ]
    field_simp
  have hδ0 : 0 < δ := by positivity
  have hρα : ρ < 2 * α := by nlinarith
  rcases le_or_gt (ρ + δ) 1 with h | h
  · nlinarith
  · have h1 : (ρ + δ - 1) * b ≤ (ρ + δ - 1) * (α * H - B / 2) :=
      mul_le_mul_of_nonneg_left hbα (by linarith)
    have hq : 2 * α * (ρ + δ - 1) ≤ ρ * (ρ + δ + 1) := by
      nlinarith [sq_nonneg (ρ - (2 * α - 1) / 2)]
    nlinarith

/-- Let `B ≥ 0` be nondecreasing, let `H_{t+1} = max H_t (B_{t+1} - B_t)` and let
`2 ≤ α < 3/2 + √2`. If `H_T > 0` and `B_{t+1} - B_t ≤ max 0 (α H_t - B_t / 2)` for `t ≥ T`, then
the increments of `B` have only finitely many records, so `H` is bounded. -/
private theorem exists_bound_incr {B H : ℕ → ℝ} {α : ℝ} {T : ℕ} (hα2 : 2 ≤ α)
    (hα : α < 3 / 2 + √2) (hB : ∀ t, 0 ≤ B t) (hBm : ∀ t, B t ≤ B (t + 1))
    (hH : ∀ t, H (t + 1) = max (H t) (B (t + 1) - B t)) (hHT : 0 < H T)
    (hg : ∀ t ≥ T, B (t + 1) - B t ≤ max 0 (α * H t - B t / 2)) :
    ∃ C, ∀ t, H t ≤ C := by
  set δ := (-4 * α ^ 2 + 12 * α - 1) / (8 * α)
  have hδ0 : 0 < δ := by
    have := quadratic_pos hα2 hα
    positivity
  have hHm := monotone_of_eq_max hH
  have hpos : ∀ t ≥ T, 0 < H t := fun t ht => hHT.trans_le (hHm ht)
  have step : ∀ t ≥ T, ∀ ρ : ℝ, 0 ≤ ρ → ρ * H t ≤ B t → H t < B (t + 1) - B t →
      (ρ + δ) * H (t + 1) ≤ B (t + 1) := by
    intro t ht ρ hρ h1 h2
    have hb : B (t + 1) - B t ≤ α * H t - B t / 2 := by
      have h3 := hg t ht
      rcases le_total (α * H t - B t / 2) 0 with h4 | h4
      · rw [max_eq_left h4] at h3
        linarith [hpos t ht]
      · rwa [max_eq_right h4] at h3
    have := add_mul_le_add_of_record hα2 hα hρ (hpos t ht) h1 h2 hb
    rw [hH t, max_eq_right h2.le]
    linarith
  have keep : ∀ t ≥ T, ∀ ρ : ℝ, 0 ≤ ρ → ρ * H t ≤ B t → ∀ s ≥ t, ρ * H s ≤ B s := by
    intro t ht ρ hρ h1 s hs
    induction s, hs using Nat.le_induction with
    | base => exact h1
    | succ s hs ih =>
      by_cases h2 : H s < B (s + 1) - B s
      · have h3 := step s (ht.trans hs) ρ hρ ih h2
        have h4 : 0 ≤ δ * H (s + 1) := mul_nonneg hδ0.le (hpos (s + 1) (by omega)).le
        linarith
      · rw [hH s, max_eq_left (not_lt.mp h2)]
        linarith [hBm s]
  by_contra hcon
  push Not at hcon
  have record : ∀ t, ∃ s ≥ t, H s < B (s + 1) - B s := by
    intro t
    by_contra hr
    push Not at hr
    have hconst : ∀ s ≥ t, H s = H t := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => rfl
      | succ s hs ih => rw [hH s, max_eq_left (hr s hs), ih]
    obtain ⟨s, hs⟩ := hcon (H t)
    rcases le_total s t with h | h
    · exact absurd (hHm h) (not_le.mpr hs)
    · exact absurd (hconst s h) hs.ne'
  have hS : ∀ n : ℕ, ∃ t ≥ T, ∀ s ≥ t, (n * δ) * H s ≤ B s := by
    intro n
    induction n with
    | zero => exact ⟨T, le_rfl, fun s _ => by simpa using hB s⟩
    | succ n ih =>
      obtain ⟨t, ht, hts⟩ := ih
      obtain ⟨s, hs, hrec⟩ := record t
      refine ⟨s + 1, by omega, keep (s + 1) (by omega) _ (by positivity) ?_⟩
      have := step s (ht.trans hs) (n * δ) (by positivity) (hts s hs) hrec
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * α / δ)
  obtain ⟨t, ht, hts⟩ := hS n
  obtain ⟨s, hs, hrec⟩ := record t
  have h1 := hts s hs
  have h2 := hpos s (ht.trans hs)
  have h3 : 2 * α ≤ n * δ := (div_le_iff₀ hδ0).mp hn
  have h4 := hg s (ht.trans hs)
  have h5 := mul_le_mul_of_nonneg_right h3 h2.le
  rw [max_eq_left (by linarith)] at h4
  linarith

/-- **Growth lemma.** Let `B ≥ 0` be nondecreasing, let `H_{t+1} = max H_t (B_{t+1} - B_t)` and
let `2 ≤ α < 3/2 + √2` and `D ≥ 0`. If `B_{t+1} - B_t ≤ max 0 (α H_t + D - B_t / 2)` for
`t ≥ 1`, then `B` is bounded. -/
private theorem exists_bound_of_growth {B H : ℕ → ℝ} {α D : ℝ} (hα2 : 2 ≤ α)
    (hα : α < 3 / 2 + √2) (hD : 0 ≤ D) (hB : ∀ t, 0 ≤ B t) (hBm : ∀ t, B t ≤ B (t + 1))
    (hH : ∀ t, H (t + 1) = max (H t) (B (t + 1) - B t))
    (hg : ∀ t ≥ 1, B (t + 1) - B t ≤ max 0 (α * H t + D - B t / 2)) :
    ∃ C, ∀ t, B t ≤ C := by
  set α₁ := (α + (3 / 2 + √2)) / 2 with hα₁
  have h1 : 0 < α₁ - α := by linarith
  have hHm := monotone_of_eq_max hH
  obtain ⟨K, hK⟩ : ∃ K, ∀ t, H t ≤ K := by
    by_cases hc : ∃ T, D / (α₁ - α) < H T
    · obtain ⟨T, hT⟩ := hc
      have hlt : ∀ t ≥ T, D < (α₁ - α) * H t := fun t ht => by
        have := (div_lt_iff₀ h1).mp (hT.trans_le (hHm ht))
        linarith
      refine exists_bound_incr (α := α₁) (T := T + 1) (by linarith) (by linarith) hB hBm hH
        ?_ fun t ht => (hg t (by omega)).trans (max_le_max le_rfl ?_)
      · have := hlt (T + 1) (by omega)
        nlinarith
      · linarith [hlt t (by omega)]
    · push Not at hc
      exact ⟨_, hc⟩
  refine ⟨max (B 1) (2 * (α * K + D)), fun t => ?_⟩
  induction t with
  | zero => exact (hBm 0).trans (le_max_left _ _)
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact le_max_left _ _
    · have h3 := hg t ht
      have h4 : α * H t ≤ α * K := mul_le_mul_of_nonneg_left (hK t) (by linarith)
      have h5 := le_max_right (B 1) (2 * (α * K + D))
      rcases le_total (α * H t + D - B t / 2) 0 with h6 | h6
      · rw [max_eq_left h6] at h3
        linarith
      · rw [max_eq_right h6] at h3
        linarith

/-- **Feedback can stabilise every system with uncertainty below `3/2 + √2`** (Xie and Guo,
IEEE Trans. Automat. Control 45 (2000); stated as Guo, Proc. ICM 2002, arXiv:math/0305011,
Theorem 4.1(i)). Let `L < 3/2 + √2`. There is a feedback law `u_t = h_t(y_0, …, y_t)`, with
each `h_t` Lebesgue measurable as in the source, such that for every noise bound `W > 0`, every
`f : ℝ → ℝ` with generalized Lipschitz quasi-norm `‖f‖ ≤ L`, every noise sequence with
`|w_t| ≤ W` and every initial value `y_0`, the closed loop `y_{t+1} = f(y_t) + u_t + w_{t+1}`
satisfies `sup_t (|y_t| + |u_t|) < ∞`. As in the source, one law serves every noise bound, which
it does not know. -/
public theorem exists_feedback_bddAbove_of_lt (L : ℝ) (hL : L < 3 / 2 + √2) :
    ∃ h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ, (∀ t, NullMeasurable (h t) volume) ∧
      ∀ W : ℝ, 0 < W →
      ∀ f : ℝ → ℝ, (∀ L' > L, ∃ a : ℝ, ∀ x x', |f x - f x'| ≤ L' * (|x - x'| + a)) →
      ∀ w : ℕ → ℝ, (∀ t, |w t| ≤ W) →
      ∀ y u : ℕ → ℝ, (∀ t, u t = h t (fun i => y i)) →
        (∀ t, y (t + 1) = f (y t) + u t + w (t + 1)) →
        BddAbove (range fun t => |y t| + |u t|) := by
  refine ⟨stateSwitchingFeedback (-1) 0,
    fun t => (measurable_stateSwitchingFeedback _ _ t).nullMeasurable,
    fun W hW f hf w hw y u hu hy => ?_⟩
  have hs : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set α := max 2 ((L + (3 / 2 + √2)) / 2)
  have hα2 : 2 ≤ α := le_max_left _ _
  have hαL : L < α := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hαc : α < 3 / 2 + √2 := max_lt (by linarith) (by linarith)
  obtain ⟨a, ha⟩ := hf α hαL
  have ha0 : 0 ≤ α * a := by simpa using ha 0 0
  have hcl : ∀ t, ∃ i ≤ t,
      u (t + 1) = u i - y (i + 1) + (runMin y (t + 1) + runMax y (t + 1)) / 2 ∧
        |y (t + 1) - y i| ≤ maxIncr y (t + 1) := by
    intro t
    obtain ⟨i, hi, hui, hmin⟩ := exists_control_eq (by norm_num) _ hu t
    obtain ⟨k, hk, hk'⟩ := exists_near_succ y t
    exact ⟨i, hi, hui, (hmin k hk).trans hk'⟩
  have hg : ∀ t ≥ 1, rangeWidth y (t + 1) - rangeWidth y t ≤
      max 0 (α * maxIncr y t + (α * a + 2 * W) - rangeWidth y t / 2) := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨i, hi, hui, hd⟩ := hcl s
    have heq : y (s + 1 + 1) - (runMin y (s + 1) + runMax y (s + 1)) / 2 =
        (f (y (s + 1)) - f (y i)) + (w (s + 1 + 1) - w (i + 1)) := by
      rw [hy (s + 1), hui, hy i]
      ring
    have hmid : |y (s + 1 + 1) - (runMin y (s + 1) + runMax y (s + 1)) / 2| ≤
        α * maxIncr y (s + 1) + (α * a + 2 * W) := by
      rw [heq]
      have h1 := abs_add_le (f (y (s + 1)) - f (y i)) (w (s + 1 + 1) - w (i + 1))
      have h2 := abs_sub (w (s + 1 + 1)) (w (i + 1))
      have h3 := ha (y (s + 1)) (y i)
      have h4 := mul_le_mul_of_nonneg_left hd (show 0 ≤ α by linarith)
      linarith [hw (s + 1 + 1), hw (i + 1)]
    exact (rangeWidth_succ_sub_le y (s + 1)).trans (max_le_max le_rfl (by linarith))
  obtain ⟨C, hC⟩ := exists_bound_of_growth hα2 hαc (by linarith) (rangeWidth_nonneg y)
    (rangeWidth_le_succ y) (fun t => rfl) hg
  have hyC : ∀ t, |y t - y 0| ≤ C := by
    intro t
    have h1 := runMin_le y (Nat.zero_le t)
    have h2 := le_runMax y (Nat.zero_le t)
    have h3 := runMin_le y (le_refl t)
    have h4 := le_runMax y (le_refl t)
    have h5 := hC t
    simp only [rangeWidth] at h5
    rw [abs_le]
    constructor <;> linarith
  refine ⟨2 * (|y 0| + C) + |f (y 0)| + α * (C + a) + W, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 := abs_sub_abs_le_abs_sub (y t) (y 0)
  have h2 := abs_sub_abs_le_abs_sub (y (t + 1)) (y 0)
  have h3 := abs_sub_abs_le_abs_sub (f (y t)) (f (y 0))
  have h4 := ha (y t) (y 0)
  have h5 := mul_le_mul_of_nonneg_left (hyC t) (show 0 ≤ α by linarith)
  have h6 : u t = y (t + 1) - f (y t) - w (t + 1) := by
    rw [hy t]
    ring
  have h7 : |u t| ≤ |y (t + 1)| + |f (y t)| + |w (t + 1)| := by
    rw [h6]
    linarith [abs_sub (y (t + 1) - f (y t)) (w (t + 1)), abs_sub (y (t + 1)) (f (y t))]
  change |y t| + |u t| ≤ _
  linarith [hyC t, hyC (t + 1), hw (t + 1)]

end MathlibExt.Analysis.Control.FeedbackCapabilityWanted
