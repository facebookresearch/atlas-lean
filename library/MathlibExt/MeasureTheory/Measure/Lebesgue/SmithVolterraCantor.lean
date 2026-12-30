/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Smith–Volterra–Cantor set

At step `n + 1`, remove a central open interval of length `4⁻⁽ⁿ⁺¹⁾` from each
surviving interval. The lengths of the components, rather than a count of all the gaps,
control both the measure of the limit and its empty interior.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace SmithVolterraCantor

/-- Length of each surviving closed interval after `n` steps starting from the unit interval.
Sources: H. J. S. Smith, *On the integration of discontinuous functions* (1874–1875);
length formula derived here for middle gaps of length `4⁻ⁿ` at step `n ≥ 1`. -/
noncomputable def width (n : ℕ) : ℝ := ((1 / 2 : ℝ) ^ n + (1 / 4 : ℝ) ^ n) / 2

/-- Starting with the level-`n` interval with left endpoint `x`, perform `k` more removals,
keeping the two closed end intervals at each step. Here `n,k` are natural and `x` is real.
Sources: H. J. S. Smith, *On the integration of discontinuous functions* (1874–1875);
centered Smith–Volterra–Cantor construction. -/
noncomputable def stage (n : ℕ) : ℕ → ℝ → Set ℝ
  | 0, x => Icc x (x + width n)
  | k + 1, x => stage (n + 1) k x ∪ stage (n + 1) k (x + width n - width (n + 1))

private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

/-- At the split of a level-`n` interval, the middle gap has length `4⁻⁽ⁿ⁺¹⁾`.
Sources: H. J. S. Smith, *On the integration of discontinuous functions* (1874–1875);
centered construction, direct computation. -/
theorem gap_width (n : ℕ) : width n - 2 * width (n + 1) = (1 / 4 : ℝ) ^ (n + 1) := by
  simp only [width, pow_succ]
  ring

private theorem separated (n : ℕ) : 2 * width (n + 1) < width n := by
  have hp : 0 < (1 / 4 : ℝ) ^ (n + 1) := by positivity
  linarith [gap_width n]

private theorem stage_subset (n k : ℕ) (x : ℝ) : stage n k x ⊆ Icc x (x + width n) := by
  induction k generalizing n x with
  | zero => exact Subset.rfl
  | succ k ih =>
    have hg := separated n
    have hp := width_pos (n + 1)
    apply union_subset
    · exact (ih (n + 1) x).trans (Icc_subset_Icc le_rfl (by linarith))
    · exact (ih (n + 1) _).trans (Icc_subset_Icc (by linarith) (by linarith))

private theorem stage_closed (n k : ℕ) (x : ℝ) : IsClosed (stage n k x) := by
  induction k generalizing n x with
  | zero => exact isClosed_Icc
  | succ k ih => exact (ih _ _).union (ih _ _)

private theorem stage_step (n k : ℕ) (x : ℝ) : stage n (k + 1) x ⊆ stage n k x := by
  induction k generalizing n x with
  | zero => exact stage_subset n 1 x
  | succ k ih => exact union_subset_union (ih _ _) (ih _ _)

private theorem stage_measure (n k : ℕ) (x : ℝ) :
    volume (stage n k x) = ENNReal.ofReal (2 ^ k * width (n + k)) := by
  induction k generalizing n x with
  | zero => simp [stage, Real.volume_Icc]
  | succ k ih =>
    have hd : Disjoint (stage (n + 1) k x) (stage (n + 1) k (x + width n - width (n + 1))) := by
      refine Set.disjoint_left.mpr fun y hl hr => ?_
      have h₁ := (stage_subset _ _ _ hl).2
      have h₂ := (stage_subset _ _ _ hr).1
      linarith [separated n]
    have hw := width_pos (n + 1 + k)
    rw [stage, measure_union hd (stage_closed _ _ _).measurableSet, ih, ih,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [show n + 1 + k = n + (k + 1) by omega, pow_succ]
    ring

private theorem segment_width {u v : ℝ} (n k : ℕ) (x : ℝ) (huv : u ≤ v)
    (h : Icc u v ⊆ stage n k x) : v - u ≤ width (n + k) := by
  induction k generalizing n x with
  | zero =>
    have hl := (h (left_mem_Icc.mpr huv)).1
    have hr := (h (right_mem_Icc.mpr huv)).2
    simpa using (show v - u ≤ width n by linarith)
  | succ k ih =>
    let m := x + width n / 2
    have hg := separated n
    have hmid : m ∉ stage n (k + 1) x := by
      rintro (hl | hr)
      · have := (stage_subset _ _ _ hl).2; dsimp [m] at this; linarith
      · have := (stage_subset _ _ _ hr).1; dsimp [m] at this; linarith
    have hm : m < u ∨ v < m := by
      by_contra! hh
      exact hmid (h ⟨hh.1, hh.2⟩)
    rw [show n + (k + 1) = n + 1 + k by omega]
    rcases hm with hm | hm
    · apply ih (n + 1) (x + width n - width (n + 1))
      intro y hy
      rcases h hy with hl | hr
      · have := (stage_subset _ _ _ hl).2
        dsimp [m] at hm
        linarith [hy.1]
      · exact hr
    · apply ih (n + 1) x
      intro y hy
      rcases h hy with hl | hr
      · exact hl
      · have := (stage_subset _ _ _ hr).1
        dsimp [m] at hm
        linarith [hy.2]

/-- The Smith–Volterra–Cantor set is the intersection of all surviving closed sets starting
from `[0,1]` and removing middle gaps of length `4⁻ⁿ` at step `n ≥ 1`.
Sources: H. J. S. Smith, *On the integration of discontinuous functions* (1874–1875);
centered Smith–Volterra–Cantor construction. -/
noncomputable def carrier : Set ℝ := ⋂ k : ℕ, stage 0 k 0

/-- The Smith–Volterra–Cantor set is closed, lies in `[0,1]`, has empty interior and has
Lebesgue measure exactly `1/2`.
Sources: H. J. S. Smith, *On the integration of discontinuous functions* (1874–1875);
measure and interior derived here from the centered construction. -/
theorem carrier_properties : IsClosed carrier ∧ carrier ⊆ Icc 0 1 ∧
    interior carrier = ∅ ∧ volume carrier = ENNReal.ofReal (1 / 2) := by
  have hsub (k : ℕ) : carrier ⊆ stage 0 k 0 := iInter_subset _ k
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h₄ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)
  refine ⟨isClosed_iInter (fun k => stage_closed 0 k 0), ?_, ?_, ?_⟩
  · simpa [stage, width] using hsub 0
  · apply Set.not_nonempty_iff_eq_empty.mp
    intro hi
    obtain ⟨a, b, hab, hi⟩ := isOpen_interior.exists_Ioo_subset hi
    have hc : Icc ((2 * a + b) / 3) ((a + 2 * b) / 3) ⊆ carrier := by
      intro y hy
      exact interior_subset (hi ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have hw : Tendsto (fun k => width k) atTop (𝓝 0) := by
      simpa only [width, zero_add, zero_div] using (h₂.add h₄).div_const 2
    have he := ge_of_tendsto hw (Eventually.of_forall fun k => by
      simpa only [zero_add] using segment_width 0 k 0 (by linarith :
        (2 * a + b) / 3 ≤ (a + 2 * b) / 3) (hc.trans (hsub k)))
    linarith
  · have ht := tendsto_measure_iInter_atTop (μ := (volume : Measure ℝ))
      (fun k => (stage_closed 0 k 0).measurableSet.nullMeasurableSet)
      (antitone_nat_of_succ_le fun k => stage_step 0 k 0)
      ⟨0, by simp [stage, Real.volume_Icc]⟩
    have hm (k : ℕ) : volume (stage 0 k 0) = ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ k) / 2) := by
      rw [stage_measure, zero_add, width]
      congr 1
      rw [mul_div_assoc', mul_add, ← mul_pow, ← mul_pow]
      norm_num
    have hlim : Tendsto (fun k : ℕ => volume (stage 0 k 0)) atTop (𝓝 (ENNReal.ofReal (1 / 2))) := by
      simp_rw [hm]
      apply ENNReal.tendsto_ofReal
      simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add h₂).div_const 2
    exact tendsto_nhds_unique ht hlim

/-- In every nondegenerate real interval `[a,b]` and for every `ε > 0`, there exists a
closed set of positive Lebesgue measure and empty interior whose removal leaves measure
less than `ε` in the interval. Thus the thickness of a nowhere-dense set is not restricted
to the one-half value of the centered Smith–Volterra–Cantor example.
Sources: outer regularity of Lebesgue measure and a countable dense subset of the real line;
the construction by deleting an open cover of that null set is derived here. -/
theorem exists_thick_nowhere_dense {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∃ F ⊆ Icc a b, IsClosed F ∧ interior F = ∅ ∧ 0 < volume F ∧
      volume (Icc a b \ F) < ENNReal.ofReal ε := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense ℝ
  let I := Icc a b
  have hI : 0 < volume I := by rw [show I = Icc a b from rfl, Real.volume_Icc]; positivity
  have hr : volume s < min (volume I) (ENNReal.ofReal ε) := by
    rw [hsc.measure_zero]; exact lt_min hI (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨U, hsU, ho, hU⟩ := s.exists_isOpen_lt_of_lt _ hr
  refine ⟨I \ U, sdiff_subset, isClosed_Icc.sdiff ho, interior_eq_empty_iff_dense_compl.mpr
    (hsd.mono fun x h hx => hx.2 (hsU h)), ?_, ?_⟩
  · apply pos_iff_ne_zero.mpr
    intro hzero
    have h := measure_sdiff_add_inter (μ := volume) I ho.measurableSet
    rw [hzero, zero_add] at h
    have hmono : volume (I ∩ U) ≤ volume U := measure_mono inter_subset_right
    rw [h] at hmono
    exact (hU.trans_le (min_le_left _ _)).not_ge hmono
  · refine (measure_mono ?_).trans_lt (hU.trans_le (min_le_right _ _))
    intro x hx
    by_contra hu
    exact hx.2 ⟨hx.1, hu⟩

end SmithVolterraCantor
