/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Hybrid.HalfOpenExecution
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Floor.Semiring
import MathlibExt.Robotics.Hybrid.DwellDivergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dwell time and Zeno executions

The first transition may occur at the initial time. Apply the duration estimates to the
intervals *after* that transition, counting jumps by index, not by distinct time values.
The bounds and geometric example are derived on the ATLAS page `af_bba8e7fe8152f1516ae65458`.
-/

@[expose] public noncomputable section

open Filter

namespace ControlTheory.Hybrid

namespace TimeSet

/-- Left endpoint of interval `i` in a hybrid time set with infinitely many intervals. -/
def startTime (τ : TimeSet ⊤) (i : ℕ) : ℝ := (τ.interval ⟨i, le_top⟩).start

/-- Time of the transition out of interval `i`, indexed from zero. -/
def jumpTime (τ : TimeSet ⊤) (i : ℕ) : ℝ := τ.startTime (i + 1)

/-- The transition time is the included right endpoint of the outgoing interval. -/
theorem jumpTime_eq_stop (τ : TimeSet ⊤) (i : ℕ) :
    (τ.interval ⟨i, le_top⟩).rightClosed ∧
      (τ.interval ⟨i, le_top⟩).stop = ↑(τ.jumpTime i) :=
  τ.joins ⟨i, le_top⟩ le_top

/-- Length of interval `i`, including the possibly degenerate initial interval at `i = 0`. -/
def duration (τ : TimeSet ⊤) (i : ℕ) : ℝ := τ.jumpTime i - τ.startTime i

/-- An infinite hybrid time set is Zeno when its interval lengths have finite sum.

Source: [J. Lygeros, *Lecture Notes on Hybrid Systems*
(Definition 3.5, p. 26) (not read; unverified)][lygeros2004hybrid], as cited by the ATLAS
page for the Zeno convention. -/
def IsZeno (τ : TimeSet ⊤) : Prop := Summable τ.duration

/-- If each interval after the initial one lasts at least `δ > 0`, jump `k` is at least
`k * δ` after the initial time, the jump times tend to infinity and the time set is not Zeno. -/
theorem dwell_bounds (τ : TimeSet ⊤) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i ≥ 1, δ ≤ τ.duration i) :
    (∀ k : ℕ, k * δ ≤ τ.jumpTime k - τ.startTime 0) ∧
      Tendsto τ.jumpTime atTop atTop ∧ ¬ τ.IsZeno := by
  let d := fun i : ℕ ↦ τ.duration (i + 1)
  have hd' : ∀ i, δ ≤ d i := fun i ↦ hd (i + 1) (Nat.succ_pos i)
  have elapsed (k : ℕ) : Robotics.Hybrid.dwellElapsed d k = τ.jumpTime k - τ.jumpTime 0 :=
    Finset.sum_range_sub τ.jumpTime k
  have h₀ : τ.startTime 0 ≤ τ.jumpTime 0 := by
    apply WithTop.coe_le_coe.mp
    rw [← (τ.jumpTime_eq_stop 0).2]
    exact (τ.interval ⟨0, le_top⟩).start_le_stop
  refine ⟨fun k ↦ ?_, tendsto_atTop.2 fun b ↦ ?_, ?_⟩
  · exact (Robotics.Hybrid.dwellElapsed_ge hd' k).trans
      ((elapsed k).le.trans (sub_le_sub_left h₀ _))
  · have ht := Robotics.Hybrid.dwellElapsed_tendsto_atTop hδ hd'
    filter_upwards [ht.eventually_ge_atTop (b - τ.jumpTime 0)] with k hk
    rw [elapsed] at hk
    exact (sub_le_sub_iff_right _).mp hk
  · intro hz
    have hsmall := (show Summable τ.duration from hz).tendsto_atTop_zero.eventually
      (eventually_lt_nhds hδ)
    obtain ⟨i, hi, hlt⟩ := ((eventually_ge_atTop 1).and hsmall).exists
    exact (hd i hi).not_gt hlt

/-- Strict positivity alone does not preclude Zeno behaviour: lengths `2⁻ⁱ` sum to two
and admit no positive uniform lower bound even after the first interval. -/
theorem exists_geometric_zeno :
    ∃ τ : TimeSet ⊤, (∀ i, τ.duration i = (1 / 2 : ℝ) ^ i) ∧ (∀ i, 0 < τ.duration i) ∧
      HasSum τ.duration 2 ∧ τ.IsZeno ∧ ¬ ∃ δ > 0, ∀ i ≥ 1, δ ≤ τ.duration i := by
  let s := fun i : ℕ ↦ ∑ j ∈ Finset.range i, (1 / 2 : ℝ) ^ j
  have step (i : ℕ) : s (i + 1) = s i + (1 / 2 : ℝ) ^ i := Finset.sum_range_succ _ _
  let τ : TimeSet ⊤ := {
    interval := fun i ↦ {
      start := s i.val
      stop := ↑(s (i.val + 1))
      rightClosed := True
      start_le_stop := WithTop.coe_le_coe.mpr (by
        rw [step]
        exact le_add_of_nonneg_right (pow_nonneg one_half_pos.le _))
      stop_ne_top := fun _ ↦ WithTop.coe_ne_top }
    joins := fun _ _ ↦ ⟨trivial, rfl⟩ }
  have lengths (i : ℕ) : τ.duration i = (1 / 2 : ℝ) ^ i := by
    change s (i + 1) - s i = _
    rw [step, add_sub_cancel_left]
  have hsum := hasSum_geometric_two.congr_fun lengths
  refine ⟨τ, lengths, fun i ↦ (lengths i).symm ▸ pow_pos one_half_pos i, hsum,
    hsum.summable, ?_⟩
  rintro ⟨δ, hδ, hd⟩
  exact (τ.dwell_bounds hδ hd).2.2 hsum.summable

end TimeSet

/-- **Dwell time rules out Zeno executions.** In an infinite execution with durations at least
`δ > 0` from interval one onwards, the `k`-th jump (numbered from zero) occurs at least
`k * δ` after the start for `k ≥ 1`. Jump times diverge, the interval lengths have no finite sum,
and at most `⌊(T - start) / δ⌋ + 1` transitions occur by any `T` at or after the start.
The execution hypothesis identifies these junctions as actual transitions; only the time set
is needed for the estimates. -/
theorem Automaton.IsExecution.dwell_time {Q : Type*} {n : ℕ} {H : Automaton Q n}
    {tr : Trajectory Q n ⊤} (_hexec : H.IsExecution tr) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i ≥ 1, δ ≤ tr.time.duration i) :
    (∀ k : ℕ, 1 ≤ k → k * δ ≤ tr.time.jumpTime k - tr.time.startTime 0) ∧
      Tendsto tr.time.jumpTime atTop atTop ∧ ¬ tr.time.IsZeno ∧
      ∀ T ≥ tr.time.startTime 0, {k | tr.time.jumpTime k ≤ T}.encard ≤
        ↑(⌊(T - tr.time.startTime 0) / δ⌋₊ + 1) := by
  obtain ⟨hbound, ht, hz⟩ := tr.time.dwell_bounds hδ hd
  refine ⟨fun k _ ↦ hbound k, ht, hz, fun T hT ↦ ?_⟩
  rw [← Set.Nat.encard_range]
  apply Set.encard_mono
  intro k hk
  apply Nat.lt_succ_of_le
  rw [Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr hT) hδ.le), le_div_iff₀ hδ]
  exact (hbound k).trans (sub_le_sub_iff_right _ |>.mpr hk)

end ControlTheory.Hybrid
