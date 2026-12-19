/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.NormNum

/-! Regression tests for ordinal preferences and rules on the interval `[-1, 1]`. -/

namespace MathlibExtTest.GameTheory.SocialChoice.OrdinalSinglePeaked

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule

private abbrev Interval := Set.Icc (-1 : ℝ) 1

private def left : Interval := ⟨-1, by constructor <;> norm_num⟩
private def middle : Interval := ⟨0, by constructor <;> norm_num⟩
private def right : Interval := ⟨1, by constructor <;> norm_num⟩

private theorem right_ne_middle : right ≠ middle := by
  intro h
  have hval : (1 : ℝ) = 0 := congrArg Subtype.val h
  norm_num at hval

private def distanceProfile (p : Interval) : SinglePeakedProfile Unit Interval where
  utility := fun _ x => -|(x : ℝ) - p|
  peak := fun _ => p
  lt_of_lt_of_le_peak _ x y hxy hyp := by
    change (x : ℝ) < (y : ℝ) at hxy
    change (y : ℝ) ≤ (p : ℝ) at hyp
    rw [abs_sub_comm (x : ℝ), abs_sub_comm (y : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (hxy.le.trans hyp)), abs_of_nonneg (sub_nonneg.mpr hyp)]
    exact neg_lt_neg (sub_lt_sub_left hxy _)
  lt_of_peak_le_of_lt _ x y hpx hxy := by
    change (p : ℝ) ≤ (x : ℝ) at hpx
    change (x : ℝ) < (y : ℝ) at hxy
    rw [abs_of_nonneg (sub_nonneg.mpr (hpx.trans hxy.le)), abs_of_nonneg (sub_nonneg.mpr hpx)]
    exact neg_lt_neg (sub_lt_sub_right hxy _)

private def distancePreference (p : Interval) : OrdinalSinglePeaked (-1) 1 :=
  (distanceProfile p).toOrdinalSinglePeaked ()

-- The endpoints tie when the peak is at zero; neither ties with zero.
example : (distancePreference middle).order.le left right ∧
    (distancePreference middle).order.le right left := by
  rw [distancePreference, SinglePeakedProfile.toOrdinalSinglePeaked_le_iff_sub_nonneg,
    SinglePeakedProfile.toOrdinalSinglePeaked_le_iff_sub_nonneg]
  norm_num [distanceProfile, left, middle, right]

example : (distancePreference middle).order.lt left middle ∧
    (distancePreference middle).order.lt right middle := by
  rw [distancePreference, SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos,
    SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos]
  norm_num [distanceProfile, left, middle, right]

-- A tie between the left endpoint and a peak at zero is not allowed.
example : ¬ ∃ P : OrdinalSinglePeaked (-1) 1, P.peak = middle ∧ P.order.le middle left := by
  rintro ⟨P, hp, hflat⟩
  have h : left < middle := by
    change (-1 : ℝ) < 0
    norm_num
  have hs := P.lt_of_lt_of_le_peak h (by rw [hp])
  exact ((P.order.lt_iff_le_not_ge _ _).mp hs).2 hflat

private def peakRule (P : Unit → OrdinalSinglePeaked (-1) 1) : Interval := (P ()).peak

example : IsUnanimous peakRule := by
  apply (isUnanimous_iff_range_peak_subset _).mpr
  intro P p h
  exact Set.mem_singleton_iff.mp (h (Set.mem_range_self ()))

-- A client can use `lt_peak` to show that every voter weakly prefers their peak.
private theorem weakly_prefers_peak (P : OrdinalSinglePeaked (-1) 1) (x : Interval) :
    P.order.le x P.peak := by
  rcases eq_or_ne x P.peak with rfl | h
  · exact P.order.le_refl _
  · exact ((P.order.lt_iff_le_not_ge _ _).mp (P.lt_peak h)).1

example : IsStrategyProof peakRule := by
  apply (isStrategyProof_iff_weakly_prefers_truth _).mpr
  intro P i Q _
  cases i
  exact weakly_prefers_peak (P ()) (Q ()).peak

example : IsParetoOptimal peakRule := by
  apply (isParetoOptimal_iff_indifferent _).mpr
  intro P y _ i
  cases i
  rcases lt_trichotomy y (P ()).peak with h | rfl | h
  · exact ((P ()).order.lt_iff_le_not_ge _ _).mp ((P ()).lt_of_lt_of_le_peak h le_rfl) |>.1
  · exact (P ()).order.le_refl _
  · exact ((P ()).order.lt_iff_le_not_ge _ _).mp ((P ()).lt_of_peak_le_of_lt le_rfl h) |>.1

open Classical in
private noncomputable def reversedRule (P : Unit → OrdinalSinglePeaked (-1) 1) : Interval :=
  if (P ()).order.lt right middle then right else middle

-- Misreporting a right-end peak with true peak at zero improves the outcome.
example : ¬ IsStrategyProof reversedRule := by
  intro h
  let P : Unit → OrdinalSinglePeaked (-1) 1 := fun _ => distancePreference middle
  let Q : Unit → OrdinalSinglePeaked (-1) 1 := fun _ => distancePreference right
  have hoff : ∀ j : Unit, j ≠ () → P j = Q j := by
    intro j hj
    cases j
    exact (hj rfl).elim
  have htrue : (P ()).order.lt right middle := by
    change (distancePreference middle).order.lt right middle
    rw [distancePreference, SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos]
    norm_num [distanceProfile, middle, right]
  have hfalse : ¬ (Q ()).order.lt right middle := by
    change ¬ (distancePreference right).order.lt right middle
    rw [distancePreference, SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos]
    norm_num [distanceProfile, middle, right]
  have hP : reversedRule P = right := ite_eq_left htrue
  have hQ : reversedRule Q = middle := ite_eq_right hfalse
  have hle := (isStrategyProof_iff_weakly_prefers_truth _).mp h P () Q hoff
  rw [hP, hQ] at hle
  exact (((P ()).order.lt_iff_le_not_ge _ _).mp htrue).2 hle

private def splitProfile (i : Fin 2) : OrdinalSinglePeaked (-1) 1 :=
  if i = 0 then distancePreference middle else distancePreference right

private def voterZeroPeak (P : Fin 2 → OrdinalSinglePeaked (-1) 1) : Interval := (P 0).peak

-- For voter 0 the truthful outcome is best; for voter 1, agreement at voter 0 is essential.
example : IsStrategyProof voterZeroPeak := by
  apply (isStrategyProof_iff_weakly_prefers_truth _).mpr
  intro P i Q hEq
  by_cases hi : i = 0
  · subst i
    exact weakly_prefers_peak (P 0) (Q 0).peak
  · change (P i).order.le (Q 0).peak (P 0).peak
    rw [hEq 0 (Ne.symm hi)]
    exact (P i).order.le_refl _

private def jointReport (i : Fin 2) : OrdinalSinglePeaked (-1) 1 :=
  if i = 0 then distancePreference right else distancePreference left

-- Voter 1 moving their report from right to left has no effect on its own. If voter 0 also
-- changes their report from the middle to the right, voter 1 strictly prefers the new outcome.
example :
    voterZeroPeak (Function.update splitProfile 1 (distancePreference left)) =
        voterZeroPeak splitProfile ∧
      ¬ Set.EqOn splitProfile jointReport {1}ᶜ ∧
      (splitProfile 1).order.lt (voterZeroPeak splitProfile) (voterZeroPeak jointReport) := by
  have hbefore : voterZeroPeak splitProfile = middle := by
    rw [voterZeroPeak, splitProfile, ite_eq_left (rfl : (0 : Fin 2) = 0), distancePreference,
      SinglePeakedProfile.toOrdinalSinglePeaked_peak, distanceProfile]
  have hafter : voterZeroPeak jointReport = right := by
    rw [voterZeroPeak, jointReport, ite_eq_left (rfl : (0 : Fin 2) = 0), distancePreference,
      SinglePeakedProfile.toOrdinalSinglePeaked_peak, distanceProfile]
  refine ⟨?_, ?_, ?_⟩
  · simp only [voterZeroPeak, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  · intro h
    apply right_ne_middle
    rw [← hafter, ← hbefore]
    exact congrArg OrdinalSinglePeaked.peak (h (Set.mem_compl_singleton_iff.mpr (by decide))).symm
  · rw [hbefore, hafter, splitProfile, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      distancePreference, SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos]
    norm_num [distanceProfile, middle, right]

-- Only the second voter strictly prefers the right endpoint, but that suffices for a Pareto gain.
example : ¬ IsParetoOptimal (V := Fin 2) (fun _ => left) := by
  intro h
  have hweak : ∀ i : Fin 2, (splitProfile i).order.le left right := by
    intro i
    by_cases hi : i = 0
    · rw [splitProfile, ite_eq_left hi, distancePreference,
        SinglePeakedProfile.toOrdinalSinglePeaked_le_iff_sub_nonneg]
      norm_num [distanceProfile, left, middle, right]
    · rw [splitProfile, ite_eq_right hi, distancePreference,
        SinglePeakedProfile.toOrdinalSinglePeaked_le_iff_sub_nonneg]
      norm_num [distanceProfile, left, right]
  have hstrict : (splitProfile 1).order.lt left right := by
    rw [splitProfile, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), distancePreference,
      SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos]
    norm_num [distanceProfile, left, right]
  exact (((splitProfile 1).order.lt_iff_le_not_ge _ _).mp hstrict).2
    ((isParetoOptimal_iff_indifferent _).mp h splitProfile right hweak 1)

example (f : (Empty → OrdinalSinglePeaked (-1) 1) → Interval) :
    IsStrategyProof f ∧ IsParetoOptimal f := by
  refine ⟨(isStrategyProof_iff_weakly_prefers_truth _).mpr ?_,
    (isParetoOptimal_iff_indifferent _).mpr ?_⟩
  · intro _ i
    exact i.elim
  · intro _ _ _ i
    exact i.elim

example : ¬ IsUnanimous (V := Empty) (fun _ => right) := by
  intro h
  apply right_ne_middle
  apply (isUnanimous_iff_range_peak_subset _).mp h (fun i => i.elim) middle
  rintro _ ⟨i, _⟩
  exact i.elim

example : Nonempty (OrdinalSinglePeaked 0 0) := by
  let p : Set.Icc (0 : ℝ) 0 := ⟨0, le_rfl, le_rfl⟩
  refine ⟨⟨inferInstance, ⟨le_total⟩, p, ?_, ?_⟩⟩
  · intro x y h _
    exact h
  · intro x y _ h
    have hxy : x = y := Subtype.ext (Set.subsingleton_Icc_of_ge le_rfl x.property y.property)
    exact (h.ne hxy).elim

example : ¬ Nonempty (OrdinalSinglePeaked 1 0) := by
  rintro ⟨P⟩
  have h : (1 : ℝ) ≤ 0 := P.peak.property.1.trans P.peak.property.2
  norm_num at h

end MathlibExtTest.GameTheory.SocialChoice.OrdinalSinglePeaked
