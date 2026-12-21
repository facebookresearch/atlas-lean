/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeakedPareto
import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.NormNum

/-! Tests for weak Pareto optimality and for strategy-proof rules on the interval `[-1, 1]`. -/

namespace MathlibExtTest.GameTheory.SocialChoice.OrdinalSinglePeakedPareto

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked
open MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule

private abbrev Interval := Set.Icc (-1 : ℝ) 1

private def left : Interval := ⟨-1, by constructor <;> norm_num⟩
private def middle : Interval := ⟨0, by constructor <;> norm_num⟩
private def right : Interval := ⟨1, by constructor <;> norm_num⟩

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

-- Points of `[-1, 1]` ranked by their distance to `p`.
private def distancePreference (p : Interval) : OrdinalSinglePeaked (-1) 1 :=
  (distanceProfile p).toOrdinalSinglePeaked ()

private theorem distancePreference_peak (p : Interval) : (distancePreference p).peak = p :=
  rfl

private theorem distancePreference_lt {p x y : Interval} (h : |(y : ℝ) - p| < |(x : ℝ) - p|) :
    (distancePreference p).order.lt x y := by
  rw [distancePreference, SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos]
  change 0 < -|(y : ℝ) - p| - -|(x : ℝ) - p|
  linarith

-- Voter `0` reports the peak `0` and voter `1` the peak `1`.
private def splitProfile (i : Fin 2) : OrdinalSinglePeaked (-1) 1 :=
  if i = 0 then distancePreference middle else distancePreference right

private theorem splitProfile_zero : splitProfile 0 = distancePreference middle :=
  ite_eq_left rfl

private theorem splitProfile_one : splitProfile 1 = distancePreference right :=
  ite_eq_right (by decide)

-- The infimum and the supremum of the reported peaks are the smallest and the largest peak.
example : (⨅ i, ((splitProfile i).peak : ℝ)) = 0 ∧ (⨆ i, ((splitProfile i).peak : ℝ)) = 1 := by
  have h0 : ((splitProfile 0).peak : ℝ) = 0 := by
    rw [splitProfile_zero, distancePreference_peak]
    rfl
  have h1 : ((splitProfile 1).peak : ℝ) = 1 := by
    rw [splitProfile_one, distancePreference_peak]
    rfl
  have hlo := ciInf_le (Finite.bddBelow_range fun i => ((splitProfile i).peak : ℝ)) 0
  have hhi := le_ciSup (Finite.bddAbove_range fun i => ((splitProfile i).peak : ℝ)) 1
  rw [h0] at hlo
  rw [h1] at hhi
  constructor
  · refine le_antisymm hlo (le_ciInf (Fin.forall_fin_two.mpr ⟨h0.ge, ?_⟩))
    rw [h1]
    exact zero_le_one
  · refine le_antisymm (ciSup_le (Fin.forall_fin_two.mpr ⟨?_, h1.le⟩)) hhi
    rw [h0]
    exact zero_le_one

-- A rule that always chooses `-1` is not weakly Pareto optimal: when both peaks are `1`, both
-- voters strictly prefer `1`.
example : ¬ IsWeaklyParetoOptimal (V := Fin 2) (fun _ => left) := by
  intro h
  refine h (fun _ => distancePreference right) ⟨right, fun _ => distancePreference_lt ?_⟩
  norm_num [left, right]

-- Neither is a rule that always chooses `0`: when both peaks are `1`, the outcome lies below the
-- smallest reported peak.
example : ¬ IsParetoOptimal (V := Fin 2) (fun _ => middle) := by
  rw [isParetoOptimal_iff_iInf_peak_le_and_le_iSup_peak]
  intro h
  have hlo := (h fun _ => distancePreference right).1
  rw [ciInf_const, distancePreference_peak] at hlo
  norm_num [middle, right] at hlo

private def voterZeroPeak (P : Fin 2 → OrdinalSinglePeaked (-1) 1) : Interval := (P 0).peak

-- Voter `0`'s peak is weakly Pareto optimal: voter `0` strictly prefers it to every other point.
private theorem voterZeroPeak_isWeaklyParetoOptimal : IsWeaklyParetoOptimal voterZeroPeak := by
  rintro P ⟨y, hy⟩
  rcases eq_or_ne y (P 0).peak with rfl | hne
  · exact @lt_irrefl _ (P 0).order _ (hy 0)
  · exact @lt_asymm _ (P 0).order _ _ (hy 0) ((P 0).lt_peak hne)

example : IsParetoOptimal voterZeroPeak :=
  (isWeaklyParetoOptimal_iff_isParetoOptimal _).mp voterZeroPeak_isWeaklyParetoOptimal

private theorem le_peak (P : OrdinalSinglePeaked (-1) 1) (x : Interval) :
    P.order.le x P.peak := by
  rcases eq_or_ne x P.peak with rfl | h
  · exact P.order.le_refl _
  · exact @le_of_lt _ P.order _ _ (P.lt_peak h)

private theorem voterZeroPeak_isStrategyProof : IsStrategyProof voterZeroPeak := by
  apply (isStrategyProof_iff_weakly_prefers_truth _).mpr
  intro P i Q hEq
  by_cases hi : i = 0
  · subst i
    exact le_peak (P 0) (Q 0).peak
  · change (P i).order.le (Q 0).peak (P 0).peak
    rw [hEq 0 (Ne.symm hi)]
    exact (P i).order.le_refl _

-- `surjective_iff_isUnanimous_iff_isParetoOptimal` turns unanimity of a strategy-proof rule into
-- ontoness.
example : Function.Surjective voterZeroPeak :=
  ((surjective_iff_isUnanimous_iff_isParetoOptimal voterZeroPeak).1
    voterZeroPeak_isStrategyProof).1.mpr fun _ _ hp => hp 0

-- The harder direction: strategy-proofness turns ontoness into unanimity.
example : IsUnanimous voterZeroPeak :=
  voterZeroPeak_isStrategyProof.surjective_iff_isUnanimous.mp fun p =>
    ⟨fun _ => distancePreference p, rfl⟩

-- With no voters every rule is Pareto optimal but none is weakly Pareto optimal.
example (f : Rule Empty (-1) 1) : IsParetoOptimal f ∧ ¬ IsWeaklyParetoOptimal f :=
  ⟨fun _ ⟨_, _, i, _⟩ => i.elim, fun h => h (fun i => i.elim) ⟨f fun i => i.elim, fun i => i.elim⟩⟩

open Classical in
-- The common peak when the two peaks agree, and `-1` otherwise.
private noncomputable def agreeOrLeft (P : Fin 2 → OrdinalSinglePeaked (-1) 1) : Interval :=
  if (P 0).peak = (P 1).peak then (P 0).peak else left

private theorem agreeOrLeft_isUnanimous : IsUnanimous agreeOrLeft := by
  intro P p hp
  rw [agreeOrLeft, ite_eq_left (by rw [hp 0, hp 1]), hp 0]

-- At peaks `0` and `1` the rule chooses `-1`, which both voters like strictly less than `0`.
private theorem agreeOrLeft_not_isParetoOptimal : ¬ IsParetoOptimal agreeOrLeft := by
  have hpeaks : (splitProfile 0).peak ≠ (splitProfile 1).peak := by
    rw [splitProfile_zero, splitProfile_one, distancePreference_peak, distancePreference_peak]
    intro h
    have hval : (0 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at hval
  have hout : agreeOrLeft splitProfile = left := ite_eq_right hpeaks
  have hlt : ∀ i, (splitProfile i).order.lt left middle := by
    intro i
    by_cases hi : i = 0
    · rw [hi, splitProfile_zero]
      exact distancePreference_lt (by norm_num [left, middle])
    · rw [splitProfile, ite_eq_right hi]
      exact distancePreference_lt (by norm_num [left, middle, right])
  intro h
  refine h splitProfile ⟨middle, fun i => ?_, 0, ?_⟩
  · rw [hout]
    exact @le_of_lt _ (splitProfile i).order _ _ (hlt i)
  · rw [hout]
    exact hlt 0

-- `agreeOrLeft` is onto, as every unanimous rule is.
example : Function.Surjective agreeOrLeft :=
  agreeOrLeft_isUnanimous.surjective

-- So the unanimous rule `agreeOrLeft` is not strategy-proof.
example : ¬ IsStrategyProof agreeOrLeft := fun hf =>
  agreeOrLeft_not_isParetoOptimal (hf.isUnanimous_iff_isParetoOptimal.mp agreeOrLeft_isUnanimous)

end MathlibExtTest.GameTheory.SocialChoice.OrdinalSinglePeakedPareto
