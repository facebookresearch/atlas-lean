/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LeftInvariantMean
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Linarith

/-!
# The rank-two free group has no left-invariant mean

Words starting with either sign of the first generator give a two-set cover and a
three-set packing by left translates. These force incompatible bounds on the mean
of their indicator function.

## References

* Clara Löh, *Group Cohomology*, Universität Regensburg, July 30, 2019,
  [Example 2.1.15, pp. 73–74](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf#page=81).
  We use the mirror argument with initial letters and left multiplication.
* The generator-prepending step uses the same Mathlib reduction lemma as the finite-set
  argument in `MathlibExt/GroupTheory/AmenableGroup.lean`. The mean argument below does not
  use the Følner condition or a comparison between the two definitions.
-/

open BoundedContinuousFunction WithTopology

namespace MetaMathlibExt

private abbrev F := FreeGroup (Fin 2)
private abbrev a : F := FreeGroup.of 0
private abbrev b : F := FreeGroup.of 1

private def startsWithA (x : F) : Prop :=
  ∃ (sign : Bool) (w : List (Fin 2 × Bool)), x.toWord = (0, sign) :: w

private lemma startsWithA_a_mul {x : F} (hx : ¬ startsWithA x) : startsWithA (a * x) := by
  have hhead : x.toWord.head? ≠ some (0, false) := by
    intro h
    obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp h
    exact hx ⟨false, w, hw⟩
  refine ⟨true, x.toWord, ?_⟩
  change (FreeGroup.mk [(0, true)] * x).toWord = _
  simp [FreeGroup.toWord_mk_mul_eq, hhead]

private lemma toWord_b_mul {x : F} (hx : startsWithA x) :
    ∃ s w, (b * x).toWord = (1, true) :: (0, s) :: w := by
  obtain ⟨s, w, hw⟩ := hx
  refine ⟨s, w, ?_⟩
  change (FreeGroup.mk [(1, true)] * x).toWord = _
  simp [FreeGroup.toWord_mk_mul_eq, hw]

private lemma toWord_b_sq_mul {x : F} (hx : startsWithA x) :
    ∃ w, (b ^ 2 * x).toWord = (1, true) :: (1, true) :: w := by
  obtain ⟨s, w, hw⟩ := toWord_b_mul hx
  refine ⟨(0, s) :: w, ?_⟩
  rw [pow_two, mul_assoc]
  change (FreeGroup.mk [(1, true)] * (b * x)).toWord = _
  simp [FreeGroup.toWord_mk_mul_eq, hw]

-- Membership in the three left translates is detected by three incompatible prefixes.
private lemma translated_prefixes_disjoint (x : F) :
    (startsWithA x → ¬ startsWithA (b⁻¹ * x)) ∧
    (startsWithA x → ¬ startsWithA ((b ^ 2)⁻¹ * x)) ∧
    (startsWithA (b⁻¹ * x) → ¬ startsWithA ((b ^ 2)⁻¹ * x)) := by
  have hb (h : startsWithA (b⁻¹ * x)) : ∃ s w, x.toWord = (1, true) :: (0, s) :: w := by
    simpa only [mul_inv_cancel_left] using toWord_b_mul h
  have hb2 (h : startsWithA ((b ^ 2)⁻¹ * x)) : ∃ w, x.toWord = (1, true) :: (1, true) :: w := by
    simpa only [mul_inv_cancel_left] using toWord_b_sq_mul h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, w, hw⟩ h
    obtain ⟨_, _, hw'⟩ := hb h
    simp [hw] at hw'
  · rintro ⟨s, w, hw⟩ h
    obtain ⟨_, hw'⟩ := hb2 h
    simp [hw] at hw'
  · intro h h'
    obtain ⟨_, _, hw⟩ := hb h
    obtain ⟨_, hw'⟩ := hb2 h'
    simp [hw] at hw'

private lemma isClopen_startsWithA :
    IsClopen {x : WithDiscreteTopology F | startsWithA (ofTopology x)} :=
  ⟨isClosed_discrete _, isOpen_discrete _⟩

private noncomputable def indicatorA : WithDiscreteTopology F →ᵇ ℝ :=
  indicator {x | startsWithA (ofTopology x)} isClopen_startsWithA

open Classical in
private lemma indicatorA_apply (x : WithDiscreteTopology F) :
    indicatorA x = if startsWithA (ofTopology x) then 1 else 0 := by
  rw [indicatorA, BoundedContinuousFunction.indicator_apply]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

private def leftMul (g : F) : C(WithDiscreteTopology F, WithDiscreteTopology F) :=
  ⟨fun x ↦ toTopology _ (g * ofTopology x), continuous_of_discreteTopology⟩

private lemma indicator_cover : 1 ≤ indicatorA + indicatorA.compContinuous (leftMul a) := by
  classical
  intro x
  change (1 : ℝ) ≤ indicatorA x + indicatorA (toTopology _ (a * ofTopology x))
  simp only [indicatorA_apply]
  by_cases hx : startsWithA (ofTopology x)
  · by_cases ha : startsWithA (a * ofTopology x) <;> norm_num [hx, ha]
  · simp [hx, startsWithA_a_mul hx]

private lemma indicator_packing :
    indicatorA + indicatorA.compContinuous (leftMul b⁻¹) +
      indicatorA.compContinuous (leftMul (b ^ 2)⁻¹) ≤ 1 := by
  classical
  intro x
  change indicatorA x + indicatorA (toTopology _ (b⁻¹ * ofTopology x)) +
    indicatorA (toTopology _ ((b ^ 2)⁻¹ * ofTopology x)) ≤ (1 : ℝ)
  simp only [indicatorA_apply]
  obtain ⟨hAB, hAB2, hBB2⟩ := translated_prefixes_disjoint (ofTopology x)
  by_cases hx : startsWithA (ofTopology x)
  · simp [hx, hAB hx, hAB2 hx]
  by_cases hb : startsWithA (b⁻¹ * ofTopology x)
  · simp [hx, hb, hBB2 hb]
  · by_cases hb2 : startsWithA ((b ^ 2)⁻¹ * ofTopology x) <;> norm_num [hx, hb, hb2]

/-- **The free group of rank two admits no left-invariant mean.** The words starting with either
sign of the first generator, together with one left translate, cover the group. The same set and
two of its left translates are pairwise disjoint. An invariant mean would give the set mass both
at least one half and at most one third. This is the left-translate form of Löh, *Group Cohomology*,
Example 2.1.15 (2019, pp. 73–74). -/
public theorem not_nonempty_leftInvariantMean_freeGroup_rank_two :
    ¬ Nonempty (LeftInvariantMean (FreeGroup (Fin 2))) := by
  rintro ⟨M⟩
  have hinv (g : F) : M.toPositiveLinearMap (indicatorA.compContinuous (leftMul g)) =
      M.toPositiveLinearMap indicatorA := by
    simpa only [leftMul, inv_inv] using M.invariant g⁻¹ indicatorA
  have hcover := OrderHomClass.mono M.toPositiveLinearMap indicator_cover
  have hpacking := OrderHomClass.mono M.toPositiveLinearMap indicator_packing
  simp only [map_add, M.map_one, hinv] at hcover hpacking
  linarith

end MetaMathlibExt
