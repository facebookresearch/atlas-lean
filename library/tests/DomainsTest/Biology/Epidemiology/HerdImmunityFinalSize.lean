/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.HerdImmunityFinalSize

/-!
# Tests for herd-immunity steady states and final-size-optimal social distancing

Direct checks, by unfolding the definitions, of `herdImmunity` (at `R̄ = 2`, `1/2` and `0`),
`stateSpace` (one failing clause per negative example), `controlSet` (positive examples inside the
bounds and at `Rmin`; for the factor `u = ℛ / R̄` of each negative example, one failing clause of
`U_{α,τs,τf}`), the three equilibrium sets, and the stability predicates `IsStableSet`,
`IsAttractiveSet` and `IsAsymptoticallyStableSet` on concrete sets. Values of
`SIRSingleSwitchIntervention.finalSusceptible` are computed through `finalSusceptible_eq_lambertW`
(at a disease-free state, at a state with `I > 0` and `R̄ ≠ 1`, and against the lower-branch root).
The test theorem `eventually_infected_lt_quarter` applies `isAttractiveSet_stableEquilibria`: from
`(1/4, 1/2)` with `R̄ = 2` the prevalence eventually drops below `1/4`; it serves the stability
examples. Instances of the main theorems include `mem_controlSet_iff`. A last section separates
eventual closeness from a single visit in `IsAttractiveSet` and adds examples at `R̄ = 4` and
`R̄ = 1/2`, an excluded control equal to `Rmin` outside the window, and a stable singleton that is
not asymptotically stable.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.HerdImmunityFinalSize

open Domains.Biology.Epidemiology.HerdImmunityFinalSize
open Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize (IsSolution)
open Domains.Biology.Epidemiology.SIRSingleSwitchIntervention (finalSusceptible)
open MetaMathlibExt Real Set Filter Metric

/-- `S* = 1/2` for `R̄ = 2`, by unfolding `herdImmunity`. -/
theorem herdImmunity_two : herdImmunity 2 = 1 / 2 := by
  rw [herdImmunity, min_eq_right (by norm_num)]
  norm_num

/-! ### `herdImmunity` -/

example : herdImmunity 2 ≠ 1 := by rw [herdImmunity_two]; norm_num

example : herdImmunity (1 / 2) = 1 := by
  rw [herdImmunity, min_eq_left (by norm_num)]

example : herdImmunity 0 = 0 := by simp [herdImmunity]

/-! ### `stateSpace` -/

example : ((1 : ℝ) / 2, (1 : ℝ) / 2) ∈ stateSpace := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

example : ((1 : ℝ) / 2, (3 : ℝ) / 4) ∉ stateSpace := by
  rintro ⟨-, -, h⟩
  norm_num at h

example : ((-1 : ℝ) / 4, (1 : ℝ) / 2) ∉ stateSpace := by
  rintro ⟨h, -, -⟩
  norm_num at h

example : ((1 : ℝ) / 2, (-1 : ℝ) / 4) ∉ stateSpace := by
  rintro ⟨-, h, -⟩
  norm_num at h

/-! ### `controlSet` -/

example : (fun t : ℝ => if t ∈ Icc (0 : ℝ) 1 then (3 : ℝ) / 2 else 2) ∈ controlSet 1 2 0 1 := by
  refine ⟨fun t => if t ∈ Icc (0 : ℝ) 1 then 3 / 4 else 1,
    ⟨measurable_const.ite measurableSet_Icc measurable_const, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · simp only [ht, ite_true]
    norm_num
  · simp only [ht, ite_false]
  · funext t
    change 2 * (if t ∈ Icc (0 : ℝ) 1 then (3 : ℝ) / 4 else 1) =
      if t ∈ Icc (0 : ℝ) 1 then (3 : ℝ) / 2 else 2
    split_ifs <;> norm_num

/-- The lower bound `Rmin` is admissible inside the window: there the factor is `u = α = 1/2`. -/
example : (fun t : ℝ => if t ∈ Icc (0 : ℝ) 1 then (1 : ℝ) else 2) ∈ controlSet 1 2 0 1 := by
  refine ⟨fun t => if t ∈ Icc (0 : ℝ) 1 then 1 / 2 else 1,
    ⟨measurable_const.ite measurableSet_Icc measurable_const, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · simp only [ht, ite_true]
    norm_num
  · simp only [ht, ite_false]
  · funext t
    change 2 * (if t ∈ Icc (0 : ℝ) 1 then (1 : ℝ) / 2 else 1) =
      if t ∈ Icc (0 : ℝ) 1 then (1 : ℝ) else 2
    split_ifs <;> norm_num

/-- Inside the window the control may not drop below `Rmin`: the factor `u(0) = 1/4` is below
`α = Rmin / R̄ = 1/2`. -/
example : (fun t : ℝ => if t ∈ Icc (0 : ℝ) 1 then (1 : ℝ) / 2 else 2) ∉ controlSet 1 2 0 1 := by
  rintro ⟨u, ⟨-, h, -⟩, hu⟩
  have h0 := congrFun hu 0
  have := (h 0 ⟨le_rfl, zero_le_one⟩).1
  simp only [left_mem_Icc, zero_le_one, ite_true] at h0
  linarith

/-- Inside the window the control may not exceed `Rmax`: the factor `u(0) = 5/4` exceeds `1`. -/
example : (fun t : ℝ => if t ∈ Icc (0 : ℝ) 1 then (5 : ℝ) / 2 else 2) ∉ controlSet 1 2 0 1 := by
  rintro ⟨u, ⟨-, h, -⟩, hu⟩
  have h0 := congrFun hu 0
  have := (h 0 ⟨le_rfl, zero_le_one⟩).2
  simp only [left_mem_Icc, zero_le_one, ite_true] at h0
  linarith

/-- Outside the window the control equals `Rmax`: the factor `u(2) = 3/2` is not `1`. -/
example : (fun t : ℝ => if t ∈ Icc (0 : ℝ) 1 then (3 : ℝ) / 2 else 3) ∉ controlSet 1 2 0 1 := by
  rintro ⟨u, ⟨-, -, h⟩, hu⟩
  have h2 := congrFun hu 2
  simp only [show u 2 = 1 from h 2 (by norm_num)] at h2
  norm_num [mem_Icc] at h2

/-! ### `finalSusceptible` -/

/-- At the disease-free state `(1/2, 0)` with `R̄ = 2`, `Φ = -W₀(-e⁻¹)/2 = 1/2`. -/
example : finalSusceptible 2 (1 / 2) 0 = 1 / 2 := by
  rw [finalSusceptible_eq_lambertW]
  rw [show -((2 : ℝ) * (1 / 2) * Real.exp (-(2 * (1 / 2 + 0)))) = -Real.exp (-1) by norm_num,
    lambertW_neg_exp_neg_one]
  norm_num

/-- With `R̄ = 2`, `S = 1/2` and `I = (log 2 - 1/2)/2 > 0`, the argument of `W₀` is
`(-1/2) e^{-1/2}`, so `Φ = 1/4`. -/
example : finalSusceptible 2 (1 / 2) ((Real.log 2 - 1 / 2) / 2) = 1 / 4 := by
  rw [finalSusceptible_eq_lambertW]
  have harg : -((2 : ℝ) * (1 / 2) * Real.exp (-(2 * (1 / 2 + (Real.log 2 - 1 / 2) / 2)))) =
      (-1 / 2) * Real.exp (-1 / 2) := by
    rw [show -((2 : ℝ) * (1 / 2 + (Real.log 2 - 1 / 2) / 2)) = -1 / 2 + -Real.log 2 by ring,
      Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]
    ring
  rw [harg, lambertW_mul_exp_self (by norm_num)]
  norm_num

/-- That state has `I > 0`. -/
example : 0 < (Real.log 2 - 1 / 2) / 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

/-- `Φ(1, 0) ≠ 1` for `R̄ = 2`: the root `1` of `x e^{-2x} = e^{-2}` is not the principal one. -/
example : finalSusceptible 2 1 0 ≠ 1 := by
  have key : ∀ w : ℝ, -1 ≤ w → -w / 2 ≠ 1 := fun w hw h => by
    rw [div_eq_iff two_ne_zero] at h
    linarith
  rw [finalSusceptible_eq_lambertW]
  exact key _ (neg_one_le_lambertW _)

/-- `Φ(1, 0) < 1/2` for `R̄ = 2`. -/
example : finalSusceptible 2 1 0 < 1 / 2 := by
  rw [finalSusceptible_eq_lambertW]
  have hlt : -Real.exp (-1) < -(2 * 1 * Real.exp (-(2 * (1 + 0)))) := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    have h2 : Real.exp (-1) = Real.exp 1 * Real.exp (-(2 * (1 + 0))) := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos (-(2 * (1 + 0) : ℝ))]
  have key : ∀ w : ℝ, -1 < w → -w / 2 < 1 / 2 := fun w hw => by
    rw [div_lt_div_iff_of_pos_right two_pos]
    linarith
  exact key _ (neg_one_lt_lambertW hlt)

/-! ### Equilibrium sets -/

example : ((1 : ℝ) / 2, (0 : ℝ)) ∈ diseaseFreeStates := by
  refine ⟨?_, ?_, rfl⟩ <;> norm_num

example : ((5 : ℝ) / 4, (0 : ℝ)) ∉ diseaseFreeStates := by
  rintro ⟨-, h, -⟩
  norm_num at h

example : ((1 : ℝ) / 2, (1 : ℝ) / 4) ∉ diseaseFreeStates := by
  rintro ⟨-, -, h⟩
  norm_num at h

example : ((-1 : ℝ) / 2, (0 : ℝ)) ∉ diseaseFreeStates := by
  rintro ⟨h, -, -⟩
  norm_num at h

example : ((1 : ℝ) / 4, (0 : ℝ)) ∈ stableEquilibria 2 := by
  refine ⟨by norm_num, ?_, rfl⟩
  rw [herdImmunity_two]
  norm_num

example : ((1 : ℝ) / 2, (0 : ℝ)) ∈ stableEquilibria 2 :=
  ⟨by norm_num, herdImmunity_two.ge, rfl⟩

example : ((3 : ℝ) / 4, (0 : ℝ)) ∉ stableEquilibria 2 := by
  rintro ⟨-, h, -⟩
  rw [herdImmunity_two] at h
  norm_num at h

example : ((1 : ℝ) / 4, (1 : ℝ) / 8) ∉ stableEquilibria 2 := by
  rintro ⟨-, -, h⟩
  norm_num at h

example : ((-1 : ℝ) / 4, (0 : ℝ)) ∉ stableEquilibria 2 := by
  rintro ⟨h, -, -⟩
  norm_num at h

/-- With `R̄ = 1/2`, `S* = 1`, so `(1, 0)` is a herd-immunity equilibrium. -/
example : ((1 : ℝ), (0 : ℝ)) ∈ stableEquilibria (1 / 2) := by
  refine ⟨zero_le_one, ?_, rfl⟩
  rw [herdImmunity, min_eq_left (by norm_num)]

example : ((3 : ℝ) / 4, (0 : ℝ)) ∈ unstableEquilibria 2 := by
  refine ⟨?_, by norm_num, rfl⟩
  rw [herdImmunity_two]
  norm_num

example : ((1 : ℝ), (0 : ℝ)) ∈ unstableEquilibria 2 := by
  refine ⟨?_, le_rfl, rfl⟩
  rw [herdImmunity_two]
  norm_num

example : ((5 : ℝ) / 4, (0 : ℝ)) ∉ unstableEquilibria 2 := by
  rintro ⟨-, h, -⟩
  norm_num at h

example : ((1 : ℝ) / 2, (0 : ℝ)) ∉ unstableEquilibria 2 := by
  rintro ⟨h, -, -⟩
  rw [herdImmunity_two] at h
  norm_num at h

example : ((3 : ℝ) / 4, (1 : ℝ) / 8) ∉ unstableEquilibria 2 := by
  rintro ⟨-, -, h⟩
  norm_num at h

/-! ### Stability predicates -/

example : IsStableSet 2 Set.univ := by
  intro ε hε
  exact ⟨1, one_pos, fun S I _ _ _ t _ =>
    mem_thickening_iff.2 ⟨(S t, I t), mem_univ _, by rw [dist_self]; exact hε⟩⟩

example : IsStableSet 2 ∅ := by
  intro ε hε
  refine ⟨1, one_pos, fun S I _ _ h0 => ?_⟩
  rw [thickening_empty] at h0
  exact absurd h0 (notMem_empty _)

/-- From `(1/4, 1/2)` with `R̄ = 2`, the prevalence eventually drops below `1/4`: the trajectory
approaches `𝒳_s^st` (`isAttractiveSet_stableEquilibria`), whose states have `I = 0`. -/
theorem eventually_infected_lt_quarter {S I : ℝ → ℝ} (h : IsSolution 1 1 (fun _ => 2) S I)
    (hS0 : S 0 = 1 / 4) (hI0 : I 0 = 1 / 2) : ∀ᶠ t in atTop, I t < 1 / 4 := by
  have hD : (S 0, I 0) ∈ stateSpace \ unstableEquilibria 2 := by
    rw [hS0, hI0]
    refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, fun hu => ?_⟩
    exact absurd hu.2.2 (by norm_num)
  refine (isAttractiveSet_stableEquilibria (by norm_num) S I h hD (1 / 4) (by norm_num)).mono
    fun t ht => ?_
  obtain ⟨e, he, hd⟩ := mem_thickening_iff.1 ht
  have h2 : dist (I t) e.2 ≤ dist (S t, I t) e := le_max_right _ _
  rw [he.2.2, Real.dist_eq, sub_zero] at h2
  linarith [le_abs_self (I t)]

/-- The singleton `{(1/4, 1/2)}` is not stable for `R̄ = 2`, by unfolding `IsStableSet`: the
prevalence of the trajectory from `(1/4, 1/2)` itself eventually drops below `1/4`. -/
theorem not_isStableSet_quarter_half : ¬ IsStableSet 2 {((1 : ℝ) / 4, (1 : ℝ) / 2)} := by
  intro hst
  obtain ⟨δ, hδ, H⟩ := hst (1 / 4) (by norm_num)
  obtain ⟨S, I, h, hS0, hI0⟩ := exists_isSolution 2 (S₀ := 1 / 4) (I₀ := 1 / 2)
    (by norm_num) (by norm_num)
  have h0 : (S 0, I 0) ∈ stateSpace := by
    rw [hS0, hI0]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have hδ0 : (S 0, I 0) ∈ thickening δ {((1 : ℝ) / 4, (1 : ℝ) / 2)} := by
    rw [thickening_singleton, mem_ball, hS0, hI0, dist_self]
    exact hδ
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_infected_lt_quarter h hS0 hI0)
  have hmem := H S I h h0 hδ0 (max T 0) (le_max_right _ _)
  rw [thickening_singleton, mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
    abs_lt] at hmem
  have := hT (max T 0) (le_max_left _ _)
  simp only at hmem
  linarith [(abs_lt.1 hmem.2).1]

example : IsAttractiveSet 2 ∅ ∅ := fun _ _ _ h0 => absurd h0 (notMem_empty _)

example : ¬ IsAttractiveSet 2 stateSpace ∅ := by
  intro hat
  have h0 : ((fun _ : ℝ => (0 : ℝ)) 0, (fun _ : ℝ => (0 : ℝ)) 0) ∈ stateSpace := by
    refine ⟨le_rfl, le_rfl, ?_⟩
    norm_num
  obtain ⟨t, ht⟩ := (hat _ _ (isSolution_const 2 0) h0 1 one_pos).exists
  rw [thickening_empty] at ht
  exact notMem_empty _ ht

example : IsAttractiveSet 2 {((1 : ℝ) / 8, (0 : ℝ))} {((1 : ℝ) / 8, (0 : ℝ))} := by
  intro S I h h0 ε hε
  rw [mem_singleton_iff, Prod.mk.injEq] at h0
  refine eventually_atTop.2 ⟨0, fun t ht => ?_⟩
  obtain ⟨hSt, hIt⟩ := eq_of_infected_zero h h0.2 ht
  rw [thickening_singleton, mem_ball, hSt, hIt, h0.1, dist_self]
  exact hε

example : ¬ IsAttractiveSet 2 stateSpace {((1 : ℝ) / 4, (0 : ℝ))} := by
  intro hat
  have h0 : ((fun _ : ℝ => (1 : ℝ) / 8) 0, (fun _ : ℝ => (0 : ℝ)) 0) ∈ stateSpace := by
    refine ⟨?_, le_rfl, ?_⟩ <;> norm_num
  obtain ⟨t, ht⟩ := (hat _ _ (isSolution_const 2 (1 / 8)) h0 (1 / 8) (by norm_num)).exists
  rw [thickening_singleton, mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at ht
  norm_num at ht

example : IsAsymptoticallyStableSet 2 stateSpace Set.univ := by
  refine ⟨fun ε hε => ⟨1, one_pos, fun S I _ _ _ t _ =>
    mem_thickening_iff.2 ⟨(S t, I t), mem_univ _, by rw [dist_self]; exact hε⟩⟩, ?_⟩
  intro S I _ _ ε hε
  exact Eventually.of_forall fun t =>
    mem_thickening_iff.2 ⟨(S t, I t), mem_univ _, by rw [dist_self]; exact hε⟩

example : ¬ IsAsymptoticallyStableSet 2 stateSpace {((1 : ℝ) / 4, (1 : ℝ) / 2)} :=
  fun h => not_isStableSet_quarter_half h.1

/-! ### Instances of the main theorems -/

example : (fun t : ℝ => if t ∈ Icc (0 : ℝ) 1 then (1 : ℝ) else 2) ∈ controlSet 1 2 0 1 :=
  (mem_controlSet_iff two_pos).2 ⟨measurable_const.ite measurableSet_Icc measurable_const,
    fun t ht => by simp only [ht, ite_true]; norm_num, fun t ht => by simp only [ht, ite_false]⟩

example : IsAsymptoticallyStableSet 2 (stateSpace \ unstableEquilibria 2)
    (stableEquilibria 2) :=
  isAsymptoticallyStableSet_stableEquilibria (by norm_num)

example : ¬ IsStableSet 2 {((3 : ℝ) / 4, (0 : ℝ))} :=
  not_isStableSet_singleton_of_mem_unstableEquilibria (by norm_num)
    ⟨by rw [herdImmunity_two]; norm_num, by norm_num, rfl⟩

example : IsStableSet 2 {((1 : ℝ) / 4, (0 : ℝ))} :=
  isStableSet_singleton (by norm_num) ⟨by norm_num, by rw [herdImmunity_two]; norm_num, rfl⟩

example : finalSusceptible 2 (1 / 4) (1 / 2) < 1 / 2 := by
  have h := finalSusceptible_lt_herdImmunity (R := 2) (S := 1 / 4) (I := 1 / 2) (by norm_num)
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num) (by norm_num)
  rwa [herdImmunity_two] at h

/-! ### Eventual closeness, other reproduction numbers and single failing clauses -/

/-- Attractivity asks for eventual closeness, not one visit: the trajectory from `(1/4, 1/2)`
starts on `{(1/4, 1/2)}`, but its prevalence eventually drops below `1/4`, so it eventually leaves
the `1/4`-neighbourhood of that point. -/
example : ¬ IsAttractiveSet 2 {((1 : ℝ) / 4, (1 : ℝ) / 2)} {((1 : ℝ) / 4, (1 : ℝ) / 2)} := by
  intro hat
  obtain ⟨S, I, h, hS0, hI0⟩ := exists_isSolution 2 (S₀ := 1 / 4) (I₀ := 1 / 2)
    (by norm_num) (by norm_num)
  have hD : (S 0, I 0) ∈ ({((1 : ℝ) / 4, (1 : ℝ) / 2)} : Set (ℝ × ℝ)) := by
    rw [hS0, hI0]
    exact mem_singleton _
  obtain ⟨t, hmem, hIt⟩ := ((hat S I h hD (1 / 4) (by norm_num)).and
    (eventually_infected_lt_quarter h hS0 hI0)).exists
  rw [thickening_singleton, mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq,
    Real.dist_eq] at hmem
  linarith [(abs_lt.1 hmem.2).1]

/-- `Φ` at `R̄ = 4`: `Φ(1/8, 0) = 1/8`, since `4 · 1/8 ≤ 1`. -/
example : finalSusceptible 4 (1 / 8) 0 = 1 / 8 := by
  rw [finalSusceptible_eq_lambertW]
  rw [show -((4 : ℝ) * (1 / 8) * Real.exp (-(4 * (1 / 8 + 0)))) =
      (-1 / 2) * Real.exp (-1 / 2) by ring_nf, lambertW_mul_exp_self (by norm_num)]
  norm_num

/-- With `R̄ = 1/2`, `S* = 1`, so `(1, 0)` is not beyond herd immunity. -/
example : ((1 : ℝ), (0 : ℝ)) ∉ unstableEquilibria (1 / 2) := by
  rintro ⟨h, -, -⟩
  rw [herdImmunity, min_eq_left (by norm_num)] at h
  exact lt_irrefl _ h

/-- Outside the window the control equals `Rmax`: even the admissible level `Rmin` is excluded
(the factor `u(2) = 1/2` is not `1`). -/
example : (fun t : ℝ => if t ∈ Icc (0 : ℝ) 1 then (3 : ℝ) / 2 else 1) ∉ controlSet 1 2 0 1 := by
  rintro ⟨u, ⟨-, -, h⟩, hu⟩
  have h2 := congrFun hu 2
  simp only [show u 2 = 1 from h 2 (by norm_num)] at h2
  norm_num [mem_Icc] at h2

/-- `{(1/4, 0)}` is stable (`isStableSet_singleton`) but does not attract `𝒳`, so it is not
asymptotically stable: a negative example that fails only the attractivity clause. -/
example : ¬ IsAsymptoticallyStableSet 2 stateSpace {((1 : ℝ) / 4, (0 : ℝ))} := by
  rintro ⟨-, hat⟩
  have h0 : ((fun _ : ℝ => (1 : ℝ) / 8) 0, (fun _ : ℝ => (0 : ℝ)) 0) ∈ stateSpace := by
    refine ⟨?_, le_rfl, ?_⟩ <;> norm_num
  obtain ⟨t, ht⟩ := (hat _ _ (isSolution_const 2 (1 / 8)) h0 (1 / 8) (by norm_num)).exists
  rw [thickening_singleton, mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at ht
  norm_num at ht

end DomainsTest.Biology.Epidemiology.HerdImmunityFinalSize
