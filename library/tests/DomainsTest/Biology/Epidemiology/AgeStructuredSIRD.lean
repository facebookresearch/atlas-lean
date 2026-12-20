/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the age-class vaccination equations -/

open Domains.Biology.Epidemiology.AgeStructuredSIRD Set MeasureTheory

noncomputable section

private def studyModel (n : ℕ) : Parameters (n + 1) where
  classes := Nat.succ_pos n
  size _ := 4
  contact _ _ := 4
  transmission := 1
  recovery _ := 1
  mortality _ := 1
  efficacy _ := 1
  size_pos _ := by norm_num
  contact_nonneg _ _ := by norm_num
  transmission_mem := ⟨zero_lt_one, le_rfl⟩
  recovery_nonneg _ := zero_le_one
  mortality_nonneg _ := zero_le_one
  removal_pos _ := by norm_num
  efficacy_mem _ := ⟨zero_lt_one, le_rfl⟩

-- Either removal channel may vanish, even in different classes of the same model.
example : ∃ p : Parameters 2, p.recovery 0 = 0 ∧ p.mortality 1 = 0 ∧ ∀ k, p.removal k = 1 := by
  let p : Parameters 2 := { studyModel 1 with
    recovery := fun k => if k = 0 then 0 else 1
    mortality := fun k => if k = 0 then 1 else 0
    recovery_nonneg := fun k => by split <;> norm_num
    mortality_nonneg := fun k => by split <;> norm_num
    removal_pos := fun k => by split_ifs <;> norm_num }
  refine ⟨p, rfl, rfl, fun k => ?_⟩
  simp only [Parameters.removal, p]
  split_ifs <;> norm_num

private def growingState : State 1 := ((fun _ => 3, fun _ => 1), (0, 0))

private def strongGains : Gains 1 :=
  ⟨fun _ => 13, fun _ => 8, fun _ => by norm_num, fun _ => by norm_num⟩

-- The peak comparison applies with positive initial incidence and a constant input.
example : growingState ∈ (studyModel 0).box ∩ (studyModel 0).domain ∧
    1 ≤ growingState.1.2 0 ∧ (studyModel 0).size 0 * (studyModel 0).removal 0 <
      (studyModel 0).transmission * (studyModel 0).contact 0 0 * growingState.1.1 0 ∧
    (studyModel 0).slope growingState 0 = 1 ∧
    ∃ u : ℝ → Fin 1 → ℝ, (∀ t ≥ 0, 0 < u t 0) ∧ ∀ t ≥ 0, IntervalIntegrable u volume 0 t := by
  refine ⟨?_, ?_, ?_, ?_, fun _ _ => 1, fun _ _ => zero_lt_one, fun _ _ => intervalIntegrable_const⟩
  all_goals norm_num [Parameters.box, Parameters.domain, Parameters.slope, Parameters.force,
    Parameters.removal, growingState, studyModel]

-- The prescribed gains are feasible, and the controller actually vaccinates.
example : (studyModel 0).GainCondition strongGains ∧
    (studyModel 0).law strongGains growingState 0 = 19 / 3 := by
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  norm_num [Parameters.GainCondition, Parameters.law, Parameters.drift, Parameters.coefficient,
    Parameters.slope, Parameters.force, Parameters.removal, studyModel, growingState,
    strongGains, hu]

-- Both cutoffs are strictly exceeded at this regular state. No choice of positive ramp
-- slopes or cap can turn the rate 19/3 into zero.
example (cap : ℝ) : growingState ∈ (studyModel 0).box ∩ (studyModel 0).domain ∧
    ¬ (studyModel 0).IsSaturation strongGains (fun _ => 1) (fun _ => 1 / 2) cap 0 := by
  have hy : growingState ∈ (studyModel 0).box ∩ (studyModel 0).domain := by
    norm_num [Parameters.box, Parameters.domain, Parameters.force, studyModel, growingState]
  refine ⟨hy, ?_⟩
  rintro ⟨_, hcap, _, c, d, hcd, hθ⟩
  have h : 0 < (0 : State 1 → Fin 1 → ℝ) growingState 0 := by
    rw [hθ growingState hy.1 0]
    refine lt_of_lt_of_le (lt_min (lt_min hcap (lt_min (mul_pos (hcd 0).1 ?_)
      (mul_pos (hcd 0).2 ?_))) ?_) (le_max_right _ _)
    all_goals norm_num [Parameters.law, Parameters.drift, Parameters.coefficient,
      Parameters.slope, Parameters.force, Parameters.removal, studyModel, growingState, strongGains]
  exact (lt_irrefl (0 : ℝ)) h

-- For the same gains and cutoffs there really is a Lipschitz saturation. It reduces the
-- rate at the growing state to 1/2, and switches off at either cutoff.
example : ∃ θ : State 1 → Fin 1 → ℝ,
    (studyModel 0).IsSaturation strongGains (fun _ => 1) (fun _ => 1 / 2) 4 θ ∧
      θ growingState 0 = 1 / 2 := by
  let θ : State 1 → Fin 1 → ℝ := fun y k => max 0 (min (y.1.1 k - 1) (y.1.2 k - 1 / 2))
  refine ⟨θ, ⟨fun _ => by norm_num [studyModel], by norm_num, ⟨1, ?_⟩,
    fun _ => 1, fun _ => 1, fun _ => ⟨zero_lt_one, zero_lt_one⟩, ?_⟩, ?_⟩
  · have hsub (b : ℝ) : LipschitzWith 1 (fun t : ℝ => t - b) := by
      simp [lipschitzWith_iff_dist_le_mul, Real.dist_eq]
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => dist_pi_le_iff'.mpr fun k => ?_
    have ev : LipschitzWith 1 (fun v : Fin 1 → ℝ => v k) := LipschitzWith.eval k
    have hS : LipschitzWith 1 (fun z : State 1 => z.1.1 k - 1) := by
      simpa [Function.comp_def] using! (hsub 1).comp (ev.comp (LipschitzWith.prod_fst.comp
        (LipschitzWith.prod_fst (β := (Fin 1 → ℝ) × (Fin 1 → ℝ)))))
    have hI : LipschitzWith 1 (fun z : State 1 => z.1.2 k - 1 / 2) := by
      simpa [Function.comp_def] using! (hsub (1 / 2)).comp (ev.comp (LipschitzWith.prod_snd.comp
        (LipschitzWith.prod_fst (β := (Fin 1 → ℝ) × (Fin 1 → ℝ)))))
    simpa [θ] using ((hS.min hI).const_max 0).dist_le_mul x y
  · intro y hy k
    obtain ⟨hS, hI, hR, hD, hN⟩ := hy k
    change _ = (4 : ℝ) at hN
    have hf : (studyModel 0).force y.1.2 k = y.1.2 k := by
      obtain rfl : k = 0 := Fin.eq_zero k
      norm_num [Parameters.force, studyModel, Fin.sum_univ_succ]
    have hθ : 0 ≤ θ y k := le_max_left _ _
    have hle : θ y k ≤ y.1.2 k := max_le hI ((min_le_right _ _).trans (by linarith))
    have hb : θ y k ≤ 4 := by linarith
    dsimp only
    rw [hf, one_mul, one_mul, min_eq_left hle, min_eq_right hb]
    rcases hθ.eq_or_lt with h | h
    · rw [← h, neg_zero, max_eq_left (min_le_left _ _)]
    · obtain ⟨hs, hi⟩ := lt_min_iff.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
      have hsp : 0 < y.1.1 k := by linarith
      have hip : 0 < y.1.2 k := by linarith
      have hlaw : (studyModel 0).law strongGains y k =
          y.1.1 k + (4 - y.1.2 k) + 1 / y.1.1 k := by
        obtain rfl : k = 0 := Fin.eq_zero k
        norm_num [Parameters.law, Parameters.drift, Parameters.slope, Parameters.force,
          Parameters.removal, Parameters.coefficient, studyModel, strongGains, Fin.sum_univ_succ]
        field_simp
        ring
      have hraw : θ y k ≤ (studyModel 0).law strongGains y k := by
        rw [hlaw]
        have : 0 < 1 / y.1.1 k := one_div_pos.mpr hsp
        exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))
      rw [min_eq_left hraw, max_eq_right (neg_le_self hθ)]
  · norm_num [θ, growingState]

-- With diagonal mixing a zero off-diagonal contact is harmless. It is the absence of
-- infectious pressure in one class that takes a state out of the regularity domain.
example : ∃ p : Parameters 2, p.contact 0 1 = 0 ∧ p.contact 1 0 = 0 ∧
    ((fun _ => 3, fun _ => 1), (0, 0)) ∈ p.box ∩ p.domain ∧
    ((fun k => if k = 0 then 4 else 3, fun k => if k = 0 then 0 else 1), (0, 0)) ∉ p.domain := by
  let p : Parameters 2 := { studyModel 1 with
    contact := fun k j => if k = j then 4 else 0
    contact_nonneg := fun k j => by split <;> norm_num }
  refine ⟨p, rfl, rfl, ⟨?_, ?_⟩, ?_⟩
  · norm_num [Parameters.box, p, studyModel]
  · intro k
    have hk : k = 0 ∨ k = 1 := by decide +revert
    rcases hk with rfl | rfl <;> norm_num [Parameters.force, p, studyModel]
  · intro h
    exact (h 0).2 (by norm_num [Parameters.force, p, studyModel])

-- A positive slope in an initially uninfected class makes the derivative term indispensable.
example : ∃ x ∈ (studyModel 1).box ∩ (studyModel 1).domain,
    x.1.2 0 = 0 ∧ (studyModel 1).slope x 0 = 4 := by
  refine ⟨((fun k => if k = 0 then 4 else 3, fun k => if k = 0 then 0 else 1), (0, 0)),
    ⟨fun k => ?_, fun k => ?_⟩, rfl, ?_⟩
  all_goals norm_num [Parameters.slope, Parameters.force, Parameters.removal, studyModel,
    Fin.sum_univ_succ]
  all_goals split <;> norm_num

-- With all classes susceptible and no input the population is stationary, outside the domain.
example : ∃ y ∈ (studyModel 0).box, y ∉ (studyModel 0).domain ∧
    (studyModel 0).IsSolutionOn 0 (fun _ => y) (Ici 0) := by
  let y : State 1 := ((fun _ => 4, 0), (0, 0))
  refine ⟨y, ?_, ?_, fun t _ => ?_⟩
  · norm_num [Parameters.box, studyModel, y]
  · norm_num [Parameters.domain, Parameters.force, studyModel, y]
  · have hf : (studyModel 0).field y 0 = 0 := by
      ext <;> norm_num [Parameters.field, Parameters.slope, Parameters.force, studyModel, y]
    simp [hf, intervalIntegrable_const]

-- This regular closed loop exists on the entire half-line: S = 1, I = exp(-t), R = 0.
-- Its positive gains do not meet the stronger sign condition; the raw input is negative.
private def decayGains : Gains 1 :=
  ⟨fun _ => 1, fun _ => 2, fun _ => zero_lt_one, fun _ => by norm_num⟩

private def regularTrajectory (t : ℝ) : State 1 :=
  ((fun _ => 1, fun _ => Real.exp (-t)), (0, fun _ => 3 - Real.exp (-t)))

example : regularTrajectory 0 ∈ (studyModel 0).box ∧
    (∀ t ≥ 0, regularTrajectory t ∈ (studyModel 0).domain) ∧
    (studyModel 0).IsSolutionOn ((studyModel 0).law decayGains ∘ regularTrajectory)
      regularTrajectory (Ici 0) := by
  refine ⟨?_, ?_, fun t _ => ?_⟩
  · norm_num [Parameters.box, regularTrajectory, studyModel]
  · intro t _
    norm_num [Parameters.domain, Parameters.force, regularTrajectory, studyModel,
      Real.exp_ne_zero]
  · let v : ℝ → State 1 := fun s => ((0, fun _ => -Real.exp (-s)), (0, fun _ => Real.exp (-s)))
    have hf (s : ℝ) : (studyModel 0).field (regularTrajectory s)
        ((studyModel 0).law decayGains (regularTrajectory s)) = v s := by
      have hu (k : Fin 1) : (studyModel 0).law decayGains (regularTrajectory s) k =
          -Real.exp (-s) := by
        norm_num [Parameters.law, Parameters.drift, Parameters.slope, Parameters.force,
          Parameters.removal, Parameters.coefficient, decayGains, regularTrajectory, studyModel]
        field_simp
        ring
      ext <;> simp only [Parameters.field, hu] <;>
        norm_num [Parameters.slope, Parameters.force, Parameters.removal, studyModel,
          regularTrajectory, v]
      ring
    have hv : IntervalIntegrable v volume 0 t := by
      apply Continuous.intervalIntegrable
      unfold v
      fun_prop
    have hd (s : ℝ) : HasDerivAt regularTrajectory (v s) s := by
      have he : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id' s).neg.exp
      exact ((hasDerivAt_const s (fun _ : Fin 1 => (1 : ℝ))).prodMk
        (hasDerivAt_pi.mpr fun _ => he)).prodMk ((hasDerivAt_const s (0 : Fin 1 → ℝ)).prodMk
          (hasDerivAt_pi.mpr fun _ => by simpa using he.const_sub 3))
    simp only [Function.comp_apply, hf]
    exact ⟨hv, by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hv,
      add_sub_cancel]⟩
