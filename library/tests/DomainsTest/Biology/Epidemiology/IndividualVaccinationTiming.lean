/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.IndividualVaccinationCapacity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Boundary checks for the individual timing problem -/

public section

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal
open Domains.Biology.Epidemiology.IndividualVaccinationTiming

namespace DomainsTest.Biology.Epidemiology.IndividualVaccinationTiming

private noncomputable def risk : Risk where
  F t := (1 - Real.exp (-(t : ℝ))) / 2
  q := 1 / 2
  initial := by norm_num
  continuous := by fun_prop
  increasing := by
    intro x y h
    have hh : (x : ℝ) < y := h
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hh)]
  limit := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (NNReal.tendsto_coe_atTop.mpr (tendsto_id : Tendsto (fun x : ℝ≥0 ↦ x) atTop atTop))
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hh).div_const 2
  below_one := by norm_num

/-- Constant susceptible pool and unit capacity for a nondepleting bounded-law test. -/
def constantPool : CapacityInputs where
  u := 1
  positive := zero_lt_one
  S _ := 1
  continuous := continuous_const
  decreasing := antitone_const
  initial := zero_lt_one
  nonneg _ := zero_le_one
  diverges := by simp

-- In the same model, changing only the cost crosses the threshold in both directions.
example : cost risk 2 2 0 < cost risk 2 2 (Measure.dirac 0) := by
  apply never_unique risk (by norm_num) (by norm_num [risk]) (by simp [Admissible])
  exact Measure.dirac_ne_zero

example : cost risk 2 (1 / 2) (Measure.dirac 0) < cost risk 2 (1 / 2) 0 := by
  apply immediate_unique risk (by norm_num) (by norm_num [risk]) (by simp [Admissible])
  exact Ne.symm Measure.dirac_ne_zero

-- At exact equality, a strictly fractional atom is optimal, not a policy at a later time.
example : ∀ ν, Admissible ν → cost risk 2 1 ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 0) ≤ cost risk 2 1 ν := by
  have hm : Admissible ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 0) := by norm_num [Admissible]
  exact (unbounded_optima risk (by norm_num) hm).2
    (Or.inr (Or.inr ⟨by norm_num [risk], _, by norm_num, rfl⟩))

example : cost risk 2 1 0 < cost risk 2 1 (Measure.dirac 1) := by
  simp [cost, excess, risk]

example : ¬ BoundedLaw 1 (fun _ ↦ 1) (Measure.dirac 0) := by
  intro h
  simpa using h.2.1

-- At the bounded equality threshold the only minimizer is never, not an arbitrary mixture.
example (μ : Measure ℝ≥0) (hm : BoundedLaw 1 (fun _ ↦ 1) μ) :
    cost risk 2 1 μ = cost risk 2 1 0 ↔ μ = 0 :=
  bounded_tie_unique risk (by norm_num) (by norm_num [risk]) hm

-- At t = 0 a Dirac law jumps from zero to one, and mass larger than one is inadmissible.
example : scheduledBy (Measure.dirac 0) (-1) = 0 ∧ scheduledBy (Measure.dirac 0) 0 = 1 := by
  norm_num [scheduledBy, Measure.real]

example : ¬ Admissible ((2 : ℝ≥0∞) • Measure.dirac 0) := by
  rw [admissible_immediate_iff]; norm_num

-- A genuine bounded optimizer exists for strictly favorable costs for a constant susceptible pool.
example : ∃ θ : ℝ≥0, 0 < θ ∧ BoundedLaw 1 (fun _ ↦ 1) (stopped constantPool.toCapacity θ) ∧
    ∀ μ, BoundedLaw 1 (fun _ ↦ 1) μ →
      cost risk 2 (1 / 2) (stopped constantPool.toCapacity θ) ≤ cost risk 2 (1 / 2) μ := by
  obtain ⟨θ, hp, -, hb, hmin, -, -⟩ := bounded_optimum_from_pool risk constantPool
    (i := 2) (v := 1 / 2) (by norm_num) (by norm_num) (by norm_num [risk])
  exact ⟨θ, hp, hb, (hmin _ hb).2 rfl⟩

-- Test the integral construction itself at a finite depletion, not a supplied ODE solution.
private lemma cumulative_depleting {x : ℝ} (hx : x < 1) :
    cumulativeCapacity 1 (fun y ↦ max (1 - y) 0) x = -Real.log (1 - x) := by
  have hp {y : ℝ} (hy : y ∈ uIcc 0 x) : 0 < 1 - y :=
    sub_pos.mpr (hy.2.trans_lt (max_lt (by norm_num) hx))
  have hint : IntervalIntegrable (fun y : ℝ ↦ 1 / max (1 - y) 0) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (by fun_prop)
    exact fun y hy ↦ (lt_of_lt_of_le (hp hy) (le_max_left _ _)).ne'
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ -Real.log (1 - y))
    (f' := fun y ↦ 1 / max (1 - y) 0) (a := 0) (b := x) (fun y hy ↦ by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
        simpa using (hasDerivAt_id' y).const_sub (1 : ℝ)
      simpa [Pi.neg_def, neg_div, max_eq_left (hp hy).le] using (hsub.log (hp hy).ne').neg) hint
  simpa [cumulativeCapacity] using hi

private noncomputable def depletingPool : CapacityInputs where
  u := 1
  positive := zero_lt_one
  S t := max (1 - t) 0
  continuous := by fun_prop
  decreasing := fun _ _ h ↦ max_le_max_right 0 (sub_le_sub_left h 1)
  initial := by norm_num
  nonneg _ := le_max_right _ _
  diverges := by
    intro z hz
    have he : {x : ℝ | 0 < max (1 - x) 0} = Iio 1 := by
      ext x; simp [sub_pos]
    rw [he]
    have h1 : 1 ≤ z := by linarith [show 1 - z ≤ 0 from (le_max_left _ _).trans_eq hz]
    rcases h1.eq_or_lt with rfl | hz'
    · have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_, ?_⟩
        · have hc := ((continuous_const (y := (1 : ℝ))).sub continuous_id).continuousAt
            (x := (1 : ℝ))
          simpa [Pi.sub_def] using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact sub_pos.mpr hx
      apply (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (cumulative_depleting hx).symm
    · have hbot : 𝓝[Iio (1 : ℝ)] z = ⊥ := by
        apply (notMem_closure_iff_nhdsWithin_eq_bot).mp
        rw [closure_Iio]; exact not_le.mpr hz'
      simp [hbot]

-- Either endpoint order is possible, including equality with depletion. Test both the
-- total and the *left* limit, which rules out a spurious terminal atom.
example : (stopped depletingPool.toCapacity (1 / 2)).real univ < 1 :=
  ((stopped_endpoints depletingPool.toCapacity (1 / 2)).1
    (by norm_num [depletingPool, CapacityInputs.toCapacity])).2

example : Tendsto (scheduledBy (stopped depletingPool.toCapacity 1)) (𝓝[<] (1 : ℝ)) (𝓝 1) ∧
    (stopped depletingPool.toCapacity 1).real univ = 1 :=
  (stopped_endpoints depletingPool.toCapacity 1).2 1 le_rfl
    (by norm_num [depletingPool, CapacityInputs.toCapacity])

example : (stopped depletingPool.toCapacity 2).real univ = 1 :=
  ((stopped_endpoints depletingPool.toCapacity 2).2 1 (by norm_num)
    (by norm_num [depletingPool, CapacityInputs.toCapacity])).2

-- The constant-pool example really has a corner: at log 3 the left slope is 1/3 and
-- the right slope is zero. Thus the two notions of bounded admissibility differ here.
private noncomputable def switchTime : ℝ≥0 := ⟨Real.log 3, (Real.log_pos (by norm_num)).le⟩

private lemma constantPool_cdf {x : ℝ} (hx : 0 ≤ x) :
    scheduledBy (stopped constantPool.toCapacity switchTime) x =
      1 - Real.exp (-(min x (Real.log 3))) := by
  let t := x.toNNReal
  let p := profile constantPool.toCapacity switchTime
  have hcoe : (switchTime : ℝ) = Real.log 3 := rfl
  have hp (y : ℝ≥0) : p y = 1 - Real.exp (-min (y : ℝ) (Real.log 3)) := by
    change 1 - constantPool.toCapacity.survival (min (y : ℝ) switchTime) = _
    simp [constantPool, CapacityInputs.toCapacity, capacitySurvival, cumulativeCapacity, hcoe]
  have hz : p 0 = 0 := by
    rw [hp]; simp [min_eq_left (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le]
  have hb : Tendsto p atBot (𝓝 0) := by
    rw [atBot_eq_pure_of_isBot (isBot_bot : IsBot (0 : ℝ≥0)), ← hz]
    exact tendsto_pure_nhds p 0
  have hm := p.measure_Iic hb t
  rw [scheduledBy, ite_eq_left hx, Measure.real]
  change (p.measure (Iic t)).toReal = _
  rw [hm, sub_zero, ENNReal.toReal_ofReal]
  · rw [hp]; simp [t, Real.coe_toNNReal _ hx]
  · exact hz ▸ p.mono' (show (0 : ℝ≥0) ≤ t from bot_le)

private lemma switchTime_crossing : residual risk switchTime = (1 / 2 : ℝ) / 2 := by
  change (1 / 2 - (1 - Real.exp (-Real.log 3)) / 2) / (1 - (1 - Real.exp (-Real.log 3)) / 2) = _
  norm_num [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]

-- Every bounded minimizer is the same law at the explicit crossing, not merely no cheaper.
example (μ : Measure ℝ≥0) (hm : BoundedLaw 1 (fun _ ↦ 1) μ)
    (hmin : ∀ ν, BoundedLaw 1 (fun _ ↦ 1) ν → cost risk 2 (1 / 2) μ ≤ cost risk 2 (1 / 2) ν) :
    μ = stopped constantPool.toCapacity switchTime := by
  obtain ⟨θ, -, hroot, -, hclass, -, -⟩ := bounded_optimum_from_pool risk constantPool
    (i := 2) (v := 1 / 2) (by norm_num) (by norm_num) (by norm_num [risk])
  rw [(hroot switchTime).mp switchTime_crossing]
  exact (hclass μ hm).mp hmin

example : ¬ DifferentiableAt ℝ (scheduledBy (stopped constantPool.toCapacity switchTime))
    (Real.log 3) := by
  let f := scheduledBy (stopped constantPool.toCapacity switchTime)
  let a := Real.log 3
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hleft : HasDerivWithinAt f (1 / 3) (Iic a) a := by
    have hd := ((hasDerivAt_id' a).neg.exp.const_sub (1 : ℝ)).hasDerivWithinAt (s := Iic a)
    apply (show HasDerivWithinAt (fun y : ℝ ↦ 1 - Real.exp (-y)) (1 / 3) (Iic a) a by
      simpa [a, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)] using hd
      ).congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ha)] with y hy hy'
    exact (constantPool_cdf (le_of_lt hy')).trans (by rw [min_eq_left (show y ≤ a from hy)])
  have hright : HasDerivWithinAt f 0 (Ici a) a := by
    apply (hasDerivWithinAt_const a (Ici a) (1 - Real.exp (-a))).congr_of_mem _ le_rfl
    intro y hy
    exact (constantPool_cdf (ha.le.trans hy)).trans (by rw [min_eq_right (show a ≤ y from hy)])
  intro hf
  have hL := (hf.hasDerivAt.hasDerivWithinAt (s := Iic a)).derivWithin (uniqueDiffWithinAt_Iic a)
  have hR := (hf.hasDerivAt.hasDerivWithinAt (s := Ici a)).derivWithin (uniqueDiffWithinAt_Ici a)
  change derivWithin f _ a = _ at hL hR
  rw [hleft.derivWithin (uniqueDiffWithinAt_Iic a)] at hL
  rw [hright.derivWithin (uniqueDiffWithinAt_Ici a)] at hR
  linarith

end DomainsTest.Biology.Epidemiology.IndividualVaccinationTiming
