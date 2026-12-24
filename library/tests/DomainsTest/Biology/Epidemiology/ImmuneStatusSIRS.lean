/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ImmuneStatusSIRS
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tests for the immune-status-structured SIRS model

* non-vacuity of `Parameters.Assumptions`: an instance on `[0, 1]` with `g = 1`, the birth rate
  `b(N) = 2 N / (1 + N)` (so `d = 1`, `N* = 1`, `b'(1) = 1 / 2`) and the continuous boosting
  kernel `p(z, v) = 1 / (2 - v)`, for which a boost from `v` lands at `1` with probability
  `1 / (2 - v)` and below `1` with density `1 / (2 - v)`;
* the source's model (M2), where every boost restores maximal immunity (`p(1, v) = 1` and
  `p(z, v) = 0` for `z < 1`), satisfies `BoostingKernel`;
* the disease-free equilibrium `(N*, 0, 0)` of that instance, from `BirthRate.map_Nstar` and
  `isEquilibrium_diseaseFree`, and the values of `R₀` and `R̃₀`;
* the solution predicate constrains the state: `(2, 0, 0)` is not an equilibrium of that instance,
  as births and deaths do not balance at `N = 2`;
* `distDiseaseFree` at a concrete state, `IsNonneg` holding at one state and failing at another,
  and `IsStableDiseaseFree` and `IsGloballyAsymptoticallyStableDiseaseFree` used on the constant
  solution at the disease-free equilibrium.
-/

open MeasureTheory Set Filter Topology

namespace DomainsTest.Biology.Epidemiology.ImmuneStatusSIRS

open Domains.Biology.Epidemiology.ImmuneStatusSIRS

/-- A concrete instance of the parameters: `[zmin, zmax] = [0, 1]`, `β = 1 / 2`, `γ = d = 1`,
`dI = 0`, `b(N) = 2 N / (1 + N)`, `g = 1` and `p(z, v) = 1 / (2 - v)`. -/
noncomputable def P₀ : Parameters where
  zmin := 0
  zmax := 1
  β := 1 / 2
  γ := 1
  d := 1
  dI := 0
  b := fun N => 2 * N / (1 + N)
  g := fun _ => 1
  p := fun _ v => 1 / (2 - v)

theorem hasDerivAt_b₀ : HasDerivAt P₀.b (1 / 2) 1 := by
  have h1 : HasDerivAt (fun N : ℝ => 2 * N) 2 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun N : ℝ => 1 + N) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_add (1 : ℝ)
  convert h1.div h2 (by norm_num) using 1
  · funext N
    simp [P₀]
  · norm_num

theorem birthRate₀ : BirthRate P₀.b P₀.d 1 where
  contDiffOn := by
    change ContDiffOn ℝ 1 (fun N : ℝ => 2 * N / (1 + N)) (Ici 0)
    exact (contDiffOn_const.mul contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
      (fun x hx => by simp only [mem_Ici] at hx; positivity)
  nonneg N hN := by simp only [P₀]; positivity
  bounded := ⟨2, by norm_num, fun N hN => by
    simp only [P₀]
    rw [div_le_iff₀ (by positivity)]
    linarith⟩
  map_zero := by simp [P₀]
  Nstar_pos := one_pos
  lt_of_lt N hN hN1 := by
    simp only [P₀]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  lt_of_gt N hN := by
    simp only [P₀]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  deriv_lt := by rw [hasDerivAt_b₀.deriv]; norm_num [P₀]

theorem waningSpeed₀ : WaningSpeed P₀.g P₀.zmin P₀.zmax where
  contDiffOn := contDiffOn_const
  pos z _ := by norm_num [P₀]

theorem boostingKernel₀ : BoostingKernel P₀.p P₀.zmin P₀.zmax where
  nonneg z v hv hvz hz := by
    simp only [P₀] at *
    have : 0 < 2 - v := by linarith
    positivity
  le_one z v hv hvz hz := by
    simp only [P₀] at *
    rw [div_le_one (by linarith)]
    linarith
  continuousOn_density := by
    simp only [P₀]
    refine continuousOn_const.div (continuousOn_const.sub continuous_snd.continuousOn) ?_
    rintro x ⟨-, hx₁, hx₂⟩
    change (2 : ℝ) - x.2 ≠ 0
    linarith
  contDiffOn_toMax := by
    simp only [P₀]
    refine contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) ?_
    intro v hv
    simp only [mem_Icc] at hv
    linarith [hv.2]
  total v hv := by
    simp only [P₀, mem_Icc] at *
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : (2 : ℝ) - v ≠ 0 := by linarith [hv.2]
    field_simp
    ring

/-- **Non-vacuity of the assumptions.** `P₀` satisfies the assumptions of model (M1) with
`N* = 1`. -/
theorem assumptions₀ : P₀.Assumptions 1 where
  zmin_lt_zmax := by norm_num [P₀]
  β_nonneg := by norm_num [P₀]
  γ_pos := by norm_num [P₀]
  d_pos := by norm_num [P₀]
  dI_nonneg := by norm_num [P₀]
  birthRate := birthRate₀
  waningSpeed := waningSpeed₀
  boostingKernel := boostingKernel₀

/-- The boosting kernel of the source's model (M2) on `[0, 1]`: every boost restores the
maximal status `1`. -/
noncomputable def boostToMaxKernel : ℝ → ℝ → ℝ := fun z _ => if z = 1 then 1 else 0

/-- Model (M2)'s kernel satisfies `BoostingKernel` on `[0, 1]`. -/
theorem boostingKernel_boostToMaxKernel : BoostingKernel boostToMaxKernel 0 1 where
  nonneg z v _ _ _ := by unfold boostToMaxKernel; split_ifs <;> norm_num
  le_one z v _ _ _ := by unfold boostToMaxKernel; split_ifs <;> norm_num
  continuousOn_density := by
    refine (continuousOn_const (c := (0 : ℝ))).congr ?_
    rintro x ⟨-, -, hx⟩
    simp [Function.uncurry, boostToMaxKernel, ne_of_lt hx]
  contDiffOn_toMax := by
    have : boostToMaxKernel 1 = fun _ => 1 := by funext v; simp [boostToMaxKernel]
    rw [this]
    exact contDiffOn_const
  total v _ := by
    have hae : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ Set.uIoc v 1 → boostToMaxKernel z v = 0 := by
      have h1 : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ 1 := by
        rw [ae_iff]
        simp
      filter_upwards [h1] with z hz _
      simp [boostToMaxKernel, hz]
    rw [intervalIntegral.integral_congr_ae hae]
    simp [boostToMaxKernel]

/-- The disease-free equilibrium `(1, 0, 0)` of `P₀`. -/
theorem isEquilibrium_diseaseFree₀ : IsEquilibrium P₀ 1 0 0 :=
  isEquilibrium_diseaseFree P₀ one_pos birthRate₀.map_Nstar

example : R0 P₀ = 1 / 4 := by norm_num [R0, P₀]

example : tildeR0 P₀ = 1 / 4 := by norm_num [tildeR0, P₀]

example : R0 P₀ = tildeR0 P₀ := R0_eq_tildeR0_of_dI_eq_zero P₀ rfl

/-- `(2, 0, 0)` is not an equilibrium of `P₀`: with `r = 0` the test function `1` forces the
outflow to integrate to `0`, and then `S` would change at the rate `b(2) - 2 = -2 / 3`. -/
theorem not_isEquilibrium_two : ¬ IsEquilibrium P₀ 2 0 0 := by
  rintro ⟨Λ, h⟩
  have htot : totalPopulation P₀ 2 0 (0 : ℝ → ℝ) = 2 := by simp [totalPopulation]
  -- The test function `1`: the outflow integrates to `0` on `[0, 1]`.
  obtain ⟨-, himm⟩ := h.immune (fun _ => 1) contDiff_const 1 zero_le_one
  have hrate : ∀ s, immuneRate P₀ 2 0 (0 : ℝ → ℝ) (Λ s) (fun _ => 1) = -Λ s := by
    intro s
    simp [immuneRate, boundaryInflow, boostToMax, boostGain]
  simp only [hrate, intervalIntegral.integral_neg] at himm
  have hΛ : ∫ s in (0 : ℝ)..1, Λ s = 0 := by simpa using himm
  -- The equation for `S` at `t = 1`.
  obtain ⟨-, hS⟩ := h.susceptible 1 zero_le_one
  have hsrate : ∀ s, susceptibleRate P₀ 2 0 (0 : ℝ → ℝ) (Λ s) = -(2 / 3) + Λ s := by
    intro s
    simp only [susceptibleRate, htot]
    norm_num [P₀]
  simp only [hsrate] at hS
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (h.intervalIntegrable_outflow 1 zero_le_one), hΛ] at hS
  norm_num at hS

/-! ### The distance, the cone and the stability predicates -/

/-- `distDiseaseFree` from its definition: `|2 - 1| + |1 / 2| + ∫_0^1 3 dz = 9 / 2`. -/
example : distDiseaseFree P₀ 1 2 (1 / 2) (fun _ => 3) = 9 / 2 := by
  simp only [distDiseaseFree, P₀]
  rw [intervalIntegral.integral_const]
  norm_num

/-- The disease-free state is at distance `0` from itself. -/
example : distDiseaseFree P₀ 1 1 0 0 = 0 := distDiseaseFree_self P₀ 1

/-- `(1, 0, 0)` lies in the nonnegative cone. -/
theorem isNonneg_diseaseFree₀ : IsNonneg P₀ 1 0 0 :=
  ⟨zero_le_one, le_rfl, Filter.Eventually.of_forall fun _ => le_rfl⟩

/-- A negative immune density is outside the nonnegative cone: `[0, 1]` has positive length. -/
example : ¬ IsNonneg P₀ 1 0 (fun _ => -1) := by
  rintro ⟨-, -, h⟩
  have hfalse : ∀ᵐ _z ∂volume.restrict (Icc (0 : ℝ) 1), False := by
    filter_upwards [h] with z hz
    norm_num at hz
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero,
    Real.volume_Icc] at hfalse
  norm_num at hfalse

/-- Stability, through the quantifiers of `IsStableDiseaseFree`, applied to the constant solution at
the disease-free equilibrium of `P₀`: it stays within every `ε` of `(1, 0, 0)`. -/
theorem IsStableDiseaseFree.bound_diseaseFree₀ (h : IsStableDiseaseFree P₀ 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ t : ℝ, 0 ≤ t → distDiseaseFree P₀ 1 1 0 0 < ε := by
  obtain ⟨δ, hδ, hstab⟩ := h ε hε
  exact hstab _ _ _ isEquilibrium_diseaseFree₀ isNonneg_diseaseFree₀
    (by rw [distDiseaseFree_self]; exact hδ)

/-- The convergence clause of `IsGloballyAsymptoticallyStableDiseaseFree`, applied to the same
constant solution. -/
theorem IsGloballyAsymptoticallyStableDiseaseFree.tendsto_diseaseFree₀
    (h : IsGloballyAsymptoticallyStableDiseaseFree P₀ 1) :
    Tendsto (fun _ : ℝ => distDiseaseFree P₀ 1 1 0 0) atTop (𝓝 0) :=
  h.2 _ _ _ isEquilibrium_diseaseFree₀ isNonneg_diseaseFree₀

/-- The constant solution at the disease-free equilibrium meets the bound of
`IsStableDiseaseFree` for every `ε, δ > 0`, and the convergence clause of
`IsGloballyAsymptoticallyStableDiseaseFree`: its distance to `(1, 0, 0)` is `0` at all times. -/
example {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    distDiseaseFree P₀ 1 1 0 0 < δ ∧ (∀ t : ℝ, 0 ≤ t → distDiseaseFree P₀ 1 1 0 0 < ε) ∧
      Tendsto (fun _ : ℝ => distDiseaseFree P₀ 1 1 0 0) atTop (𝓝 0) := by
  simp only [distDiseaseFree_self]
  exact ⟨hδ, fun _ _ => hε, tendsto_const_nhds⟩

/-! ### General measure-valued boost law -/

namespace GeneralBoost

open Domains.Biology.Epidemiology.ImmuneStatusSIRS.GeneralBoostParameters

/-- The old mixed model, decomposed into the general law with `c₁ = 0`. -/
noncomputable def PGeneral : GeneralBoostParameters where
  toParameters := P₀
  cmax := fun v => 1 / (2 - v)
  c0 := fun v => (1 - v) / (2 - v)
  p0 := fun _ v => 1 / (1 - v)

/-- The mixed example satisfies the general boost-law assumptions. -/
theorem isBoostingLaw_general : PGeneral.IsBoostingLaw where
  cmax_nonneg v hv := by
    simp only [PGeneral, P₀, mem_Icc] at *
    have h : 0 < (2 : ℝ) - v := by linarith [hv.2]
    positivity
  c0_nonneg v hv := by
    simp only [PGeneral, P₀, mem_Icc] at *
    have hnum : 0 ≤ (1 : ℝ) - v := by linarith [hv.2]
    have hden : 0 < (2 : ℝ) - v := by linarith [hv.2]
    positivity
  sum_le_one v hv := by
    simp only [PGeneral, P₀, mem_Icc] at *
    have h : (2 : ℝ) - v ≠ 0 := by linarith [hv.2]
    calc
      1 / (2 - v) + (1 - v) / (2 - v) = 1 := by
        field_simp [h]
        ring
      _ ≤ 1 := le_rfl
  contDiffOn_cmax := by
    simp only [PGeneral, P₀]
    refine contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) ?_
    intro v hv
    simp only [mem_Icc] at hv
    linarith [hv.2]
  contDiffOn_c0 := by
    simp only [PGeneral, P₀]
    refine (contDiffOn_const.sub contDiffOn_id).div
      (contDiffOn_const.sub contDiffOn_id) ?_
    intro v hv
    simp only [mem_Icc] at hv
    linarith [hv.2]
  c0_at_max := by norm_num [PGeneral, P₀]
  p0_nonneg z v hv hvz hz := by
    simp only [PGeneral, P₀] at *
    have h : 0 < (1 : ℝ) - v := by linarith
    positivity
  p0_continuous v hv := by
    simp only [PGeneral]
    exact continuousOn_const
  p0_aestronglyMeasurable := by
    have hcont : ContinuousOn (Function.uncurry PGeneral.p0)
        {x : ℝ × ℝ | PGeneral.zmin ≤ x.2 ∧ x.2 < x.1 ∧ x.1 < PGeneral.zmax} := by
      simp only [PGeneral, P₀]
      refine continuousOn_const.div (continuousOn_const.sub continuous_snd.continuousOn) ?_
      rintro x ⟨hx₀, hx₁, hx₂⟩
      change (1 : ℝ) - x.2 ≠ 0
      linarith
    exact hcont.aestronglyMeasurable (by measurability)
  p0_integrable v hv := by
    simp only [PGeneral]
    exact intervalIntegrable_const
  p0_total v hv := by
    simp only [PGeneral, P₀, mem_Ico] at *
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have h : (1 : ℝ) - v ≠ 0 := by linarith [hv.2]
    field_simp

/-- The mixed example satisfies all assumptions of the general model. -/
theorem assumptions_general : PGeneral.Assumptions 1 where
  zmin_lt_zmax := by norm_num [PGeneral, P₀]
  β_nonneg := by norm_num [PGeneral, P₀]
  γ_pos := by norm_num [PGeneral, P₀]
  d_pos := by norm_num [PGeneral, P₀]
  dI_nonneg := by norm_num [PGeneral, P₀]
  birthRate := birthRate₀
  waningSpeed := waningSpeed₀
  boostingLaw := isBoostingLaw_general

/-- General parameters for the source's no-boost case. -/
noncomputable def PNoBoost : GeneralBoostParameters where
  toParameters := P₀
  cmax := fun _ => 0
  c0 := fun _ => 0
  p0 := PGeneral.p0

example (v : ℝ) : PNoBoost.c1 v = 1 := by
  simp [GeneralBoostParameters.c1, PNoBoost]

/-- In the no-boost case, the stay-put gain cancels the outgoing contact term pointwise. -/
example (r : ℝ → ℝ) (z : ℝ) :
    PNoBoost.boostGain r z + PNoBoost.c1 z * r z - r z = 0 := by
  simp [GeneralBoostParameters.boostGain, GeneralBoostParameters.c1, PNoBoost]

/-- General parameters for model (M2), where every boost restores maximal immunity. -/
noncomputable def PBoostToMax : GeneralBoostParameters where
  toParameters := P₀
  cmax := fun _ => 1
  c0 := fun _ => 0
  p0 := PGeneral.p0

example (v : ℝ) : PBoostToMax.cmax v = 1 ∧ PBoostToMax.c1 v = 0 := by
  simp [GeneralBoostParameters.c1, PBoostToMax]

end GeneralBoost

end DomainsTest.Biology.Epidemiology.ImmuneStatusSIRS
