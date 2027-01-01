/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.WeeklyBangBangVaccination
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import MathlibExt.Topology.ContinuousMap.ArzelaAscoliSequences
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import MathlibExt.Analysis.ODE.GronwallIntegral
import MathlibExt.Analysis.ODE.IntegralEquationComparison
import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Optimal vaccination with weekly supply constraints

The controlled integral equations have a unique nonnegative solution on the horizon.
A uniform susceptible lower bound gives existence of an optimal process, and positive
supply gives normality. For linear data with a reachable cost-bearing stage, the adjoint
inequalities give at most one capacity-to-zero switch in each week window, no later than
stock exhaustion.

Hypotheses & attribution: from a fixed initial state `(s₀, x₀, 0)` with `s₀ > 0` and `x₀ ≥ 0`, admissible model data (`M.IsAdmissible`) and an admissible control (`M.IsControl`) yield a unique nonnegative solution on the horizon; the bang-bang switch holds almost everywhere (full capacity a.e. before the switch and zero control a.e. afterward), and the one-switch theorem assumes a given normalized adjoint multiplier and strictly positive force of infection in every group throughout the horizon (following the maximum principle of Arutyunov, Karamzin, and Pereira; existence of a multiplier is assumed rather than derived here).
-/

public section

open MeasureTheory Set Filter
open scoped NNReal Topology
open MathlibExt.Biology.Epidemiology.WeeklyBangBangVaccination

namespace MathlibExt.Biology.Epidemiology.WeeklyBangBangVaccination

variable {K d : ℕ} {M : Model K d}
variable {u s : ℝ → Fin K → ℝ} {x : ℝ → Fin K → Fin d → ℝ} {V : ℝ → ℝ}

private theorem horizon_nonneg (M : Model K d) : 0 ≤ M.horizon := by
  unfold Model.horizon
  positivity

private theorem subinterval {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {T a b : ℝ}
    (hF : IntegrableOn F (Icc 0 T)) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable F volume a b := by
  have h0T := ha.1.trans ha.2
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le h0T).mpr hF
  exact h.mono_set (uIcc_of_le h0T ▸ uIcc_subset_Icc ha hb)

private theorem integral_solution_exists {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) (z₀ : E) {F : ℝ → E → E} (L : ℝ≥0)
    (hL : ∀ t ∈ Icc 0 T, LipschitzWith L (F t))
    (hF : ∀ y : ℝ → E, ContinuousOn y (Icc 0 T) →
      IntegrableOn (fun t => F t (y t)) (Icc 0 T)) :
    ∃ y : ℝ → E, ContinuousOn y (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, y t = z₀ + ∫ r in (0 : ℝ)..t, F r (y r) := by
  let c : ℝ := 2 * L + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let p := projIcc 0 T hT
  let y (g : C(Icc (0 : ℝ) T, E)) (t : ℝ) := Real.exp (c * t) • g (p t)
  have hy (g : C(Icc (0 : ℝ) T, E)) : Continuous (y g) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (g.continuous.comp (continuous_projIcc (a := 0) (b := T) (h := hT)))
  let J (g : C(Icc (0 : ℝ) T, E)) (t : ℝ) := ∫ r in (0 : ℝ)..t, F r (y g r)
  have hJ (g : C(Icc (0 : ℝ) T, E)) : ContinuousOn (J g) (Icc 0 T) := by
    have h := hF (y g) (hy g).continuousOn
    rw [← uIcc_of_le hT] at h ⊢
    exact intervalIntegral.continuousOn_primitive_interval h
  let P : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E) := fun g =>
    ⟨fun t => Real.exp (-c * (t : ℝ)) • (z₀ + J g t),
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
        (continuous_const.add (continuousOn_iff_continuous_domRestrict.mp (hJ g)))⟩
  have hP : ContractingWith (1 / 2 : ℝ≥0) P := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g j => ?_⟩
    apply (ContinuousMap.dist_le (by positivity : 0 ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist g j)).2
    intro t
    rw [dist_eq_norm]
    change ‖Real.exp (-c * (t : ℝ)) • (z₀ + J g t) -
      Real.exp (-c * (t : ℝ)) • (z₀ + J j t)‖ ≤ _
    have hsub : ∀ k, IntervalIntegrable (fun r => F r (y k r)) volume 0 t := fun k =>
      subinterval (hF _ (hy k).continuousOn) ⟨le_rfl, hT⟩ t.2
    have hI : ‖J g t - J j t‖ ≤
        ∫ r in (0 : ℝ)..(t : ℝ), (L : ℝ) * dist g j * Real.exp (c * r) := by
      change ‖(∫ r in (0 : ℝ)..(t : ℝ), F r (y g r)) -
        ∫ r in (0 : ℝ)..(t : ℝ), F r (y j r)‖ ≤ _
      rw [← intervalIntegral.integral_sub (hsub g) (hsub j)]
      apply intervalIntegral.norm_integral_le_of_norm_le t.2.1
      · refine Filter.Eventually.of_forall fun r hr => ?_
        have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans t.2.2⟩
        have h := (hL r hrT).dist_le_mul (y g r) (y j r)
        rw [dist_eq_norm, dist_eq_norm] at h
        change ‖F r (y g r) - F r (y j r)‖ ≤
          (L : ℝ) * ‖Real.exp (c * r) • g (p r) - Real.exp (c * r) • j (p r)‖ at h
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h
        have hgj := (ContinuousMap.dist_le (dist_nonneg : 0 ≤ dist g j)).mp le_rfl (p r)
        rw [dist_eq_norm] at hgj
        refine h.trans ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgj (Real.exp_pos _).le) L.coe_nonneg).trans_eq ?_)
        ring
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          ((L : ℝ) * dist g j)).intervalIntegrable _ _
    have hExp : (∫ r in (0 : ℝ)..(t : ℝ), Real.exp (c * r)) =
        c⁻¹ * (Real.exp (c * t) - 1) := by
      have hd (r : ℝ) : HasDerivAt (fun v => c⁻¹ * Real.exp (c * v))
          (Real.exp (c * r)) r := by
        have h := (((hasDerivAt_id r).const_mul c).exp.const_mul c⁻¹)
        simp only [id_eq, mul_one] at h
        simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, mul_comm (Real.exp _) c]
          using h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      simp [mul_sub]
    rw [intervalIntegral.integral_const_mul, hExp] at hI
    rw [← smul_sub, add_sub_add_left_eq_sub, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le).trans
    have hExp' : Real.exp (-c * (t : ℝ)) * Real.exp (c * t) = 1 := by
      rw [← Real.exp_add, show -c * (t : ℝ) + c * t = 0 by ring, Real.exp_zero]
    have hcoef : (L : ℝ) * c⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hc]
      dsimp [c]
      linarith
    have hLc : 0 ≤ (L : ℝ) * c⁻¹ := by positivity
    have hDrop : Real.exp (-c * (t : ℝ)) * (Real.exp (c * t) - 1) ≤ 1 := by
      rw [mul_sub, hExp', mul_one]
      linarith [Real.exp_pos (-c * (t : ℝ))]
    calc
      _ = ((L : ℝ) * c⁻¹) * dist g j *
          (Real.exp (-c * (t : ℝ)) * (Real.exp (c * t) - 1)) := by ring
      _ ≤ ((L : ℝ) * c⁻¹) * dist g j * 1 :=
        mul_le_mul_of_nonneg_left hDrop (mul_nonneg hLc dist_nonneg)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hcoef (dist_nonneg : 0 ≤ dist g j)
  let g := ContractingWith.fixedPoint P hP
  have hfixed : P g = g := ContractingWith.fixedPoint_isFixedPt hP
  refine ⟨y g, (hy g).continuousOn, fun t ht => ?_⟩
  have hrel := congrArg (fun k : C(Icc (0 : ℝ) T, E) => k (p t)) hfixed.symm
  change g (p t) = Real.exp (-c * (p t : ℝ)) • (z₀ + J g (p t)) at hrel
  have hpt : (p t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT ht)
  rw [hpt] at hrel
  have hmul : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
    rw [← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero]
  change Real.exp (c * t) • g (p t) = z₀ + J g t
  rw [hrel, smul_smul, hmul, one_smul]

private theorem integrableOn_control_mul {T : ℝ} {v y : ℝ → ℝ}
    (hv : Measurable v) (hy : ContinuousOn y (Icc 0 T))
    {C : ℝ} (hC : 0 ≤ C) (hvC : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ C) :
    IntegrableOn (fun t => v t * y t) (Icc 0 T) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (hv.aestronglyMeasurable.mul (hy.aestronglyMeasurable measurableSet_Icc)) (C * B) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  rw [norm_mul]
  exact mul_le_mul (hvC t ht) (hB t ht) (norm_nonneg _) hC

/-- Each initially positive susceptible fraction of a solution has a positive lower
bound on the entire horizon. -/
theorem Model.IsSolution.exists_susceptible_lowerBound
    (hM : M.IsAdmissible) (hu : M.IsControl u) (hy : M.IsSolution u s x V)
    (hs₀ : ∀ i, 0 < s 0 i) :
    ∃ l : Fin K → ℝ, (∀ i, 0 < l i) ∧ ∀ t ∈ Icc 0 M.horizon, ∀ i, l i ≤ s t i := by
  suffices ∀ i, ∃ l > 0, ∀ t ∈ Icc 0 M.horizon, l ≤ s t i by
    choose l hpos hle using this
    exact ⟨l, hpos, fun t ht i => hle i t ht⟩
  intro i
  obtain ⟨C, hC⟩ := hu.2.2
  have hsv := (continuous_apply i).comp_continuousOn hy.1
  have hfv := (hM.2.1 i).continuous.comp_continuousOn hy.2.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfv
  let A := max B 0 + max C 0
  have hA : 0 ≤ A := add_nonneg (le_max_right _ _) (le_max_right _ _)
  let a := fun t => M.f i (x t) + u t i
  have ha : ∀ t ∈ Icc 0 M.horizon, |a t| ≤ A := by
    intro t ht
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (hu.2.1 t i), ← Real.norm_eq_abs]
    exact add_le_add ((hB t ht).trans (le_max_left _ _)) ((hC t ht i).trans (le_max_left _ _))
  have hI : IntegrableOn (fun t => a t * s t i) (Icc 0 M.horizon) :=
    (hfv.mul hsv).integrableOn_Icc.add
      (integrableOn_control_mul ((measurable_pi_apply i).comp hu.1) hsv (le_max_right C 0)
        (fun t ht => by
          change ‖u t i‖ ≤ max C 0
          rw [Real.norm_of_nonneg (hu.2.1 t i)]
          exact (hC t ht i).trans (le_max_left _ _))) |>.congr_fun
      (fun _ _ => (add_mul _ _ _).symm) measurableSet_Icc
  have heq : ∀ t ∈ Icc 0 M.horizon, s t i = s 0 i - ∫ r in (0 : ℝ)..t, a r * s r i := by
    intro t ht
    simpa only [a, add_mul, mul_comm (M.f i _) ] using (hy.2.2.2 t ht).1 i
  have hnn (t : ℝ) (ht : t ∈ Icc 0 M.horizon) : 0 ≤ s t i := by
    apply MathlibExt.Analysis.ODE.nonneg_of_integral_eq (ι := Unit)
      (y := fun _ r => s r i) (f := fun _ r => -(a r * s r i)) (K := A) hA
      (fun _ => hsv) (fun _ => (hs₀ i).le) (fun _ => hI.neg) ?_ ?_ () ht
    · intro _ r hr
      rw [intervalIntegral.integral_neg, ← sub_eq_add_neg, ← heq r hr]
    · intro _ r hr hsr
      simp only [Finset.univ_unique, Finset.sum_singleton, max_eq_left (neg_nonneg.mpr hsr.le)]
      have hal := (abs_le.mp (ha r hr)).1
      nlinarith [mul_nonneg (show 0 ≤ a r + A by linarith) (neg_nonneg.mpr hsr.le)]
  refine ⟨s 0 i * Real.exp (-A * M.horizon), mul_pos (hs₀ i) (Real.exp_pos _), ?_⟩
  intro t ht
  have h := MathlibExt.Analysis.ODE.le_mul_exp_of_integral_eq (y := fun r => -s r i)
    (f := fun r => a r * s r i) hA hsv.neg hI
    (fun r hr => by rw [heq r hr]; ring)
    (fun r hr => by
      have hau := (abs_le.mp (ha r hr)).2
      simpa only [neg_mul_neg] using mul_le_mul_of_nonneg_right hau (hnn r hr)) ht
  have hExp : Real.exp (-A * M.horizon) ≤ Real.exp (-A * (t - 0)) :=
    Real.exp_le_exp.mpr (by
      rw [sub_zero]
      exact mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hA))
  exact (mul_le_mul_of_nonneg_left hExp (hs₀ i).le).trans (by linarith)

private abbrev Compartment (K d : ℕ) := Fin K × Option (Fin d)

private abbrev State (K d : ℕ) := Compartment K d → ℝ

private def pack (s : Fin K → ℝ) (x : Fin K → Fin d → ℝ) : State K d :=
  fun p => p.2.elim (s p.1) (x p.1)

private theorem continuousOn_pack {T : ℝ}
    (hs : ContinuousOn s (Icc 0 T)) (hx : ContinuousOn x (Icc 0 T)) :
    ContinuousOn (fun t => pack (s t) (x t)) (Icc 0 T) := by
  apply continuousOn_pi.mpr
  rintro ⟨i, _ | k⟩
  · exact (continuous_apply i).comp_continuousOn hs
  · exact (continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn hx)

private def drift (M : Model K d) (z : State K d) : State K d :=
  let x := fun i k => z (i, some k)
  let infection := fun i => z (i, none) * M.f i x
  pack (fun i => -infection i)
    (fun i k => infection i * (Pi.single M.first (1 : ℝ) : Fin d → ℝ) k + M.g (x i) k)

private def flowField (M : Model K d) (u : ℝ → Fin K → ℝ) (t : ℝ)
    (z : State K d) : State K d :=
  drift M z + pack (fun i => -(u t i * z (i, none))) 0

private theorem drift_smooth (hM : M.IsAdmissible) : ContDiff ℝ 2 (drift M) := by
  have hx : ContDiff ℝ 2 (fun (z : State K d) (i : Fin K) (k : Fin d) => z (i, some k)) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun k =>
      contDiff_pi.mp (contDiff_id : ContDiff ℝ 2 (id : State K d → State K d)) (i, some k)
  have hI (i : Fin K) : ContDiff ℝ 2
      (fun (z : State K d) => z (i, none) * M.f i (fun j k => z (j, some k))) :=
    (contDiff_pi.mp (contDiff_id : ContDiff ℝ 2 (id : State K d → State K d)) (i, none)).mul
      ((hM.2.1 i).comp hx)
  apply contDiff_pi.mpr
  rintro ⟨i, _ | k⟩
  · exact (hI i).neg
  · exact ((hI i).mul contDiff_const).add
      (contDiff_pi.mp (hM.2.2.2.1.comp (contDiff_pi.mp hx i)) k)

private theorem flow_integrable (hM : M.IsAdmissible) (hu : M.IsControl u)
    {y : ℝ → State K d} (hy : ContinuousOn y (Icc 0 M.horizon)) :
    IntegrableOn (fun t => flowField M u t (y t)) (Icc 0 M.horizon) := by
  obtain ⟨C, hC⟩ := hu.2.2
  apply integrable_pi_iff.mpr
  rintro ⟨i, _ | k⟩
  · exact (((continuous_apply (i, none)).comp
        (drift_smooth hM).continuous).comp_continuousOn hy).integrableOn_Icc.add
      (integrableOn_control_mul (v := fun t => u t i) ((measurable_pi_apply i).comp hu.1)
        ((continuous_apply (i, none)).comp_continuousOn hy) (le_max_right C 0)
        (fun t ht => by
          rw [Real.norm_of_nonneg (hu.2.1 t i)]
          exact (hC t ht i).trans (le_max_left _ _))).neg
  · change IntegrableOn (fun t => drift M (y t) (i, some k) + 0) (Icc 0 M.horizon)
    simp only [add_zero]
    exact (((continuous_apply (i, some k)).comp
      (drift_smooth hM).continuous).comp_continuousOn hy).integrableOn_Icc

private theorem flow_lipschitz (hM : M.IsAdmissible) (hu : M.IsControl u) (B : ℝ) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc 0 M.horizon,
      LipschitzOnWith L (flowField M u t) (Metric.closedBall 0 B) := by
  obtain ⟨L, hL⟩ := (drift_smooth hM).contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hu.2.2
  refine ⟨L + Real.toNNReal C, fun t ht => ?_⟩
  apply hL.add
  apply (LipschitzWith.of_dist_le_mul fun y z => ?_).lipschitzOnWith
  apply (dist_pi_le_iff (by positivity)).2
  rintro ⟨i, _ | k⟩
  · change dist (-(u t i * y (i, none))) (-(u t i * z (i, none))) ≤ _
    rw [dist_neg_neg, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (hu.2.1 t i)]
    exact mul_le_mul ((hC t ht i).trans (Real.le_coe_toNNReal _))
      (dist_le_pi_dist y z (i, none)) (abs_nonneg _) (Real.toNNReal C).coe_nonneg
  · change dist (0 : ℝ) 0 ≤ (Real.toNNReal C : ℝ) * dist y z
    rw [dist_self]
    exact mul_nonneg (Real.toNNReal C).coe_nonneg dist_nonneg

private theorem integral_apply_state {F : ℝ → State K d} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (p : Compartment K d) :
    (∫ t in a..b, F t) p = ∫ t in a..b, F t p :=
  (ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Compartment K d => ℝ) p) hF).symm

private theorem eqOn_of_flow_equations (hM : M.IsAdmissible) (hu : M.IsControl u)
    {y z : ℝ → State K d} (hy : ContinuousOn y (Icc 0 M.horizon))
    (hz : ContinuousOn z (Icc 0 M.horizon)) {z₀ : State K d}
    (hyint : ∀ t ∈ Icc 0 M.horizon, y t = z₀ + ∫ r in (0 : ℝ)..t, flowField M u r (y r))
    (hzint : ∀ t ∈ Icc 0 M.horizon, z t = z₀ + ∫ r in (0 : ℝ)..t, flowField M u r (z r)) :
    EqOn y z (Icc 0 M.horizon) := by
  obtain ⟨By, hBy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  obtain ⟨Bz, hBz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  obtain ⟨L, hL⟩ := flow_lipschitz hM hu (max By Bz)
  have h0 : 0 ∈ Icc 0 M.horizon := ⟨le_rfl, horizon_nonneg M⟩
  have hyF := flow_integrable hM hu hy
  have hzF := flow_integrable hM hu hz
  have hd : IntegrableOn (fun t => dist (y t) (z t)) (Icc 0 M.horizon) :=
    (continuous_dist.comp_continuousOn (hy.prodMk hz)).integrableOn_Icc
  have h := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral L.coe_nonneg hd
    (fun _ _ => dist_nonneg) (a := 0) ?_
  · intro t ht
    exact dist_le_zero.mp (by simpa using h t ht)
  · intro t ht
    rw [zero_add, ← intervalIntegral.integral_const_mul]
    nth_rw 1 [hyint t ht, hzint t ht]
    rw [dist_add_left, dist_eq_norm,
      ← intervalIntegral.integral_sub (subinterval hyF h0 ht) (subinterval hzF h0 ht)]
    apply intervalIntegral.norm_integral_le_of_norm_le ht.1
    · exact Filter.Eventually.of_forall fun r hr => by
        have hrT : r ∈ Icc 0 M.horizon := ⟨hr.1.le, hr.2.trans ht.2⟩
        rw [← dist_eq_norm]
        exact (hL r hrT).dist_le_mul (y r)
          (by simpa using (hBy r hrT).trans (le_max_left By Bz)) (z r)
          (by simpa using (hBz r hrT).trans (le_max_right By Bz))
    · exact subinterval (hd.const_mul L) h0 ht

private theorem init_flow_solution (hM : M.IsAdmissible) (hu : M.IsControl u)
    {s₀ : Fin K → ℝ} {x₀ : Fin K → Fin d → ℝ} (hs₀ : ∀ i, 0 < s₀ i)
    (hx₀ : ∀ i k, 0 ≤ x₀ i k) :
    ∃ y : ℝ → State K d, ContinuousOn y (Icc 0 M.horizon) ∧
      (∀ t ∈ Icc 0 M.horizon, y t = pack s₀ x₀ + ∫ r in (0 : ℝ)..t, flowField M u r (y r)) ∧
      ∀ t ∈ Icc 0 M.horizon, ∀ p, 0 ≤ y t p := by
  have hT := horizon_nonneg M
  have h0 : 0 ∈ Icc 0 M.horizon := ⟨le_rfl, hT⟩
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun i : Fin K => s₀ i + ∑ k, x₀ i k) (continuous_of_discreteTopology.continuousOn)
  let R := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  let clip : State K d → State K d := fun y p => min R (max 0 (y p))
  have hcl : LipschitzWith 1 clip := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).2
    intro p
    exact (((LipschitzWith.id.const_max 0).const_min R).dist_le_mul (y p) (z p)).trans
      (by simpa using dist_le_pi_dist y z p)
  have hclip (y : State K d) (p : Compartment K d) : 0 ≤ clip y p :=
    le_min hR (le_max_left _ _)
  have hclipR (y : State K d) : clip y ∈ Metric.closedBall (0 : State K d) R := by
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg hR).2 fun p => by
      rw [Real.norm_of_nonneg (hclip y p)]
      exact min_le_left _ _
  obtain ⟨L, hL⟩ := flow_lipschitz hM hu R
  let F := fun t y => flowField M u t (clip y)
  have hF (y : ℝ → State K d) (hy : ContinuousOn y (Icc 0 M.horizon)) :
      IntegrableOn (fun t => F t (y t)) (Icc 0 M.horizon) :=
    flow_integrable hM hu (hcl.continuous.comp_continuousOn hy)
  obtain ⟨y, hy, hEq⟩ := integral_solution_exists hT (pack s₀ x₀) L
    (F := F) (fun t ht => by
      refine LipschitzWith.of_dist_le_mul fun z v => ?_
      exact ((hL t ht).dist_le_mul (clip z) (hclipR z) (clip v) (hclipR v)).trans
        (mul_le_mul_of_nonneg_left (by simpa using hcl.dist_le_mul z v) L.coe_nonneg)) hF
  have hcoord (t : ℝ) (ht : t ∈ Icc 0 M.horizon) (p : Compartment K d) :
      y t p = pack s₀ x₀ p + ∫ r in (0 : ℝ)..t, F r (y r) p := by
    have h := congrFun (hEq t ht) p
    simpa only [Pi.add_apply, integral_apply_state (subinterval (hF y hy) h0 ht)] using h
  have hy0 : y 0 = pack s₀ x₀ := by simpa using hEq 0 h0
  have hypos (t : ℝ) (ht : t ∈ Icc 0 M.horizon) (p : Compartment K d) : 0 ≤ y t p := by
    have h := MathlibExt.Analysis.ODE.neg_integral_le_of_integral_eq
      (y := fun r => y r p) (f := fun r => F r (y r) p) (g := fun _ => 0)
      ((continuous_apply p).comp_continuousOn hy) (by
        rw [hy0]
        obtain ⟨i, _ | k⟩ := p
        exacts [(hs₀ i).le, hx₀ i k])
      (integrable_pi_iff.mp (hF y hy) p) integrableOn_zero (fun _ _ => le_rfl)
      (fun r hr => by rw [hy0]; exact hcoord r hr p) ?_ ht
    · simpa using h
    · intro r hr hneg
      have hz : clip (y r) p = 0 := by
        simp [clip, max_eq_left hneg.le, min_eq_right hR]
      obtain ⟨i, _ | k⟩ := p
      · change -0 ≤ -(clip (y r) (i, none) * _) + -(u r i * clip (y r) (i, none))
        simp [hz]
      · change -0 ≤ clip (y r) (i, none) * M.f i _ * _ + M.g _ k + 0
        rw [neg_zero, add_zero]
        refine add_nonneg (mul_nonneg (mul_nonneg (hclip _ _) (hM.2.2.1 _ _ ?_)) ?_)
          (hM.2.2.2.2.2.2.1 _ _ (fun l => hclip _ _) hz)
        · exact fun j l => hclip _ _
        · by_cases h : k = M.first <;> simp [h]
  have hmass (t : ℝ) (ht : t ∈ Icc 0 M.horizon) (i : Fin K) :
      y t (i, none) + ∑ k, y t (i, some k) ≤ s₀ i + ∑ k, x₀ i k := by
    have hF' (p : Compartment K d) : IntervalIntegrable (fun r => F r (y r) p) volume 0 t :=
      subinterval (integrable_pi_iff.mp (hF y hy) p) h0 ht
    simp_rw [hcoord t ht, pack, Option.elim_none, Option.elim_some, Finset.sum_add_distrib]
    rw [← intervalIntegral.integral_finsetSum (fun k _ => hF' (i, some k)),
      add_add_add_comm, ← intervalIntegral.integral_add (hF' (i, none))
        (subinterval (integrable_finsetSum _ (fun k _ =>
          integrable_pi_iff.mp (hF y hy) (i, some k))) h0 ht)]
    apply add_le_of_nonpos_right
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg ht.1
    intro r hr
    apply neg_nonneg.mpr
    let z := clip (y r)
    let f := z (i, none) * M.f i (fun j k => z (j, some k))
    change -f + -(u r i * z (i, none)) +
      ∑ k, (f * (Pi.single M.first (1 : ℝ) : Fin d → ℝ) k + M.g (fun l => z (i, some l)) k + 0) ≤ 0
    have hsingle : (∑ k, (Pi.single M.first (1 : ℝ) : Fin d → ℝ) k) = 1 := by
      simp [Pi.single_apply, Finset.sum_ite_eq']
    simp only [add_zero, Finset.sum_add_distrib, ← Finset.mul_sum, hsingle, mul_one,
      hM.2.2.2.2.2.1]
    linarith [mul_nonneg (hu.2.1 r i) (hclip (y r) (i, none))]
  have hclip_eq (t : ℝ) (ht : t ∈ Icc 0 M.horizon) : clip (y t) = y t := by
    funext p
    have hp := hypos t ht p
    have hm := hmass t ht p.1
    have hbound : s₀ p.1 + ∑ k, x₀ p.1 k ≤ R :=
      (le_abs_self _).trans ((hB _ (mem_univ _)).trans (le_max_left _ _))
    have hupper : y t p ≤ R := by
      obtain ⟨i, _ | k⟩ := p
      · exact (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hypos t ht (i, some j))).trans
          (hm.trans hbound)
      · exact (Finset.single_le_sum (fun j _ => hypos t ht (i, some j)) (Finset.mem_univ k)).trans
          ((le_add_of_nonneg_left (hypos t ht (i, none))).trans (hm.trans hbound))
    simp [clip, max_eq_right hp, min_eq_right hupper]
  refine ⟨y, hy, fun t ht => ?_, hypos⟩
  rw [hEq t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  exact congrArg (flowField M u r) (hclip_eq r ⟨hr.1, hr.2.trans ht.2⟩)

private theorem dose_integrable (hu : M.IsControl u)
    (hs : ContinuousOn s (Icc 0 M.horizon)) (i : Fin K) :
    IntegrableOn (fun t => u t i * M.n i * s t i) (Icc 0 M.horizon) := by
  obtain ⟨C, hC⟩ := hu.2.2
  have h : IntegrableOn (fun t => u t i * (M.n i * s t i)) (Icc 0 M.horizon) :=
    integrableOn_control_mul ((measurable_pi_apply i).comp hu.1)
      (continuousOn_const.mul ((continuous_apply i).comp_continuousOn hs))
      (le_max_right C 0) (fun t ht => by
        rw [Real.norm_of_nonneg (hu.2.1 t i)]
        exact (hC t ht i).trans (le_max_left _ _))
  simpa only [mul_assoc] using h

private theorem packed_solution (hM : M.IsAdmissible) (hu : M.IsControl u)
    (hy : M.IsSolution u s x V) (t : ℝ) (ht : t ∈ Icc 0 M.horizon) :
    pack (s t) (x t) = pack (s 0) (x 0) +
      ∫ r in (0 : ℝ)..t, flowField M u r (pack (s r) (x r)) := by
  have hF := flow_integrable hM hu (continuousOn_pack hy.1 hy.2.1)
  have h0 : 0 ∈ Icc 0 M.horizon := ⟨le_rfl, horizon_nonneg M⟩
  funext p
  rw [Pi.add_apply, integral_apply_state (subinterval hF h0 ht)]
  obtain ⟨i, _ | k⟩ := p
  · have hf (r : ℝ) : flowField M u r (pack (s r) (x r)) (i, none) =
        -(s r i * M.f i (x r) + u r i * s r i) := by
      change -(s r i * M.f i (x r)) + -(u r i * s r i) = _
      ring
    simp_rw [hf, intervalIntegral.integral_neg, ← sub_eq_add_neg]
    exact (hy.2.2.2 t ht).1 i
  · simpa only [pack, flowField, drift, Option.elim_some, Option.elim_none, Pi.add_apply,
      Pi.zero_apply, add_zero] using (hy.2.2.2 t ht).2.1 i k

/-- Each admissible control has a nonnegative trajectory. Any solution with the same data
agrees with it over the horizon, and the susceptible fractions are bounded away from zero.  (assuming admissible model data `M.IsAdmissible`, an admissible control `M.IsControl`, positive initial susceptible fractions `s₀ > 0`, and nonnegative initial states `x₀ ≥ 0`) -/
theorem Model.trajectory_exists_unique (M : Model K d) (hM : M.IsAdmissible)
    (s₀ : Fin K → ℝ) (x₀ : Fin K → Fin d → ℝ) (hs₀ : ∀ i, 0 < s₀ i) (hx₀ : ∀ i k, 0 ≤ x₀ i k)
    (u : ℝ → Fin K → ℝ) (hu : M.IsControl u) :
    (∃ s x V, M.IsSolution u s x V ∧ (∀ i, s 0 i = s₀ i) ∧ (∀ i k, x 0 i k = x₀ i k) ∧
      V 0 = 0) ∧
    ∀ s x V, M.IsSolution u s x V → (∀ i, s 0 i = s₀ i) → (∀ i k, x 0 i k = x₀ i k) →
      V 0 = 0 →
      (∀ t ∈ Icc 0 M.horizon, (∀ i, 0 ≤ s t i) ∧ (∀ i k, 0 ≤ x t i k) ∧ 0 ≤ V t) ∧
        (∃ l : Fin K → ℝ, (∀ i, 0 < l i) ∧ ∀ t ∈ Icc 0 M.horizon, ∀ i, l i ≤ s t i) ∧
        ∀ s' x' V', M.IsSolution u s' x' V' → (∀ i, s' 0 i = s₀ i) →
          (∀ i k, x' 0 i k = x₀ i k) → V' 0 = 0 →
          ∀ t ∈ Icc 0 M.horizon,
            (∀ i, s t i = s' t i) ∧ (∀ i k, x t i k = x' t i k) ∧ V t = V' t := by
  have hT := horizon_nonneg M
  have h0 : 0 ∈ Icc 0 M.horizon := ⟨le_rfl, hT⟩
  obtain ⟨y, hy, heq, hpos⟩ := init_flow_solution hM hu hs₀ hx₀
  let S := fun (t : ℝ) (i : Fin K) => y t (i, none)
  let X := fun (t : ℝ) (i : Fin K) (k : Fin d) => y t (i, some k)
  let P := fun t => ∑ i, u t i * M.n i * S t i
  let W := fun t => ∫ r in (0 : ℝ)..t, P r
  have hy0 : y 0 = pack s₀ x₀ := by simpa using heq 0 h0
  have hS₀ : ∀ i, S 0 i = s₀ i := fun i => congrFun hy0 (i, none)
  have hX₀ : ∀ i k, X 0 i k = x₀ i k := fun i k => congrFun hy0 (i, some k)
  have hW₀ : W 0 = 0 := intervalIntegral.integral_same
  have hS : ContinuousOn S (Icc 0 M.horizon) :=
    continuousOn_pi.mpr fun i => (continuous_apply (i, none)).comp_continuousOn hy
  have hX : ContinuousOn X (Icc 0 M.horizon) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun k =>
      (continuous_apply (i, some k)).comp_continuousOn hy
  have hP : IntegrableOn P (Icc 0 M.horizon) :=
    integrable_finsetSum _ (fun i _ => dose_integrable hu hS i)
  have hW : ContinuousOn W (Icc 0 M.horizon) := by
    rw [← uIcc_of_le hT] at hP ⊢
    exact intervalIntegral.continuousOn_primitive_interval hP
  have hF := flow_integrable hM hu hy
  have hsol : M.IsSolution u S X W := by
    refine ⟨hS, hX, hW, fun t ht => ⟨?_, ?_, by simp [W, P]⟩⟩
    · intro i
      have h := congrFun (heq t ht) (i, none)
      rw [Pi.add_apply, integral_apply_state (subinterval hF h0 ht)] at h
      have hf (r : ℝ) : flowField M u r (y r) (i, none) =
          -(S r i * M.f i (X r) + u r i * S r i) := by
        change -(S r i * M.f i (X r)) + -(u r i * S r i) = _
        ring
      simp_rw [hf, intervalIntegral.integral_neg, ← sub_eq_add_neg] at h
      simpa only [hS₀ i, S, X, pack, Option.elim_none] using h
    · intro i k
      have h := congrFun (heq t ht) (i, some k)
      rw [Pi.add_apply, integral_apply_state (subinterval hF h0 ht)] at h
      simpa only [hX₀ i k, S, X, pack, flowField, drift, Pi.add_apply, Option.elim_some,
        Pi.zero_apply, add_zero] using h
  refine ⟨⟨S, X, W, hsol, hS₀, hX₀, hW₀⟩, ?_⟩
  have compare : ∀ s x V, M.IsSolution u s x V → (∀ i, s 0 i = s₀ i) →
      (∀ i k, x 0 i k = x₀ i k) → V 0 = 0 → ∀ t ∈ Icc 0 M.horizon,
      (∀ i, s t i = S t i) ∧ (∀ i k, x t i k = X t i k) ∧ V t = W t := by
    intro s x V hs hsi hxi hVi
    have hi : pack (s 0) (x 0) = pack s₀ x₀ := by
      funext p
      obtain ⟨i, _ | k⟩ := p
      exacts [hsi i, hxi i k]
    have he := eqOn_of_flow_equations hM hu (continuousOn_pack hs.1 hs.2.1) hy
      (fun t ht => hi ▸ packed_solution hM hu hs t ht) heq
    have hS' : ∀ t ∈ Icc 0 M.horizon, ∀ i, s t i = S t i :=
      fun t ht i => congrFun (he ht) (i, none)
    intro t ht
    refine ⟨hS' t ht, (fun i k => congrFun (he ht) (i, some k)), ?_⟩
    rw [(hs.2.2.2 t ht).2.2, hVi, zero_add]
    change (∫ r in (0 : ℝ)..t, ∑ i, u r i * M.n i * s r i) = ∫ r in (0 : ℝ)..t, P r
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht.1] at hr
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun v => u r i * M.n i * v) (hS' r ⟨hr.1, hr.2.trans ht.2⟩ i)
  intro s x V hs hsi hxi hVi
  have h := compare s x V hs hsi hxi hVi
  refine ⟨fun t ht => ?_, hs.exists_susceptible_lowerBound hM hu (fun i => hsi i ▸ hs₀ i),
    fun s' x' V' hs' hsi' hxi' hVi' t ht => ?_⟩
  · obtain ⟨hS', hX', hV'⟩ := h t ht
    refine ⟨fun i => hS' i ▸ hpos t ht (i, none), fun i k => hX' i k ▸ hpos t ht (i, some k), ?_⟩
    rw [hV']
    exact intervalIntegral.integral_nonneg ht.1 fun r hr => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hu.2.1 r i) (hM.1 i).le)
        (hpos r ⟨hr.1, hr.2.trans ht.2⟩ (i, none))
  · obtain ⟨hS', hX', hV'⟩ := h t ht
    obtain ⟨hS'', hX'', hV''⟩ := compare s' x' V' hs' hsi' hxi' hVi' t ht
    exact ⟨fun i => (hS' i).trans (hS'' i).symm, fun i k => (hX' i k).trans (hX'' i k).symm,
      hV'.trans hV''.symm⟩

private theorem dose_nonneg {s₀ : Fin K → ℝ} {x₀ : Fin K → Fin d → ℝ}
    (hn : ∀ i, 0 < M.n i) (hp : M.IsProcess s₀ x₀ u s x V)
    {t : ℝ} (ht : t ∈ Icc 0 M.horizon) (i : Fin K) :
    0 ≤ u t i * M.n i * s t i := by
  rw [mul_right_comm]
  exact mul_nonneg (hp.2.2.2.2.2.1 t ht i).1 (hn i).le

private theorem dose_balance {s₀ : Fin K → ℝ} {x₀ : Fin K → Fin d → ℝ}
    (hp : M.IsProcess s₀ x₀ u s x V) {a b : ℝ}
    (ha : a ∈ Icc 0 M.horizon) (hb : b ∈ Icc 0 M.horizon) :
    V b - V a = ∫ t in a..b, ∑ i, u t i * M.n i * s t i := by
  have hF : IntegrableOn (fun t => ∑ i, u t i * M.n i * s t i) (Icc 0 M.horizon) :=
    integrable_finsetSum _ (fun i _ => dose_integrable hp.1 hp.2.1.1 i)
  have h0 : 0 ∈ Icc 0 M.horizon := ⟨le_rfl, horizon_nonneg M⟩
  have h := intervalIntegral.integral_interval_sub_left
    (subinterval hF h0 hb) (subinterval hF h0 ha)
  rw [(hp.2.1.2.2.2 b hb).2.2, (hp.2.1.2.2.2 a ha).2.2]
  linarith

private theorem vaccinated_monotone {s₀ : Fin K → ℝ} {x₀ : Fin K → Fin d → ℝ}
    (hn : ∀ i, 0 < M.n i) (hp : M.IsProcess s₀ x₀ u s x V) :
    MonotoneOn V (Icc 0 M.horizon) := by
  intro a ha b hb hab
  apply sub_nonneg.mp
  rw [dose_balance hp ha hb]
  exact intervalIntegral.integral_nonneg hab fun t ht =>
    Finset.sum_nonneg fun i _ => dose_nonneg hn hp ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ i

private theorem ae_control_zero_of_dose_eq {s₀ : Fin K → ℝ} {x₀ : Fin K → Fin d → ℝ}
    (hn : ∀ i, 0 < M.n i) (hp : M.IsProcess s₀ x₀ u s x V)
    (hs : ∀ t ∈ Icc 0 M.horizon, ∀ i, 0 < s t i)
    {a b : ℝ} (ha : a ∈ Icc 0 M.horizon) (hb : b ∈ Icc 0 M.horizon) (hab : a ≤ b)
    (hV : V a = V b) : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i, u t i = 0 := by
  have hsub : Icc a b ⊆ Icc 0 M.horizon := Icc_subset_Icc ha.1 hb.2
  have hF : IntegrableOn (fun t => ∑ i, u t i * M.n i * s t i) (Icc 0 M.horizon) :=
    integrable_finsetSum _ (fun i _ => dose_integrable hp.1 hp.2.1.1 i)
  have hzero : (∫ t in a..b, ∑ i, u t i * M.n i * s t i) = 0 := by
    rw [← dose_balance hp ha hb, hV, sub_self]
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ ∑ i, u t i * M.n i * s t i := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact Finset.sum_nonneg fun i _ => dose_nonneg hn hp (hsub (Ioc_subset_Icc_self ht)) i
  have heq := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab hnonneg
    (subinterval hF ha hb)).mp hzero
  have heq' : ∀ᵐ t ∂volume.restrict (Icc a b), ∑ i, u t i * M.n i * s t i = 0 :=
    ae_restrict_of_ae_eq_of_ae_restrict Ioc_ae_eq_Icc heq
  filter_upwards [heq', ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht htI i
  have h := Finset.single_le_sum (fun j _ => dose_nonneg hn hp (hsub htI) j)
    (Finset.mem_univ i)
  rw [ht] at h
  have hprod := le_antisymm h (dose_nonneg hn hp (hsub htI) i)
  have hun := (mul_eq_zero.mp hprod).resolve_right (hs t (hsub htI) i).ne'
  exact (mul_eq_zero.mp hun).resolve_right (hn i).ne'

/-- A strictly increasing susceptible adjoint gives a capacity-to-zero switch on a week
window, no later than the first exhaustion of the stock. -/
theorem Model.weekly_switch_of_strictMono
    (hM : M.IsAdmissible) {s₀ : Fin K → ℝ} {x₀ : Fin K → Fin d → ℝ}
    {lam₀ : ℝ} {ψs r r' : ℝ → Fin K → ℝ}
    {ψx : ℝ → Fin K → Fin d → ℝ} {ψV lam : ℝ → ℝ}
    (hp : M.IsProcess s₀ x₀ u s x V) (hm : M.IsMultiplier u s x V lam₀ ψs ψx ψV lam r r')
    (hs : ∀ t ∈ Icc 0 M.horizon, ∀ i, 0 < s t i)
    (i : Fin K) (w : ℕ) (hw : w < M.weeks)
    (hψ : StrictMonoOn (fun t => ψs t i) (M.weekWindow w)) :
    ∃ τ ∈ M.weekWindow w,
      (∀ᵐ t ∂volume.restrict (M.weekWindow w ∩ Iio τ), u t i * s t i = M.vmax i) ∧
      (∀ᵐ t ∂volume.restrict (M.weekWindow w ∩ Ici τ), u t i = 0) ∧
      ∀ t ∈ M.weekWindow w, V t = M.Dsmooth t → τ ≤ t := by
  have hVm := vaccinated_monotone hM.1 hp
  obtain ⟨hn, _, _, _, _, _, _, _, _, _, _, _, hε, hε', _, hsupply, _⟩ := hM
  obtain ⟨_, _, _, _, _, _, _, hr0, hr0', _, heq, _, _, _, _, _, _, hslack, hstat, hcomp, _⟩ := hm
  let a := 7 * (w : ℝ) + M.ε
  let b := 7 * ((w : ℝ) + 1) - M.ε
  change StrictMonoOn (fun t => ψs t i) (Icc a b) at hψ
  change ∃ τ ∈ Icc a b, _ ∧ _ ∧ _
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hbT : b ≤ M.horizon := by
    have h : (w : ℝ) + 1 ≤ M.weeks := by exact_mod_cast hw
    dsimp [b, Model.horizon]
    linarith
  have hsub : Icc a b ⊆ Icc 0 M.horizon := Icc_subset_Icc ha0 hbT
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  let D : ℝ := ∑ m ∈ Finset.range (w + 1), M.supply m
  have hD : ∀ t ∈ Icc a b, M.Dsmooth t = D := by
    intro t ht
    exact hsupply w hw t ⟨by dsimp [a] at ht; linarith [ht.1],
      by dsimp [b] at ht; linarith [ht.2]⟩
  have hbound : ∀ t ∈ Icc a b, V t ≤ D := fun t ht =>
    (hp.2.2.2.2.2.2 t (hsub ht)).trans_eq (hD t ht)
  let A := fun t => (ψV t - lam t) * M.n i - ψs t i
  have hdecrease {p q : ℝ} (hpI : p ∈ Icc a b) (hqI : q ∈ Icc a b)
      (hpq : p < q) (hq : V q < D) : A q < A p := by
    have hl : lam q = lam p := hslack p q (hsub hpI).1 hpq.le (hsub hqI).2
      (fun t ht => by
        have htI : t ∈ Icc a b := ⟨hpI.1.trans ht.1, ht.2.trans hqI.2⟩
        rw [hD t htI]
        exact (hVm (hsub htI) (hsub hqI) ht.2).trans_lt hq) q ⟨hpq.le, le_rfl⟩
    dsimp [A]
    rw [hl, (heq q (hsub hqI)).2.2, (heq p (hsub hpI)).2.2]
    linarith [hψ hpI hqI hpq]
  let S := insert a {t ∈ Icc a b | V t < D ∧ 0 < A t}
  have hSa : a ∈ S := mem_insert _ _
  have hSI : S ⊆ Icc a b := by
    intro t ht
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact ha
    · exact ht.1
  have hSbdd : BddAbove S := ⟨b, fun t ht => (hSI ht).2⟩
  let τ := sSup S
  have hτ : τ ∈ Icc a b := ⟨le_csSup hSbdd hSa, csSup_le ⟨a, hSa⟩ fun t ht => (hSI ht).2⟩
  have hplus {t : ℝ} (ht : t ∈ Icc a b) (htτ : t < τ) : 0 < A t := by
    obtain ⟨z, hz, htz⟩ := exists_lt_of_lt_csSup ⟨a, hSa⟩ htτ
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact (ht.1.not_gt htz).elim
    · exact hz.2.2.trans (hdecrease ht hz.1 htz hz.2.1)
  have hminus {t : ℝ} (ht : t ∈ Icc a b) (htτ : τ < t) (htV : V t < D) : A t < 0 := by
    let p := (τ + t) / 2
    have hpτ : τ < p := by dsimp [p]; linarith
    have hpt : p < t := by dsimp [p]; linarith
    have hpI : p ∈ Icc a b := ⟨hτ.1.trans hpτ.le, hpt.le.trans ht.2⟩
    have hpV := (hVm (hsub hpI) (hsub ht) hpt.le).trans_lt htV
    have hAp : A p ≤ 0 := le_of_not_gt fun h => hpτ.not_ge
      (le_csSup hSbdd (mem_insert_of_mem _ ⟨hpI, hpV, h⟩))
    exact (hdecrease hpI ht hpt htV).trans_le hAp
  have hexhaust : ∀ t ∈ Icc a b, V t = D → τ ≤ t := by
    intro t ht htd
    apply csSup_le ⟨a, hSa⟩
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact ht.1
    · exact le_of_not_gt fun h =>
        (hVm (hsub ht) (hsub hz.1) h.le).not_gt (hz.2.1.trans_eq htd.symm)
  have hoff : ∀ᵐ t ∂volume.restrict (Icc a b), V t = D → u t i = 0 := by
    let E := {t ∈ Icc a b | V t = D}
    by_cases hE : E.Nonempty
    · have hEc : IsClosed E :=
        (hp.2.1.2.2.1.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hEb : BddBelow E := ⟨a, fun _ ht => ht.1.1⟩
      have hσ : sInf E ∈ E := hEc.csInf_mem hE hEb
      have hVb : V b = D := le_antisymm (hbound b hb)
        (hσ.2 ▸ hVm (hsub hσ.1) (hsub hb) hσ.1.2)
      have hz := ae_control_zero_of_dose_eq hn hp hs (hsub hσ.1) (hsub hb) hσ.1.2
        (hσ.2.trans hVb.symm)
      have hz' := (ae_restrict_iff' (μ := volume) measurableSet_Icc).mp hz
      filter_upwards [ae_restrict_of_ae hz', ae_restrict_mem (μ := volume) measurableSet_Icc]
        with t htz ht htd
      exact htz ⟨csInf_le hEb ⟨ht, htd⟩, ht.2⟩ i
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht htd
      exact (hE ⟨t, ht, htd⟩).elim
  have hswitch : ∀ᵐ t ∂volume.restrict (Icc a b),
      (t < τ → u t i * s t i = M.vmax i) ∧ (τ ≤ t → u t i = 0) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hstat,
      ae_restrict_of_ae_restrict_of_subset hsub hcomp, hoff,
      ae_restrict_of_ae (volume.ae_ne τ), ae_restrict_mem (μ := volume) measurableSet_Icc]
      with t hst hc htoff hne ht
    have hspos := hs t (hsub ht) i
    have hstation : A t * s t i = r t i * s t i - r' t i := hst i
    constructor
    · intro htτ
      have hprod := mul_pos (hplus ht htτ) hspos
      have hr : r t i ≠ 0 := by
        intro h
        rw [h, zero_mul] at hstation
        linarith [hr0' t i]
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hc i).1).resolve_left hr)
    · intro hτt
      rcases lt_or_eq_of_le (hbound t ht) with hlt | he
      · have hprod := mul_neg_of_neg_of_pos (hminus ht (lt_of_le_of_ne hτt hne.symm) hlt) hspos
        have hr' : r' t i ≠ 0 := by
          intro h
          rw [h, sub_zero] at hstation
          linarith [mul_nonneg (hr0 t i) hspos.le]
        exact (mul_eq_zero.mp (hc i).2).resolve_left hr'
      · exact htoff he
  refine ⟨τ, hτ, ?_, ?_, fun t ht he => hexhaust t ht (he.trans (hD t ht))⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hswitch,
      ae_restrict_mem (μ := volume) (measurableSet_Icc.inter measurableSet_Iio)]
      with t ht htI using ht.1 htI.2
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hswitch,
      ae_restrict_mem (μ := volume) (measurableSet_Icc.inter measurableSet_Ici)]
      with t ht htI using ht.2 htI.2

/-- A switch from capacity to zero excludes a strictly interior vaccination flux almost
everywhere on any nonempty open subinterval of the week window. -/
theorem Model.no_singular_arc_of_weekly_switch
    (i : Fin K) (w : ℕ) (τ : ℝ)
    (hbefore : ∀ᵐ t ∂volume.restrict (M.weekWindow w ∩ Iio τ), u t i * s t i = M.vmax i)
    (hafter : ∀ᵐ t ∂volume.restrict (M.weekWindow w ∩ Ici τ), u t i = 0)
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ M.weekWindow w) :
    ¬∀ᵐ t ∂volume.restrict (Ioo a b), 0 < u t i * s t i ∧ u t i * s t i < M.vmax i := by
  have hmw : MeasurableSet (M.weekWindow w) := measurableSet_Icc
  have hl := (ae_restrict_iff' (hmw.inter measurableSet_Iio)).mp hbefore
  have hr := (ae_restrict_iff' (hmw.inter measurableSet_Ici)).mp hafter
  have hne : (ae (volume.restrict (Ioo a b))).NeBot := ae_restrict_neBot.mpr (by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab))
  intro h
  have hf : ∀ᵐ t ∂volume.restrict (Ioo a b), False := by
    filter_upwards [h, ae_restrict_mem (μ := volume) measurableSet_Ioo,
      ae_restrict_of_ae hl, ae_restrict_of_ae hr] with t ht htI htL htR
    rcases lt_or_ge t τ with htτ | hτt
    · exact ht.2.ne (htL ⟨hsub htI, htτ⟩)
    · rw [htR ⟨hsub htI, hτt⟩, zero_mul] at ht
      exact (lt_irrefl 0 ht.1)
  exact (Filter.Eventually.exists hf).elim fun _ hfalse => hfalse

private theorem derivative_of_primitive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {y F : ℝ → E} {c : E}
    (hF : ContinuousOn F (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, y t = c + ∫ r in (0 : ℝ)..t, F r)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt y (F t) (Icc 0 T) t := by
  let G := fun r => F (projIcc 0 T hT r)
  have hG : Continuous G :=
    (continuousOn_iff_continuous_domRestrict.mp hF).comp continuous_projIcc
  have he (r : ℝ) (hr : r ∈ Icc 0 T) : G r = F r := by
    change F (projIcc 0 T hT r) = F r
    rw [projIcc_of_mem (h := hT) hr]
  have hd := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := t)
    (hG.intervalIntegrable 0 t) hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  rw [he t ht] at hd
  have h (r : ℝ) (hr : r ∈ Icc 0 T) : y r = c + ∫ v in (0 : ℝ)..r, G v := by
    rw [heq r hr]
    congr 1
    exact intervalIntegral.integral_congr fun v hv =>
      (he v (uIcc_subset_Icc ⟨le_rfl, hT⟩ hr hv)).symm
  exact (hd.const_add c).hasDerivWithinAt.congr h (h t ht)

private def evalState (p : Compartment K d) : State K d →L[ℝ] ℝ :=
  ContinuousLinearMap.proj p

private noncomputable def adjointOp (M : Model K d) (s : ℝ → Fin K → ℝ)
    (x : ℝ → Fin K → Fin d → ℝ) (t : ℝ) (p : Compartment K d) : State K d →L[ℝ] ℝ :=
  let gap := fun j => evalState (j, none) - evalState (j, some M.first)
  match p.2 with
  | none => M.f p.1 (x t) • gap p.1
  | some k =>
    (∑ j, (s t j * fderiv ℝ (M.f j) (x t) (Pi.single p.1 (Pi.single k 1))) • gap j) -
      (∑ l, fderiv ℝ (fun y => M.g y l) (x t p.1) (Pi.single k 1) • evalState (p.1, some l))

private noncomputable def adjointCost (M : Model K d) (x : ℝ → Fin K → Fin d → ℝ)
    (lam₀ : ℝ) (t : ℝ) (p : Compartment K d) : ℝ :=
  p.2.elim 0 fun k => lam₀ * M.n p.1 * fderiv ℝ M.f₀ (x t p.1) (Pi.single k 1)

private theorem adjointOp_continuousOn (hM : M.IsAdmissible)
    (hs : ContinuousOn s (Icc 0 M.horizon)) (hx : ContinuousOn x (Icc 0 M.horizon)) :
    ContinuousOn (fun t p => adjointOp M s x t p) (Icc 0 M.horizon) := by
  apply continuousOn_pi.mpr
  rintro ⟨i, _ | k⟩
  · exact ((hM.2.1 i).continuous.comp_continuousOn hx).smul continuousOn_const
  · apply ContinuousOn.sub
    · apply continuousOn_finsetSum
      intro j _
      refine (((continuous_apply j).comp_continuousOn hs).mul ?_).smul continuousOn_const
      exact (((hM.2.1 j).continuous_fderiv (by norm_num)).comp_continuousOn hx).clm_apply
        continuousOn_const
    · apply continuousOn_finsetSum
      intro l _
      have hg : ContDiff ℝ 2 (fun y => M.g y l) :=
        contDiff_pi.mp (show ContDiff ℝ 2 M.g from hM.2.2.2.1) l
      exact (((hg.continuous_fderiv (by norm_num)).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hx)).clm_apply continuousOn_const).smul
        continuousOn_const

private theorem adjointCost_continuousOn (hM : M.IsAdmissible)
    (hx : ContinuousOn x (Icc 0 M.horizon)) (lam₀ : ℝ) :
    ContinuousOn (adjointCost M x lam₀) (Icc 0 M.horizon) := by
  apply continuousOn_pi.mpr
  rintro ⟨i, _ | k⟩
  · exact continuousOn_const
  · exact (((hM.2.2.2.2.2.2.2.1.continuous_fderiv (by norm_num)).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hx)).clm_apply continuousOn_const).const_mul _

private theorem adjoint_equation
    {lam₀ : ℝ} {ψs r r' : ℝ → Fin K → ℝ}
    {ψx : ℝ → Fin K → Fin d → ℝ} {ψV lam : ℝ → ℝ}
    (hM : M.IsAdmissible) (hy : M.IsSolution u s x V)
    (hm : M.IsMultiplier u s x V lam₀ ψs ψx ψV lam r r')
    (hs : ∀ t ∈ Icc 0 M.horizon, ∀ i, 0 < s t i) :
    let z := fun t => pack (ψs t) (ψx t)
    let F := fun t p => adjointOp M s x t p (z t) + adjointCost M x lam₀ t p
    (∀ t ∈ Icc 0 M.horizon, z t = z 0 + ∫ r in (0 : ℝ)..t, F r) ∧
      ContinuousOn F (Icc 0 M.horizon) := by
  let z := fun t => pack (ψs t) (ψx t)
  let F := fun t p => adjointOp M s x t p (z t) + adjointCost M x lam₀ t p
  have hz := continuousOn_pack hm.2.1 hm.2.2.1
  have hcost := adjointCost_continuousOn hM hy.2.1 lam₀
  have hop := adjointOp_continuousOn hM hy.1 hy.2.1
  have hF : ContinuousOn F (Icc 0 M.horizon) := by
    apply continuousOn_pi.mpr
    intro p
    exact (((continuous_apply p).comp_continuousOn hop).clm_apply hz).add
      ((continuous_apply p).comp_continuousOn hcost)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, heq, _, _, _, _, _, _, _, hstat, hcomp, _⟩ := hm
  refine ⟨fun t ht => ?_, hF⟩
  have h0 : 0 ∈ Icc 0 M.horizon := ⟨le_rfl, horizon_nonneg M⟩
  funext p
  rw [Pi.add_apply, integral_apply_state (subinterval hF.integrableOn_Icc h0 ht)]
  obtain ⟨i, _ | k⟩ := p
  · change ψs t i = ψs 0 i + ∫ r in (0 : ℝ)..t, F r (i, none)
    rw [(heq t ht).1 i]
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    refine ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0 ht)) ?_
    filter_upwards [hstat, hcomp, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with a ha hc haI
    let A := (ψV a - lam a) * M.n i - ψs a i
    have he : A * s a i = r a i * s a i - r' a i := ha i
    have hcancel : ((A - r a i) * u a i) * s a i = 0 := by
      calc
        _ = (A * s a i - r a i * s a i) * u a i := by ring
        _ = -(r' a i * u a i) := by rw [he]; ring
        _ = 0 := by rw [(hc i).2, neg_zero]
    have hzero := (mul_eq_zero.mp hcancel).resolve_right (hs a haI i).ne'
    change _ = M.f i (x a) * (ψs a i - ψx a i M.first) + 0
    dsimp [A] at hzero
    linear_combination -hzero
  · change ψx t i k = ψx 0 i k + ∫ r in (0 : ℝ)..t, F r (i, some k)
    rw [(heq t ht).2.1 i k]
    congr 1
    apply intervalIntegral.integral_congr
    intro a ha
    simp only [F, adjointOp, adjointCost, sub_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, evalState, ContinuousLinearMap.proj_apply, z, pack, Option.elim_none,
      Option.elim_some]
    congr 2
    · apply Finset.sum_congr rfl
      intro j hj
      ring
    · apply Finset.sum_congr rfl
      intro j hj
      ring

private theorem adjoint_zero_of_abnormal
    {ψs r r' : ℝ → Fin K → ℝ} {ψx : ℝ → Fin K → Fin d → ℝ} {ψV lam : ℝ → ℝ}
    (hM : M.IsAdmissible) (hy : M.IsSolution u s x V)
    (hm : M.IsMultiplier u s x V 0 ψs ψx ψV lam r r')
    (hs : ∀ t ∈ Icc 0 M.horizon, ∀ i, 0 < s t i) :
    ∀ t ∈ Icc 0 M.horizon, (∀ i, ψs t i = 0) ∧ (∀ i k, ψx t i k = 0) ∧ ψV t = 0 := by
  let z := fun t => pack (ψs t) (ψx t)
  let A := fun t (v : State K d) p => adjointOp M s x t p v
  have hz := continuousOn_pack hm.2.1 hm.2.2.1
  obtain ⟨hEq, hF⟩ := adjoint_equation hM hy hm hs
  have hC (t : ℝ) (p : Compartment K d) : adjointCost M x 0 t p = 0 := by
    obtain ⟨i, _ | k⟩ := p <;> simp [adjointCost]
  have hF' : ContinuousOn (fun t => A t (z t)) (Icc 0 M.horizon) := by
    simpa only [hC, add_zero] using hF
  have hEq' : ∀ t ∈ Icc 0 M.horizon, z t = z 0 + ∫ r in (0 : ℝ)..t, A r (z r) := by
    simpa only [hC, add_zero] using hEq
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (adjointOp_continuousOn hM hy.1 hy.2.1)
  let L := Real.toNNReal B
  have hLip (t : ℝ) (ht : t ∈ Icc 0 M.horizon) : LipschitzWith L (A t) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    apply (dist_pi_le_iff (by positivity)).mpr
    intro p
    rw [dist_eq_norm, dist_eq_norm]
    change ‖adjointOp M s x t p v - adjointOp M s x t p w‖ ≤ _
    rw [← map_sub]
    exact ((adjointOp M s x t p).le_opNorm (v - w)).trans
      (mul_le_mul_of_nonneg_right
        ((norm_le_pi_norm _ p).trans ((hB t ht).trans (Real.le_coe_toNNReal B))) (norm_nonneg _))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, heq, hsT, hxT, hVT, _⟩ := hm
  have hzT : z M.horizon = 0 := by
    funext p
    obtain ⟨i, _ | k⟩ := p
    exacts [hsT i, hxT i k]
  have hT := horizon_nonneg M
  have hzero : EqOn z (fun _ => 0) (Icc 0 M.horizon) := by
    refine ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
      (fun t ht => (hLip t ⟨ht.1.le, ht.2⟩).lipschitzOnWith)
      hz ?_ (fun _ _ => mem_univ _) continuousOn_const ?_ (fun _ _ => mem_univ _) hzT
    · intro t ht
      have hd := derivative_of_primitive hT hF' hEq' ⟨ht.1.le, ht.2⟩
      apply (hd.mono (s := Icc 0 t) (Icc_subset_Icc_right ht.2)).congr_set
      filter_upwards [lt_mem_nhds ht.1] with a ha
      exact ⟨fun hb => hb.2, fun hb => ⟨ha.le, hb⟩⟩
    · intro t ht
      have h : A t 0 = 0 := funext fun p => map_zero _
      rw [h]
      exact (hasDerivAt_const t (0 : State K d)).hasDerivWithinAt
  intro t ht
  have hV : ψV t = 0 := by
    rw [(heq t ht).2.2, ← (heq M.horizon ⟨hT, le_rfl⟩).2.2, hVT]
    simp
  exact ⟨fun i => congrFun (hzero ht) (i, none), fun i k => congrFun (hzero ht) (i, some k), hV⟩

/-- Strictly positive cumulative supply implies normality for multipliers of processes
with positive susceptible fractions. -/
theorem Model.IsMultiplier.normal_of_supply_pos
    {s₀ : Fin K → ℝ} {x₀ : Fin K → Fin d → ℝ}
    {lam₀ : ℝ} {ψs r r' : ℝ → Fin K → ℝ}
    {ψx : ℝ → Fin K → Fin d → ℝ} {ψV lam : ℝ → ℝ}
    (hm : M.IsMultiplier u s x V lam₀ ψs ψx ψV lam r r')
    (hM : M.IsAdmissible) (hp : M.IsProcess s₀ x₀ u s x V)
    (hs : ∀ t ∈ Icc 0 M.horizon, ∀ i, 0 < s t i)
    (hD : ∀ t ∈ Icc 0 M.horizon, 0 < M.Dsmooth t) : 0 < lam₀ := by
  by_contra! h
  have hl₀ : lam₀ = 0 := h.antisymm hm.1
  subst lam₀
  have hzero := adjoint_zero_of_abnormal hM hp.2.1 hm hs
  obtain ⟨_, _, _, _, _, _, _, hr, _, _, _, _, _, _, hlamT, hlamm, _,
    hlams, hstat, hcomp, hnt⟩ := hm
  have hT := horizon_nonneg M
  have h0 : 0 ∈ Icc 0 M.horizon := ⟨le_rfl, hT⟩
  have hTmem : M.horizon ∈ Icc 0 M.horizon := ⟨hT, le_rfl⟩
  apply hnt
  refine ⟨rfl, fun t ht => ⟨(hzero t ht).1, (hzero t ht).2.1, (hzero t ht).2.2, ?_⟩⟩
  suffices hlam0 : lam 0 = 0 by
    exact (hlamm h0 ht ht.1 |>.trans_eq hlam0).antisymm (hlamT ▸ hlamm ht hTmem ht.2)
  let E := {a ∈ Icc 0 M.horizon | V a = M.Dsmooth a}
  by_cases hE : E.Nonempty
  · have hEc : IsClosed E := by
      have hc := hp.2.1.2.2.1.sub
        (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.continuous.continuousOn)
      convert hc.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0 : ℝ))) using 1
      ext a
      simp [E, sub_eq_zero]
    have hEb : BddBelow E := ⟨0, fun _ ha => ha.1.1⟩
    let b := sInf E
    have hb : b ∈ E := hEc.csInf_mem hE hEb
    have hlam (a : ℝ) (ha : a ∈ Ico 0 b) : lam a = lam 0 :=
      hlams 0 a le_rfl ha.1 (ha.2.le.trans hb.1.2) (fun v hv => by
        have hvT : v ∈ Icc 0 M.horizon := ⟨hv.1, hv.2.trans (ha.2.le.trans hb.1.2)⟩
        exact (hp.2.2.2.2.2.2 v hvT).lt_of_ne (fun he =>
          (hv.2.trans_lt ha.2).not_ge (csInf_le hEb ⟨hvT, he⟩))) a ⟨ha.1, le_rfl⟩
    by_contra h0ne
    have h0pos : 0 < lam 0 := lt_of_le_of_ne (hlamT ▸ hlamm h0 hTmem hT) (Ne.symm h0ne)
    have hu0 : ∀ᵐ a ∂volume.restrict (Icc 0 b), ∀ i, u a i = 0 := by
      have hsub : Icc 0 b ⊆ Icc 0 M.horizon := Icc_subset_Icc_right hb.1.2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hstat,
        ae_restrict_of_ae_restrict_of_subset hsub hcomp,
        ae_restrict_mem (μ := volume) measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne b)]
        with a ha hc haI hane i
      have hst := ha i
      rw [(hzero a (hsub haI)).1 i, (hzero a (hsub haI)).2.2,
        hlam a ⟨haI.1, haI.2.lt_of_ne hane⟩] at hst
      have hneg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h0pos) (hM.1 i))
        (hs a (hsub haI) i)
      have hrne : r' a i ≠ 0 := by
        intro h'
        rw [h', sub_zero, sub_zero] at hst
        linarith [mul_nonneg (hr a i) (hs a (hsub haI) i).le]
      exact (mul_eq_zero.mp (hc i).2).resolve_left hrne
    have hVb : V b = 0 := by
      have hF : (∫ a in (0 : ℝ)..b, ∑ i, u a i * M.n i * s a i) =
          ∫ a in (0 : ℝ)..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae_restrict
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (uIoc_subset_uIcc.trans (by rw [uIcc_of_le hb.1.1])) hu0] with a ha
        simp [ha]
      rw [(hp.2.1.2.2.2 b hb.1).2.2, hp.2.2.2.2.1, hF, intervalIntegral.integral_zero, add_zero]
    exact (hD b hb.1).ne' (hb.2.symm.trans hVb)
  · have ht' : ∀ a ∈ Icc 0 M.horizon, V a < M.Dsmooth a := fun a ha =>
      (hp.2.2.2.2.2.2 a ha).lt_of_ne (fun he => hE ⟨a, ha, he⟩)
    exact (hlams 0 M.horizon le_rfl hT le_rfl ht' M.horizon hTmem).symm.trans hlamT

private theorem interval_slope_of_integral {F W : ℝ → ℝ} {C T : ℝ}
    (hF : IntegrableOn F (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, 0 ≤ F t ∧ F t ≤ C)
    (heq : ∀ t ∈ Icc 0 T, W t = ∫ r in (0 : ℝ)..t, F r)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
    0 ≤ W b - W a ∧ W b - W a ≤ C * (b - a) := by
  have h0 : 0 ∈ Icc 0 T := ⟨le_rfl, hb.1.trans hb.2⟩
  rw [heq b hb, heq a ha, intervalIntegral.integral_interval_sub_left
    (subinterval hF h0 hb) (subinterval hF h0 ha)]
  have hsub := Icc_subset_Icc ha.1 hb.2
  refine ⟨intervalIntegral.integral_nonneg hab fun r hr => (hbound r (hsub hr)).1, ?_⟩
  have h := intervalIntegral.integral_mono_on hab (subinterval hF ha hb) intervalIntegrable_const
    (fun r hr => (hbound r (hsub hr)).2)
  simpa [mul_comm C] using h

private theorem density_of_slope_bounds {W : ℝ → ℝ} {C T : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hW : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b →
      0 ≤ W b - W a ∧ W b - W a ≤ C * (b - a)) :
    ∃ v : ℝ → ℝ, Measurable v ∧ (∀ t, 0 ≤ v t ∧ v t ≤ C) ∧
      ∀ t ∈ Icc 0 T, W t = W 0 + ∫ r in (0 : ℝ)..t, v r := by
  let p := projIcc 0 T hT
  let U : ℝ → ℝ := fun t => W (p t)
  have hp : Monotone (fun t => (p t : ℝ)) :=
    monotone_const.max (monotone_const.min monotone_id)
  have hplip : LipschitzWith 1 (fun t => (p t : ℝ)) :=
    (LipschitzWith.id.const_min T).const_max 0
  have hU : Monotone U := fun a b hab => sub_nonneg.mp (hW _ (p a).2 _ (p b).2 (hp hab)).1
  have hlu : LipschitzWith ⟨C, hC⟩ U := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    wlog hab : a ≤ b generalizing a b
    · simpa only [dist_comm b a, dist_comm (U b) (U a)] using this b a (le_of_not_ge hab)
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hU hab))]
    refine (hW _ (p a).2 _ (p b).2 (hp hab)).2.trans ?_
    apply mul_le_mul_of_nonneg_left _ hC
    have h := hplip.dist_le_mul b a
    simpa only [NNReal.coe_one, one_mul, dist_comm b a, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hp hab))] using h
  refine ⟨deriv U, measurable_deriv U, fun t => ⟨hU.deriv_nonneg, ?_⟩, fun t ht => ?_⟩
  · have h := norm_deriv_le_of_lipschitz (x₀ := t) hlu
    change ‖deriv U t‖ ≤ C at h
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)
  · have ha : AbsolutelyContinuousOnInterval U 0 t :=
      hlu.lipschitzOnWith.absolutelyContinuousOnInterval
    rw [ha.integral_deriv_eq_sub]
    change W t = W 0 + (W (projIcc 0 T hT t) - W (projIcc 0 T hT 0))
    rw [projIcc_of_mem (h := hT) ht, projIcc_left]
    simp

private theorem primitive_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {T : ℝ} (C : ℝ≥0)
    (hF : IntegrableOn F (Icc 0 T)) (hC : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ C) :
    LipschitzOnWith C (fun t => ∫ r in (0 : ℝ)..t, F r) (Icc 0 T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  have h0 : 0 ∈ Icc 0 T := ⟨le_rfl, ha.1.trans ha.2⟩
  rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left
    (subinterval hF h0 ha) (subinterval hF h0 hb), Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
    hC r (uIcc_subset_Icc hb ha (uIoc_subset_uIcc hr))

private theorem integral_tendsto_of_uniform_bound {T t B : ℝ} {F : ℕ → ℝ → ℝ}
    {f : ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (hF : ∀ n, ContinuousOn (F n) (Icc 0 T))
    (hB : ∀ n r, r ∈ Icc 0 T → ‖F n r‖ ≤ B)
    (hlim : ∀ r ∈ Icc 0 T, Tendsto (fun n => F n r) atTop (𝓝 (f r))) :
    Tendsto (fun n => ∫ r in (0 : ℝ)..t, F n r) atTop (𝓝 (∫ r in (0 : ℝ)..t, f r)) := by
  simp only [intervalIntegral.integral_of_le ht.1]
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B)
  · intro n
    have hc : ContinuousOn (F n) (Ioc 0 t) :=
      (hF n).mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    exact hc.aestronglyMeasurable measurableSet_Ioc
  · exact (continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := t)).mono_set Ioc_subset_Icc_self
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    exact hB n r ⟨hr.1.le, hr.2.trans ht.2⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    exact hlim r ⟨hr.1.le, hr.2.trans ht.2⟩

private theorem process_drift_balance (hM : M.IsAdmissible)
    {s₀ : Fin K → ℝ} {x₀ : Fin K → Fin d → ℝ} (hp : M.IsProcess s₀ x₀ u s x V) :
    let z := fun t => pack (s t) (x t)
    let W := fun t i => ∫ r in (0 : ℝ)..t, u r i * s r i
    (∀ t ∈ Icc 0 M.horizon, ∀ i,
      s t i + W t i = s₀ i + ∫ r in (0 : ℝ)..t, drift M (z r) (i, none)) ∧
    (∀ t ∈ Icc 0 M.horizon, ∀ i k,
      x t i k = x₀ i k + ∫ r in (0 : ℝ)..t, drift M (z r) (i, some k)) ∧
    ∀ t ∈ Icc 0 M.horizon, V t = ∑ i, M.n i * W t i := by
  let z := fun t => pack (s t) (x t)
  have hi (i : Fin K) : IntegrableOn (fun r => u r i * s r i) (Icc 0 M.horizon) := by
    obtain ⟨C, hC⟩ := hp.1.2.2
    refine integrableOn_control_mul (v := fun r => u r i) ((measurable_pi_apply i).comp hp.1.1)
      ((continuous_apply i).comp_continuousOn hp.2.1.1) (le_max_right C 0) fun r hr => ?_
    rw [Real.norm_of_nonneg (hp.1.2.1 r i)]
    exact (hC r hr i).trans (le_max_left _ _)
  have h0 : 0 ∈ Icc 0 M.horizon := ⟨le_rfl, horizon_nonneg M⟩
  refine ⟨fun t ht i => ?_, fun t ht i k => ?_, fun t ht => ?_⟩
  · have h := (hp.2.1.2.2.2 t ht).1 i
    have hf := (((hM.2.1 i).continuous.comp_continuousOn hp.2.1.2.1))
    have hsi : ContinuousOn (fun r => s r i) (Icc 0 M.horizon) :=
      (continuous_apply i).comp_continuousOn hp.2.1.1
    have hfi : IntegrableOn (fun r => s r i * M.f i (x r)) (Icc 0 M.horizon) :=
      (hsi.mul hf).integrableOn_Icc
    rw [intervalIntegral.integral_add (subinterval hfi h0 ht)
      (subinterval (hi i) h0 ht), hp.2.2.1 i] at h
    change s t i + (∫ r in (0 : ℝ)..t, u r i * s r i) =
      s₀ i + ∫ r in (0 : ℝ)..t, -(s r i * M.f i (x r))
    rw [intervalIntegral.integral_neg]
    linarith
  · simpa only [z, drift, pack, Option.elim_some, Option.elim_none, hp.2.2.2.1 i k] using
      (hp.2.1.2.2.2 t ht).2.1 i k
  · rw [(hp.2.1.2.2.2 t ht).2.2, hp.2.2.2.2.1, zero_add,
      intervalIntegral.integral_finsetSum
        (fun i _ => subinterval (dose_integrable hp.1 hp.2.1.1 i) h0 ht)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    ring

private theorem drift_mass_bound (hM : M.IsAdmissible) {s₀ : Fin K → ℝ}
    {x₀ : Fin K → Fin d → ℝ} (hp : M.IsProcess s₀ x₀ u s x V) :
    ∀ t ∈ Icc 0 M.horizon, ∀ i, s t i + ∑ k, x t i k ≤ s₀ i + ∑ k, x₀ i k := by
  obtain ⟨hS, hX, _⟩ := process_drift_balance hM hp
  let z := fun r => pack (s r) (x r)
  have hd := (drift_smooth hM).continuous.comp_continuousOn (continuousOn_pack hp.2.1.1 hp.2.1.2.1)
  intro t ht i
  have h0 : 0 ∈ Icc 0 M.horizon := ⟨le_rfl, horizon_nonneg M⟩
  have hc : ∀ p : Compartment K d,
      IntegrableOn (fun r => drift M (z r) p) (Icc 0 M.horizon) := fun p =>
    ((continuous_apply p).comp_continuousOn hd).integrableOn_Icc
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => hX t ht i k)
  rw [Finset.sum_add_distrib, ← intervalIntegral.integral_finsetSum
    (fun k _ => subinterval (hc (i, some k)) h0 ht)] at hsum
  have hbalance := hS t ht i
  have he := intervalIntegral.integral_add (subinterval (hc (i, none)) h0 ht)
    (subinterval (integrable_finsetSum (Finset.univ : Finset (Fin d))
      fun k _ => hc (i, some k)) h0 ht)
  have hnull : (∫ r in (0 : ℝ)..t, drift M (z r) (i, none) +
      ∑ k, drift M (z r) (i, some k)) = 0 := by
    have hsingle : (∑ k, (Pi.single M.first (1 : ℝ) : Fin d → ℝ) k) = 1 := by
      simp [Pi.single_apply, Finset.sum_ite_eq']
    conv_rhs => rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := t) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro r hr
    simp only [z, drift, pack, Option.elim_none, Option.elim_some, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsingle, mul_one, hM.2.2.2.2.2.1]
    ring
  have hnonneg := intervalIntegral.integral_nonneg (μ := volume) ht.1
    (fun r hr => (hp.2.2.2.2.2.1 r ⟨hr.1, hr.2.trans ht.2⟩ i).1)
  change s t i + (∫ r in (0 : ℝ)..t, u r i * s r i) =
    s₀ i + ∫ r in (0 : ℝ)..t, drift M (z r) (i, none) at hbalance
  rw [he] at hnull
  linarith

/-- A common positive susceptible lower bound for admissible processes ensures attainment
of the least cost. -/
theorem Model.optimal_process_exists (M : Model K d) (hM : M.IsAdmissible)
    (s₀ : Fin K → ℝ) (x₀ : Fin K → Fin d → ℝ) (hs₀ : ∀ i, 0 < s₀ i) (hx₀ : ∀ i k, 0 ≤ x₀ i k)
    (hlo : ∃ l : Fin K → ℝ, (∀ i, 0 < l i) ∧ ∀ u s x V, M.IsProcess s₀ x₀ u s x V →
      ∀ t ∈ Icc 0 M.horizon, ∀ i, l i ≤ s t i) :
    ∃ u s x V, M.IsOptimalProcess s₀ x₀ u s x V := by
  classical
  let I := Icc 0 M.horizon
  have hT := horizon_nonneg M
  have h0 : 0 ∈ I := ⟨le_rfl, hT⟩
  have hh : M.horizon ∈ I := ⟨hT, le_rfl⟩
  obtain ⟨l, hl, hlS⟩ := hlo
  let costs := {v : ℝ | ∃ u s x V, M.IsProcess s₀ x₀ u s x V ∧ v = M.cost x V}
  have hzero : M.IsControl (fun _ _ => 0) :=
    ⟨measurable_const, fun _ _ => le_rfl, 0, fun _ _ _ => le_rfl⟩
  obtain ⟨⟨sZ, xZ, VZ, hZ, hSz, hXz, hVz⟩, _⟩ :=
    M.trajectory_exists_unique hM s₀ x₀ hs₀ hx₀ _ hzero
  have hzV (t : ℝ) (ht : t ∈ I) : VZ t = 0 := by
    simpa [hVz] using (hZ.2.2.2 t ht).2.2
  have ⟨_, _, _, _, _, _, _, _, _, hcv, hvmax, _, _, _, _, _, hDz⟩ := hM
  have hpZ : M.IsProcess s₀ x₀ (fun _ _ => 0) sZ xZ VZ := by
    refine ⟨hzero, hZ, hSz, hXz, hVz, fun t ht i => ?_, fun t ht => ?_⟩
    · simpa using hvmax i
    · rw [hzV t ht]
      exact hDz t ht
  have hcostNe : costs.Nonempty := ⟨_, _, _, _, _, hpZ, rfl⟩
  have hcostB : BddBelow costs := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, s, x, V, hp, rfl⟩
    have hpPos := (M.trajectory_exists_unique hM s₀ x₀ hs₀ hx₀ u hp.1).2 s x V
      hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 |>.1
    exact add_nonneg (mul_nonneg hcv.le (hpPos _ hh).2.2) <|
      Finset.sum_nonneg fun i _ => mul_nonneg (hM.1 i).le <|
        intervalIntegral.integral_nonneg hT fun t ht =>
          hM.2.2.2.2.2.2.2.2.1 _ ((hpPos t ht).2.1 i)
  obtain ⟨J, _, hJ, hJmem⟩ := exists_seq_tendsto_sInf hcostNe hcostB
  choose U S X Vn hp hecost using hJmem
  let Z : ℕ → ℝ → State K d := fun n t => pack (S n t) (X n t)
  let W : ℕ → ℝ → Fin K → ℝ := fun n t i => ∫ r in (0 : ℝ)..t, U n r i * S n r i
  have hZc (n : ℕ) : ContinuousOn (Z n) I :=
    continuousOn_pack (hp n).2.1.1 (hp n).2.1.2.1
  have hbalance := fun n => process_drift_balance hM (hp n)
  have hWb (n : ℕ) (i : Fin K) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
      0 ≤ W n b i - W n a i ∧ W n b i - W n a i ≤ M.vmax i * (b - a) := by
    have hI : IntegrableOn (fun t => U n t i * S n t i) I := by
      have hs : ContinuousOn (fun t => S n t i) I :=
        (continuous_apply i).comp_continuousOn (hp n).2.1.1
      have hu : Measurable (fun t => U n t i) := (measurable_pi_apply i).comp (hp n).1.1
      refine IntegrableOn.of_bound measure_Icc_lt_top
        (hu.aestronglyMeasurable.mul (hs.aestronglyMeasurable measurableSet_Icc)) (M.vmax i) ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      have h := (hp n).2.2.2.2.2.1 t ht i
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    exact interval_slope_of_integral hI ((hp n).2.2.2.2.2.1 · · i)
      (fun _ _ => rfl) ha hb hab
  obtain ⟨R₀, hR₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun i : Fin K => s₀ i + ∑ k, x₀ i k) continuous_of_discreteTopology.continuousOn
  let R := max R₀ 0
  have hZb (n : ℕ) (t : ℝ) (ht : t ∈ I) : Z n t ∈ Metric.closedBall 0 R := by
    have hpos := (M.trajectory_exists_unique hM s₀ x₀ hs₀ hx₀ (U n) (hp n).1).2
      (S n) (X n) (Vn n) (hp n).2.1 (hp n).2.2.1 (hp n).2.2.2.1 (hp n).2.2.2.2.1 |>.1 t ht
    rw [mem_closedBall_zero_iff]
    apply (pi_norm_le_iff_of_nonneg (le_max_right R₀ 0)).2
    rintro ⟨i, _ | k⟩
    · change ‖S n t i‖ ≤ R
      rw [Real.norm_of_nonneg (hpos.1 i)]
      exact (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hpos.2.1 i k)).trans
        ((drift_mass_bound hM (hp n) t ht i).trans
          ((le_abs_self _).trans ((hR₀ i (mem_univ _)).trans (le_max_left _ _))))
    · change ‖X n t i k‖ ≤ R
      rw [Real.norm_of_nonneg (hpos.2.1 i k)]
      exact (Finset.single_le_sum (fun j _ => hpos.2.1 i j) (Finset.mem_univ k)).trans
        ((le_add_of_nonneg_left (hpos.1 i)).trans ((drift_mass_bound hM (hp n) t ht i).trans
          ((le_abs_self _).trans ((hR₀ i (mem_univ _)).trans (le_max_left _ _)))))
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : State K d) R).exists_bound_of_continuousOn
    (drift_smooth hM).continuous.continuousOn
  let B := Real.toNNReal B₀
  have hdB (n : ℕ) (t : ℝ) (ht : t ∈ I) (p : Compartment K d) :
      ‖drift M (Z n t) p‖ ≤ B :=
    (norm_le_pi_norm _ p).trans ((hB₀ _ (hZb n t ht)).trans (Real.le_coe_toNNReal _))
  let C : ℝ≥0 := Real.toNNReal (∑ i, M.vmax i)
  have hcap (i : Fin K) : M.vmax i ≤ C :=
    (Finset.single_le_sum (fun j _ => hvmax j) (Finset.mem_univ i)).trans (Real.le_coe_toNNReal _)
  let Y : ℕ → I → State K d × (Fin K → ℝ) := fun n t => (Z n t, W n t)
  have hlip : ∀ n, LipschitzWith (B + C) (Y n) := by
    intro n
    apply LipschitzWith.of_dist_le_mul
    intro a b
    wlog hab : (a : ℝ) ≤ b generalizing a b
    · simpa only [dist_comm b a, dist_comm (Y n b) (Y n a)] using this b a (le_of_not_ge hab)
    have hw (i : Fin K) : dist (W n a i) (W n b i) ≤ C * dist a b := by
      have h := hWb n i a.2 b.2 hab
      rw [dist_comm, Real.dist_eq, abs_of_nonneg h.1, Subtype.dist_eq, dist_comm, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hab)]
      exact h.2.trans (mul_le_mul_of_nonneg_right (hcap i) (sub_nonneg.mpr hab))
    have hd (p : Compartment K d) :=
      (primitive_lipschitz B
        ((((continuous_apply p).comp (drift_smooth hM).continuous).comp_continuousOn
          (hZc n)).integrableOn_Icc) (fun t ht => hdB n t ht p)).dist_le_mul (a : ℝ) a.2 (b : ℝ) b.2
    apply max_le
    · apply (dist_pi_le_iff (by positivity)).2
      rintro ⟨i, _ | k⟩
      · have hdi := hd (i, none)
        rw [Real.dist_eq] at hdi
        change dist (S n a i) (S n b i) ≤ _
        have he :
            S n a i - S n b i =
              ((∫ r in (0 : ℝ)..(a : ℝ), drift M (Z n r) (i, none)) -
                ∫ r in (0 : ℝ)..(b : ℝ), drift M (Z n r) (i, none)) -
              (W n a i - W n b i) := by
          linarith [(hbalance n).1 a a.2 i, (hbalance n).1 b b.2 i]
        rw [Real.dist_eq, he]
        exact (abs_sub _ _).trans (by
          rw [← Real.dist_eq (W n a i) (W n b i), NNReal.coe_add, add_mul]
          exact add_le_add hdi (hw i))
      · change dist (X n a i k) (X n b i k) ≤ _
        rw [(hbalance n).2.1 a a.2 i k, (hbalance n).2.1 b b.2 i k, dist_add_left]
        exact (hd (i, some k)).trans (by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_add_of_nonneg_right C.coe_nonneg)
            dist_nonneg)
    · exact (dist_pi_le_iff (by positivity)).2 fun i => (hw i).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_add_of_nonneg_left B.coe_nonneg)
          dist_nonneg)
  obtain ⟨_, φ, hφ, g, hg⟩ := MathlibExt.ArzelaAscoliSequences.arzela_ascoli_seq Y (fun t => by
    refine ⟨max R (C * M.horizon), fun n => ?_⟩
    apply max_le
    · exact (mem_closedBall_zero_iff.mp (hZb n t t.2)).trans (le_max_left _ _)
    · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      have h := hWb n i h0 t.2 t.2.1
      simp only [W, intervalIntegral.integral_same, sub_zero] at h
      change ‖W n t i‖ ≤ _
      rw [Real.norm_of_nonneg h.1]
      apply (h.2.trans ?_).trans (le_max_right _ _)
      exact (mul_le_mul_of_nonneg_left (by linarith [t.2.2]) (hvmax i)).trans
        (mul_le_mul_of_nonneg_right (hcap i) hT))
    (Metric.uniformEquicontinuous_of_continuity_modulus (fun r => ((B + C : ℝ≥0) : ℝ) * r)
      (by
        have hc : Continuous (fun r : ℝ => ((B + C : ℝ≥0) : ℝ) * r) :=
          continuous_const.mul continuous_id
        simpa only [mul_zero] using hc.tendsto (0 : ℝ))
      Y (fun a b n => (hlip n).dist_le_mul a b))
  have hgc : Continuous g := hg.continuous
    (Filter.Eventually.of_forall fun n => (hlip (φ n)).continuous).frequently
  let p := projIcc 0 M.horizon hT
  let z := fun t => (g (p t)).1
  let w := fun t => (g (p t)).2
  let sx := fun t i => z t (i, none)
  let xx := fun t i k => z t (i, some k)
  let vv := fun t => ∑ i, M.n i * w t i
  have hpt (t : ℝ) (ht : t ∈ I) : p t = ⟨t, ht⟩ := projIcc_of_mem hT ht
  have hz : Continuous z := hgc.fst.comp continuous_projIcc
  have hw : Continuous w := hgc.snd.comp continuous_projIcc
  have hzy (t : ℝ) (ht : t ∈ I) :
      Tendsto (fun n => Z (φ n) t) atTop (𝓝 (z t)) := by
    simpa only [z, hpt t ht, Function.comp_def, Y] using
      (continuous_fst.tendsto _).comp (hg.tendsto_at ⟨t, ht⟩)
  have hwy (t : ℝ) (ht : t ∈ I) (i : Fin K) :
      Tendsto (fun n => W (φ n) t i) atTop (𝓝 (w t i)) := by
    simpa only [w, hpt t ht, Function.comp_def, Y] using
      ((continuous_apply i).tendsto _).comp
        ((continuous_snd.tendsto _).comp (hg.tendsto_at ⟨t, ht⟩))
  have hsx (t : ℝ) (ht : t ∈ I) (i : Fin K) :
      Tendsto (fun n => S (φ n) t i) atTop (𝓝 (sx t i)) :=
    ((continuous_apply (i, none)).tendsto _).comp (hzy t ht)
  have hxx (t : ℝ) (ht : t ∈ I) (i : Fin K) (k : Fin d) :
      Tendsto (fun n => X (φ n) t i k) atTop (𝓝 (xx t i k)) :=
    ((continuous_apply (i, some k)).tendsto _).comp (hzy t ht)
  have hvv (t : ℝ) (ht : t ∈ I) : Tendsto (fun n => Vn (φ n) t) atTop (𝓝 (vv t)) := by
    have he : (fun n => Vn (φ n) t) = (fun n => ∑ i, M.n i * W (φ n) t i) :=
      funext fun n => (hbalance (φ n)).2.2 t ht
    rw [he]
    exact tendsto_finsetSum Finset.univ (fun i _ => (hwy t ht i).const_mul (M.n i))
  have hslack (t : ℝ) (ht : t ∈ I) : vv t ≤ M.Dsmooth t :=
    le_of_tendsto' (hvv t ht) fun n => (hp (φ n)).2.2.2.2.2.2 t ht
  have hlo' (t : ℝ) (ht : t ∈ I) (i : Fin K) : l i ≤ sx t i :=
    ge_of_tendsto' (hsx t ht i) fun n => hlS _ _ _ _ (hp (φ n)) t ht i
  have hi0 (i : Fin K) : sx 0 i = s₀ i :=
    tendsto_nhds_unique (hsx 0 h0 i) (by simpa only [(hp _).2.2.1] using tendsto_const_nhds)
  have hj0 (i : Fin K) (k : Fin d) : xx 0 i k = x₀ i k :=
    tendsto_nhds_unique (hxx 0 h0 i k) (by simpa only [(hp _).2.2.2.1] using tendsto_const_nhds)
  have hw0 (i : Fin K) : w 0 i = 0 :=
    tendsto_nhds_unique (hwy 0 h0 i) (by simp [W])
  have hW (i : Fin K) : ∃ v : ℝ → ℝ, Measurable v ∧ (∀ t, 0 ≤ v t ∧ v t ≤ M.vmax i) ∧
      ∀ t ∈ I, w t i = ∫ r in (0 : ℝ)..t, v r := by
    obtain ⟨v, hm, hbound, he⟩ := density_of_slope_bounds hT (hvmax i) (W := fun t => w t i)
      (fun a ha b hb hab => by
        have h := (hwy b hb i).sub (hwy a ha i)
        exact ⟨ge_of_tendsto' h fun n => (hWb (φ n) i ha hb hab).1,
          le_of_tendsto' h fun n => (hWb (φ n) i ha hb hab).2⟩)
    exact ⟨v, hm, hbound, fun t ht => by simpa only [hw0 i, zero_add] using he t ht⟩
  choose v hvm hvb hvint using hW
  let uu := fun t i => v i t / max (l i) (sx t i)
  have hu : M.IsControl uu := by
    refine ⟨Measurable.of_eval fun i => (hvm i).div
      (continuous_const.max ((continuous_apply (i, none)).comp hz)).measurable,
      fun t i => div_nonneg (hvb i t).1 ((hl i).le.trans (le_max_left _ _)), ?_⟩
    refine ⟨∑ i, M.vmax i / l i, fun t ht i => ?_⟩
    change v i t / max (l i) (sx t i) ≤ _
    apply le_trans _ (Finset.single_le_sum (f := fun j => M.vmax j / l j)
      (fun j _ => div_nonneg (hvmax j) (hl j).le) (Finset.mem_univ i))
    exact div_le_div₀ (hvmax i) (hvb i t).2 (hl i) (le_max_left _ _)
  have hflux (t : ℝ) (ht : t ∈ I) (i : Fin K) : uu t i * sx t i = v i t := by
    have hpos := (hl i).trans_le (hlo' t ht i)
    simp [uu, max_eq_right (hlo' t ht i), hpos.ne']
  have hdi (t : ℝ) (ht : t ∈ I) (q : Compartment K d) :
      Tendsto (fun n => ∫ r in (0 : ℝ)..t, drift M (Z (φ n) r) q) atTop
        (𝓝 (∫ r in (0 : ℝ)..t, drift M (z r) q)) :=
    integral_tendsto_of_uniform_bound ht
      (fun n => ((continuous_apply q).comp (drift_smooth hM).continuous).comp_continuousOn
        (hZc (φ n))) (fun n r hr => hdB (φ n) r hr q)
      (fun r hr => (((continuous_apply q).comp (drift_smooth hM).continuous).tendsto _).comp
        (hzy r hr))
  have hSx : Continuous sx := continuous_pi fun i => (continuous_apply (i, none)).comp hz
  have hXx : Continuous xx := continuous_pi fun i => continuous_pi fun k =>
    (continuous_apply (i, some k)).comp hz
  have hVv : Continuous vv := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hw).const_mul (M.n i)
  have hsol : M.IsSolution uu sx xx vv := by
    refine ⟨hSx.continuousOn, hXx.continuousOn, hVv.continuousOn, fun t ht => ⟨?_, ?_, ?_⟩⟩
    · intro i
      have hb : (fun n => S (φ n) t i + W (φ n) t i) =
          (fun n => s₀ i + ∫ r in (0 : ℝ)..t, drift M (Z (φ n) r) (i, none)) :=
        funext fun n => (hbalance (φ n)).1 t ht i
      have he := tendsto_nhds_unique ((hsx t ht i).add (hwy t ht i)) (by
        rw [hb]
        exact (hdi t ht (i, none)).const_add (s₀ i))
      have hc : Continuous (fun r => sx r i * M.f i (xx r)) :=
        ((continuous_apply i).comp hSx).mul ((hM.2.1 i).continuous.comp hXx)
      have hint : ∀ r ∈ uIcc (0 : ℝ) t, uu r i * sx r i = v i r := by
        intro r hr
        exact hflux r (uIcc_subset_Icc h0 ht hr) i
      have hvI : IntervalIntegrable (v i) volume 0 t := subinterval
        (IntegrableOn.of_bound measure_Icc_lt_top (hvm i).aestronglyMeasurable _
          (ae_of_all _ fun r => by
            simpa only [Real.norm_of_nonneg (hvb i r).1] using (hvb i r).2)) h0 ht
      have he' : (∫ r in (0 : ℝ)..t, sx r i * M.f i (xx r) + uu r i * sx r i) =
          (∫ r in (0 : ℝ)..t, sx r i * M.f i (xx r)) + w t i := by
        rw [hvint i t ht, ← intervalIntegral.integral_add (hc.intervalIntegrable _ _) hvI]
        exact intervalIntegral.integral_congr fun r hr => by rw [hint r hr]
      change sx t i + w t i = s₀ i + ∫ r in (0 : ℝ)..t, -(sx r i * M.f i (xx r)) at he
      rw [intervalIntegral.integral_neg] at he
      rw [hi0 i, he']
      linarith
    · intro i k
      have hb : (fun n => X (φ n) t i k) =
          (fun n => x₀ i k + ∫ r in (0 : ℝ)..t, drift M (Z (φ n) r) (i, some k)) :=
        funext fun n => (hbalance (φ n)).2.1 t ht i k
      have he := tendsto_nhds_unique (hxx t ht i k) (by
        rw [hb]
        exact (hdi t ht (i, some k)).const_add (x₀ i k))
      exact (hj0 i k).symm ▸ he
    · have he0 : vv 0 = 0 := by simp [vv, hw0]
      rw [he0, zero_add, intervalIntegral.integral_finsetSum
        (fun i _ => subinterval (dose_integrable hu hSx.continuousOn i) h0 ht)]
      apply Finset.sum_congr rfl
      intro i _
      rw [hvint i t ht, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r hr
      change M.n i * v i r = uu r i * M.n i * sx r i
      rw [mul_right_comm, hflux r (uIcc_subset_Icc h0 ht hr) i, mul_comm]
  have hp' : M.IsProcess s₀ x₀ uu sx xx vv := by
    refine ⟨hu, hsol, hi0, hj0, by simp [vv, hw0], fun t ht i => ?_, hslack⟩
    simpa only [hflux t ht i] using hvb i t
  refine ⟨uu, sx, xx, vv, hp', fun ua sa xa va hpa => ?_⟩
  have hcost : Tendsto (fun n => M.cost (X (φ n)) (Vn (φ n))) atTop (𝓝 (M.cost xx vv)) := by
    apply (hvv M.horizon hh).const_mul (M.cv) |>.add
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.const_mul
    let cstate := fun z : State K d => M.f₀ (fun k => z (i, some k))
    have hc : Continuous cstate :=
      hM.2.2.2.2.2.2.2.1.continuous.comp (continuous_pi fun k => continuous_apply (i, some k))
    obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : State K d) R).exists_bound_of_continuousOn
      hc.continuousOn
    exact integral_tendsto_of_uniform_bound hh (fun n => hc.comp_continuousOn (hZc (φ n)))
      (fun n t ht => hD _ (hZb (φ n) t ht))
      (fun t ht => (hc.tendsto _).comp (hzy t ht))
  have heJ : (fun n => M.cost (X (φ n)) (Vn (φ n))) = J ∘ φ :=
    funext fun n => (hecost (φ n)).symm
  have hmin := tendsto_nhds_unique hcost (by
    rw [heJ]
    exact hJ.comp hφ.tendsto_atTop)
  rw [hmin]
  exact csInf_le hcostB ⟨ua, sa, xa, va, hpa, rfl⟩

private theorem ae_derivative_of_primitive {T a : ℝ} {y F : ℝ → ℝ}
    (hT : 0 ≤ T) (hF : IntegrableOn F (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, y t = a + ∫ r in (0 : ℝ)..t, F r) :
    ∀ᵐ t ∂volume, t ∈ Icc 0 T → HasDerivAt y (F t) t := by
  have h0 : 0 ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hi := (subinterval hF h0 ⟨hT, le_rfl⟩).ae_hasDerivAt_integral
  rw [uIcc_of_le hT] at hi
  filter_upwards [hi, volume.ae_ne 0, volume.ae_ne T] with t ht hn₀ hnT hti
  have htI : Ioo 0 T ∈ 𝓝 t := Ioo_mem_nhds (hti.1.lt_of_ne hn₀.symm) (hti.2.lt_of_ne hnT)
  exact ((ht hti 0 h0).const_add a).congr_of_eventuallyEq
    (mem_of_superset htI fun r hr => he r (Ioo_subset_Icc_self hr))

private theorem product_primitive {T a b : ℝ} {y z F G : ℝ → ℝ}
    (hT : 0 ≤ T) (hF : IntegrableOn F (Icc 0 T)) (hG : IntegrableOn G (Icc 0 T))
    (hy : ∀ t ∈ Icc 0 T, y t = a + ∫ r in (0 : ℝ)..t, F r)
    (hz : ∀ t ∈ Icc 0 T, z t = b + ∫ r in (0 : ℝ)..t, G r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t * z t = y 0 * z 0 + ∫ r in (0 : ℝ)..t, F r * z r + y r * G r := by
  have h0 : 0 ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hac {f H : ℝ → ℝ} {c : ℝ} (hH : IntegrableOn H (Icc 0 T))
      (hf : ∀ r ∈ Icc 0 T, f r = c + ∫ v in (0 : ℝ)..r, H v) :
      AbsolutelyContinuousOnInterval f 0 t := by
    have h := (subinterval hH h0 ht).absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (left_mem_uIcc)
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 t :=
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
    refine (hc.fun_add h).congr ?_
    intro r hr
    exact (hf r (uIcc_subset_Icc h0 ht hr)).symm
  have hprod := (hac hF hy).integral_deriv_mul_eq_sub (hac hG hz)
  have heq : (∫ r in (0 : ℝ)..t, F r * z r + y r * G r) =
      ∫ r in (0 : ℝ)..t, deriv y r * z r + y r * deriv z r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_derivative_of_primitive hT hF hy, ae_derivative_of_primitive hT hG hz]
      with r hr hr' hrI
    have hrI' := uIcc_subset_Icc h0 ht (uIoc_subset_uIcc hrI)
    rw [(hr hrI').deriv, (hr' hrI').deriv]
  linarith

private theorem terminal_primitive {T a : ℝ} {y F : ℝ → ℝ}
    (hT : 0 ≤ T) (hF : IntegrableOn F (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, y t = a + ∫ r in (0 : ℝ)..t, F r)
    {v : ℝ} (hv : v ∈ Icc 0 T) :
    y (T - v) = y T + ∫ r in (0 : ℝ)..v, -F (T - r) := by
  have h0 : 0 ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hT' : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hV : T - v ∈ Icc 0 T := ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left, sub_zero]
  linarith [he _ hV, he _ hT', intervalIntegral.integral_interval_sub_left
    (subinterval hF h0 hT') (subinterval hF h0 hV)]

private theorem reverse_integrable {T : ℝ} {F : ℝ → ℝ}
    (hT : 0 ≤ T) (hF : IntegrableOn F (Icc 0 T)) :
    IntegrableOn (fun r => -F (T - r)) (Icc 0 T) := by
  apply IntegrableOn.neg
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1
  have h := (subinterval hF ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩).comp_sub_left T
  simpa only [sub_zero, sub_self, IntervalIntegrable.symm_iff] using h

private theorem strict_of_positive_forcing {T κ : ℝ} {y F g : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hy : ContinuousOn y (Icc 0 T)) (hy0 : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hF : IntegrableOn F (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ r in (0 : ℝ)..t, F r)
    (hg : ContinuousOn g (Icc 0 T)) (hg0 : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hgt : ∀ t ∈ Ioc 0 T, 0 < g t)
    (hbound : ∀ t ∈ Icc 0 T, -(κ * y t) + g t ≤ F t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) : 0 < y t := by
  have htI := Ioc_subset_Icc_self ht
  have h0 : 0 ∈ Icc 0 T := ⟨le_rfl, ht.1.le.trans ht.2⟩
  by_contra! h
  have hvanish (a : ℝ) (ha : a ∈ Icc 0 t) : y a = 0 := by
    have haI := Icc_subset_Icc_right ht.2 ha
    have hu := Icc_subset_Icc ha.1 ht.2
    have hineq := MathlibExt.Analysis.ODE.le_mul_exp_of_integral_eq (y := fun r => -y r)
      (f := fun r => -F r) hκ (hy.neg.mono hu) (hF.neg.mono_set hu)
      (fun b hb => by
        rw [intervalIntegral.integral_neg]
        linarith [he a haI, he b (hu hb), intervalIntegral.integral_interval_sub_left
          (subinterval hF h0 (hu hb)) (subinterval hF h0 haI)])
      (fun r hr => by
        have hb := hbound r (hu hr)
        have hg' := hg0 r (hu hr)
        nlinarith) (right_mem_Icc.mpr ha.2)
    by_contra h'
    have hp : 0 < y a := lt_of_le_of_ne (hy0 a haI) (Ne.symm h')
    linarith [mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (Real.exp_pos (-κ * (t - a)))]
  have hle := intervalIntegral.integral_mono_on ht.1.le
    (subinterval hg.integrableOn_Icc h0 htI) (subinterval hF h0 htI) (fun r hr => by
      simpa only [hvanish r hr, mul_zero, neg_zero, zero_add] using
        hbound r (Icc_subset_Icc_right ht.2 hr))
  have hpos := intervalIntegral.integral_pos ht.1 (hg.mono (Icc_subset_Icc_right ht.2))
    (fun r hr => hg0 r ⟨hr.1.le, hr.2.trans ht.2⟩) ⟨t, ⟨ht.1.le, le_rfl⟩, hgt t ht⟩
  linarith [he t htI, hy0 0 h0]

private theorem fderiv_weighted_sum {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    {b : ι → ℝ} (hf : ∀ y, f y = ∑ j, b j * y j) (y v : ι → ℝ) :
    fderiv ℝ f y v = ∑ j, b j * v j := by
  let A : (ι → ℝ) →L[ℝ] ℝ := ∑ j, b j • ContinuousLinearMap.proj j
  have h : ∀ z, A z = f z := by
    intro z
    simp [A, hf]
  have he : f = A := funext fun z => (h z).symm
  rw [he, A.fderiv, h, hf]

private theorem fderiv_infection_linear {β : Fin K → Fin K → Fin d → ℝ}
    (hβ : ∀ j y, M.f j y = ∑ i, ∑ k, β i j k * y i k)
    (j : Fin K) (y : Fin K → Fin d → ℝ) (i : Fin K) (k : Fin d) :
    fderiv ℝ (M.f j) y (Pi.single i (Pi.single k 1)) = β i j k := by
  let A : (Fin K → Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ l, ∑ m, β l j m •
      ((ContinuousLinearMap.proj m : (Fin d → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj l))
  have h : ∀ z, A z = M.f j z := by
    intro z
    simp [A, hβ]
  rw [show M.f j = A from funext fun z => (h z).symm, A.fderiv, h, hβ]
  classical
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem backward_adjoint_nonneg {T : ℝ}
    {β : Fin K → Fin K → Fin d → ℝ} {G : Fin d → Fin d → ℝ} {first : Fin d}
    {S U : ℝ → Fin K → ℝ} {y F : ℝ → State K d}
    (hβ : ∀ i j k, 0 ≤ β i j k) (hG : ∀ k l, k ≠ l → 0 ≤ G k l)
    (hSU : ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ S t i ∧ S t i ≤ C ∧ 0 ≤ U t i ∧ U t i ≤ C)
    (hy : ContinuousOn y (Icc 0 T)) (hy0 : ∀ p, 0 ≤ y 0 p)
    (hF : ∀ p, IntegrableOn (fun t => F t p) (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, ∀ p, y t p = y 0 p + ∫ r in (0 : ℝ)..t, F r p)
    (h1 : ∀ t i, F t (i, none) = S t i * y t (i, some first) + U t i * y t (i, none))
    (h2 : ∀ t i k, F t (i, some k) =
      (∑ j, β i j k * F t (j, none)) + ∑ l, G l k * y t (i, some l)) :
    ∀ t ∈ Icc 0 T, ∀ p, 0 ≤ y t p := by
  classical
  obtain ⟨C, hC, hsc⟩ := hSU
  let B := fun (i : Fin K) (k : Fin d) => (∑ j, β i j k * (C + C)) + ∑ l, |G l k|
  have hB (i : Fin K) (k : Fin d) : 0 ≤ B i k := add_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (hβ i j k) (add_nonneg hC hC))
    (Finset.sum_nonneg fun l _ => abs_nonneg _)
  let L := C + C + ∑ i, ∑ k, B i k
  have hL : 0 ≤ L := add_nonneg (add_nonneg hC hC)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hB i k)
  intro t ht p
  refine MathlibExt.Analysis.ODE.nonneg_of_integral_eq (K := L)
    (y := fun q r => y r q) (f := fun q r => F r q)
    hL (fun q => (continuous_apply q).comp_continuousOn hy) hy0 hF
    (fun q r hr => he r hr q) ?_ p ht
  intro q r hr hneg
  let N := ∑ j : Compartment K d, max (-y r j) 0
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ => le_max_right _ _
  have hN (p : Compartment K d) : -N ≤ y r p := by
    have h := Finset.single_le_sum (f := fun j => max (-y r j) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_univ p)
    linarith [h, le_max_left (-y r p) 0]
  have hp' (j : Fin K) : -(C + C) * N ≤ F r (j, none) := by
    obtain ⟨hs0, hsC, hu0, huC⟩ := hsc r hr j
    have hb (a v : ℝ) (ha : 0 ≤ a) (hac : a ≤ C) (hv : -N ≤ v) : -C * N ≤ a * v :=
      calc
        _ ≤ a * (-N) := by nlinarith [mul_nonneg (sub_nonneg.mpr hac) hN0]
        _ ≤ _ := mul_le_mul_of_nonneg_left hv ha
    rw [h1]
    linarith [hb _ _ hs0 hsC (hN (j, some first)), hb _ _ hu0 huC (hN (j, none))]
  have hL' : C + C ≤ L :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hB i k)
  obtain ⟨i, _ | k⟩ := q
  · exact (by nlinarith [mul_nonneg (sub_nonneg.mpr hL') hN0] : -(L * N) ≤ -(C + C) * N)
      |>.trans (hp' i)
  · have hsum : -(∑ j, β i j k * (C + C)) * N ≤ ∑ j, β i j k * F r (j, none) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      convert mul_le_mul_of_nonneg_left (hp' j) (hβ i j k) using 1
      ring
    have hprog : -(∑ l, |G l k|) * N ≤ ∑ l, G l k * y r (i, some l) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      by_cases h : 0 ≤ G j k
      · rw [abs_of_nonneg h]
        convert mul_le_mul_of_nonneg_left (hN (i, some j)) h using 1
        ring
      · have hj : j = k := Classical.not_not.mp (fun hne => h (hG j k hne))
        subst j
        exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hN0).trans
          (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) hneg.le)
    have hblk : B i k ≤ L :=
      ((Finset.single_le_sum (fun l _ => hB i l) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun l _ => hB j l)
          (Finset.mem_univ i))).trans (le_add_of_nonneg_left (add_nonneg hC hC))
    rw [h2]
    have h₁ := mul_le_mul_of_nonneg_right hblk hN0
    dsimp only [B] at h₁
    linarith

/-- Under the linearity and reachability assumptions, the infection-stage adjoint is
strictly below the susceptible adjoint before the horizon. Its derivative is nonnegative,
and the susceptible adjoint is negative with strictly positive derivative.  (evaluated along a solution `M.IsSolution` for an admissible control `M.IsControl` of an admissible model `M.IsAdmissible`, assuming a normalized multiplier, positive susceptible fractions, and strictly positive force of infection throughout the horizon) -/
theorem Model.IsMultiplier.linear_adjoint_signs
    {β : Fin K → Fin K → Fin d → ℝ} {c : Fin d → ℝ} {G : Fin d → Fin d → ℝ}
    {ψs r r' : ℝ → Fin K → ℝ} {ψx : ℝ → Fin K → Fin d → ℝ} {ψV lam : ℝ → ℝ}
    (hm : M.IsMultiplier u s x V 1 ψs ψx ψV lam r r')
    (hM : M.IsAdmissible) (hl : M.IsLinearData β c G)
    (hu : M.IsControl u) (hy : M.IsSolution u s x V)
    (hs : ∀ t ∈ Icc 0 M.horizon, ∀ i, 0 < s t i)
    (hf : ∀ i, ∀ t ∈ Icc 0 M.horizon, 0 < M.f i (x t)) :
    (∀ i, ∀ t ∈ Ico 0 M.horizon, ψx t i M.first < ψs t i ∧ ψs t i < 0) ∧
    (∀ i, ∀ t ∈ Ico 0 M.horizon, ∃ a,
      HasDerivWithinAt (fun τ => ψs τ i) a (Icc 0 M.horizon) t ∧ 0 < a) ∧
    (∀ i, ∀ t ∈ Ico 0 M.horizon, ∃ b,
      HasDerivWithinAt (fun τ => ψx τ i M.first) b (Icc 0 M.horizon) t ∧ 0 ≤ b) := by
  classical
  let T := M.horizon
  let I := Icc 0 T
  have hT : 0 ≤ T := horizon_nonneg M
  have h0 : 0 ∈ I := ⟨le_rfl, hT⟩
  have hh : T ∈ I := ⟨hT, le_rfl⟩
  have href (t : ℝ) (ht : t ∈ I) : T - t ∈ I :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  obtain ⟨hβ, hβPos, hc, hcPos, hG, hGPos, l, hlPos, hreach⟩ := hl
  obtain ⟨he, hF⟩ := adjoint_equation hM hy hm hs
  let q := fun t i => ψs t i - ψx t i M.first
  let p := fun t i => s t i * q t i
  let A := fun t i => q t i * M.f i (x t)
  let B := fun t i k =>
    (∑ j, β i j k * p t j) - (∑ l, G l k * ψx t i l) + M.n i * c k
  have hS (i : Fin K) : ContinuousOn (fun t => s t i) I :=
    (continuous_apply i).comp_continuousOn hy.1
  have hψs (i : Fin K) : ContinuousOn (fun t => ψs t i) I :=
    (continuous_apply i).comp_continuousOn hm.2.1
  have hψx (i : Fin K) (k : Fin d) : ContinuousOn (fun t => ψx t i k) I :=
    (continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn hm.2.2.1)
  have hq (i : Fin K) : ContinuousOn (fun t => q t i) I := (hψs i).sub (hψx i M.first)
  have hp (i : Fin K) : ContinuousOn (fun t => p t i) I := (hS i).mul (hq i)
  have hA (i : Fin K) : ContinuousOn (fun t => A t i) I :=
    (hq i).mul ((hM.2.1 i).continuous.comp_continuousOn hy.2.1)
  have hB (i : Fin K) (k : Fin d) : ContinuousOn (fun t => B t i k) I :=
    ((continuousOn_finsetSum _ fun j _ => (hp j).const_mul _).sub
      (continuousOn_finsetSum _ fun l _ => (hψx i l).const_mul _)).add continuousOn_const
  have hEs (t : ℝ) (ht : t ∈ I) (i : Fin K) :
      ψs t i = ψs 0 i + ∫ a in (0 : ℝ)..t, A a i := by
    have h := congrFun (he t ht) (i, none)
    rw [Pi.add_apply, integral_apply_state (subinterval hF.integrableOn_Icc h0 ht)] at h
    simpa [pack, adjointOp, adjointCost, evalState, A, q, mul_comm] using h
  have hEx (t : ℝ) (ht : t ∈ I) (i : Fin K) (k : Fin d) :
      ψx t i k = ψx 0 i k + ∫ a in (0 : ℝ)..t, B a i k := by
    have h := congrFun (he t ht) (i, some k)
    rw [Pi.add_apply, integral_apply_state (subinterval hF.integrableOn_Icc h0 ht)] at h
    change ψx t i k = ψx 0 i k + _ at h
    rw [h]
    congr 1
    apply intervalIntegral.integral_congr
    intro a ha
    simp only [adjointOp, adjointCost, fderiv_infection_linear hβ,
      fderiv_weighted_sum (fun y => hG y _), fderiv_weighted_sum hc, pack, Option.elim_none,
      Option.elim_some, evalState, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.proj_apply, B, p, q, one_mul]
    have hg_eq (j : Fin d) : (∑ l, G j l * (Pi.single k (1 : ℝ) : Fin d → ℝ) l) = G j k := by
      simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']
    have hc_eq : (∑ l, c l * (Pi.single k (1 : ℝ) : Fin d → ℝ) l) = c k := by
      simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']
    simp only [hg_eq, hc_eq]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by ring
  let H := fun t i => -(s t i * M.f i (x t) + u t i * s t i)
  let P := fun t i => -(s t i * B t i M.first + u t i * p t i)
  let N := fun t i k => (∑ j, β i j k * P t j) - ∑ l, G l k * B t i l
  obtain ⟨C, hC⟩ := hu.2.2
  have hU (y : ℝ → ℝ) (hy : ContinuousOn y I) (i : Fin K) :
      IntegrableOn (fun t => u t i * y t) I := by
    refine integrableOn_control_mul (v := fun t => u t i) ((measurable_pi_apply i).comp hu.1)
      hy (le_max_right C 0) fun t ht => ?_
    rw [Real.norm_of_nonneg (hu.2.1 t i)]
    exact (hC t ht i).trans (le_max_left _ _)
  have hHI (i : Fin K) : IntegrableOn (fun t => H t i) I :=
    (((hS i).mul ((hM.2.1 i).continuous.comp_continuousOn hy.2.1)).integrableOn_Icc.add
      (hU _ (hS i) i)).neg
  have hPI (i : Fin K) : IntegrableOn (fun t => P t i) I :=
    (((hS i).mul (hB i M.first)).integrableOn_Icc.add (hU _ (hp i) i)).neg
  have hNI (i : Fin K) (k : Fin d) : IntegrableOn (fun t => N t i k) I :=
    (integrable_finsetSum _ (fun j _ => (hPI j).const_mul _)).sub
      (integrable_finsetSum _ (fun l _ => (hB i l).integrableOn_Icc.const_mul _))
  have hEp (t : ℝ) (ht : t ∈ I) (i : Fin K) :
      p t i = p 0 i + ∫ r in (0 : ℝ)..t, P r i := by
    have heq (r : ℝ) (hr : r ∈ I) :
        q r i = q 0 i + ∫ v in (0 : ℝ)..r, A v i - B v i M.first := by
      rw [intervalIntegral.integral_sub (subinterval (hA i).integrableOn_Icc h0 hr)
        (subinterval (hB i M.first).integrableOn_Icc h0 hr)]
      dsimp [q]
      linarith [hEs r hr i, hEx r hr i M.first]
    have heq' (r : ℝ) (hr : r ∈ I) :
        s r i = s 0 i + ∫ v in (0 : ℝ)..r, H v i := by
      simpa only [H, intervalIntegral.integral_neg, ← sub_eq_add_neg] using (hy.2.2.2 r hr).1 i
    change s t i * q t i = s 0 i * q 0 i + _
    rw [product_primitive hT (hHI i)
      ((hA i).integrableOn_Icc.sub (hB i M.first).integrableOn_Icc) heq' heq ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp [H, A, P, p]
    ring
  have hEB (t : ℝ) (ht : t ∈ I) (i : Fin K) (k : Fin d) :
      B t i k = B 0 i k + ∫ r in (0 : ℝ)..t, N r i k := by
    have hP' (j : Fin K) := subinterval ((hPI j).const_mul (β i j k)) h0 ht
    have hB' (l : Fin d) := subinterval ((hB i l).integrableOn_Icc.const_mul (G l k)) h0 ht
    have hPsum := subinterval (integrable_finsetSum (Finset.univ : Finset (Fin K)) fun j _ =>
      (hPI j).const_mul (β i j k)) h0 ht
    have hBsum := subinterval (integrable_finsetSum (Finset.univ : Finset (Fin d)) fun l _ =>
      (hB i l).integrableOn_Icc.const_mul (G l k)) h0 ht
    simp only [B, N, intervalIntegral.integral_sub hPsum hBsum,
      intervalIntegral.integral_finsetSum (fun j _ => hP' j),
      intervalIntegral.integral_finsetSum (fun l _ => hB' l), intervalIntegral.integral_const_mul]
    simp_rw [hEp t ht, hEx t ht, mul_add, Finset.sum_add_distrib]
    ring
  let y := fun t => pack (p (T - t)) (B (T - t))
  let F := fun t => pack (fun i => -P (T - t) i) (fun i k => -N (T - t) i k)
  have hyc : ContinuousOn y I := by
    apply continuousOn_pi.mpr
    rintro ⟨i, _ | k⟩
    · exact (hp i).comp (continuous_const.sub continuous_id).continuousOn (fun t ht => href t ht)
    · exact (hB i k).comp (continuous_const.sub continuous_id).continuousOn (fun t ht => href t ht)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsT, hxT, _⟩ := hm
  have hpT (i : Fin K) : p T i = 0 := by simp [T, p, q, hsT, hxT]
  have hBT (i : Fin K) (k : Fin d) : B T i k = M.n i * c k := by simp [B, hpT, T, hxT]
  have hF' (a : Compartment K d) : IntegrableOn (fun t => F t a) I := by
    obtain ⟨i, _ | k⟩ := a
    · exact reverse_integrable hT (hPI i)
    · exact reverse_integrable hT (hNI i k)
  have hy0 (a : Compartment K d) : 0 ≤ y 0 a := by
    obtain ⟨i, _ | k⟩ := a
    · simp [y, pack, hpT]
    · simpa [y, pack, hBT] using mul_nonneg (hM.1 i).le (hcPos k)
  have heF (t : ℝ) (ht : t ∈ I) (a : Compartment K d) :
      y t a = y 0 a + ∫ v in (0 : ℝ)..t, F v a := by
    obtain ⟨i, _ | k⟩ := a
    · simpa only [y, F, pack, sub_zero, Option.elim_none] using terminal_primitive hT (hPI i)
        (a := p 0 i) (fun v hv => hEp v hv i) ht
    · simpa only [y, F, pack, sub_zero, Option.elim_some] using terminal_primitive hT (hNI i k)
        (a := B 0 i k) (fun v hv => hEB v hv i k) ht
  have h1 (t : ℝ) (i : Fin K) : F t (i, none) =
      s (T - t) i * y t (i, some M.first) + u (T - t) i * y t (i, none) := by
    simp [F, P, y, pack]
  have h2 (t : ℝ) (i : Fin K) (k : Fin d) : F t (i, some k) =
      (∑ j, β i j k * F t (j, none)) + ∑ l, G l k * y t (i, some l) := by
    simp only [F, y, pack, Option.elim_none, Option.elim_some, N, mul_neg, Finset.sum_neg_distrib]
    ring
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.1
  have hSU : ∃ B ≥ (0 : ℝ), ∀ t ∈ I, ∀ i,
      0 ≤ s (T - t) i ∧ s (T - t) i ≤ B ∧ 0 ≤ u (T - t) i ∧ u (T - t) i ≤ B := by
    refine ⟨max (max D C) 0, le_max_right _ _, fun t ht i => ⟨(hs _ (href t ht) i).le, ?_,
      hu.2.1 _ _, (hC _ (href t ht) i).trans ((le_max_right D C).trans (le_max_left _ _))⟩⟩
    calc
      _ ≤ ‖s (T - t) i‖ := le_abs_self _
      _ ≤ ‖s (T - t)‖ := norm_le_pi_norm _ _
      _ ≤ D := hD _ (href t ht)
      _ ≤ _ := (le_max_left D C).trans (le_max_left _ _)
  have hyPos := backward_adjoint_nonneg hβPos hGPos hSU hyc hy0 hF' heF h1 h2
  have hPPos (t : ℝ) (ht : t ∈ I) (i : Fin K) : 0 ≤ F t (i, none) := by
    rw [h1]
    exact add_nonneg (mul_nonneg (hs _ (href t ht) i).le (hyPos t ht _))
      (mul_nonneg (hu.2.1 _ i) (hyPos t ht _))
  have hdiag (t : ℝ) (ht : t ∈ I) (i : Fin K) (k : Fin d) :
      -(|G k k| * y t (i, some k)) ≤ F t (i, some k) := by
    rw [h2, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    have h := Finset.sum_nonneg fun j (hj : j ∈ Finset.univ.erase k) =>
      mul_nonneg (hGPos j k (Finset.ne_of_mem_erase hj)) (hyPos t ht (i, some j))
    have h' : 0 ≤ ∑ j, β i j k * F t (j, none) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hβPos i j k) (hPPos t ht j)
    nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le (G k k)) (hyPos t ht (i, some k))]
  have hBase (i : Fin K) (t : ℝ) (ht : t ∈ Ioc 0 T) : 0 < y t (i, some l) := by
    have ht' := Ioc_subset_Icc_self ht
    have h := MathlibExt.Analysis.ODE.le_mul_exp_of_integral_eq
      (y := fun r => -y r (i, some l)) (f := fun r => -F r (i, some l))
      (abs_nonneg _) (((continuous_apply (i, some l)).comp_continuousOn hyc).neg)
      (hF' (i, some l)).neg (fun r hr => by
        rw [intervalIntegral.integral_neg, heF r hr (i, some l)]
        ring)
      (fun r hr => by linarith [hdiag r hr i l]) ht'
    have hpos : 0 < y 0 (i, some l) := by
      simpa [y, pack, hBT] using mul_pos (hM.1 i) hlPos
    linarith [mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos)
      (Real.exp_pos (-|G l l| * (t - 0)))]
  have hstep (a b : Fin d) (hab : 0 < G b a)
      (hb : ∀ i t, t ∈ Ioc 0 T → 0 < y t (i, some b)) :
      ∀ i t, t ∈ Ioc 0 T → 0 < y t (i, some a) := by
    by_cases h : a = b
    · subst a
      exact hb
    intro i t ht
    refine strict_of_positive_forcing (κ := |G a a|) (g := fun v => G b a * y v (i, some b))
      (abs_nonneg _) ((continuous_apply (i, some a)).comp_continuousOn hyc)
      (fun v hv => hyPos v hv _) (hF' _) (fun v hv => heF v hv _)
      (((continuous_apply (i, some b)).comp_continuousOn hyc).const_mul _)
      (fun v hv => mul_nonneg hab.le (hyPos v hv _))
      (fun v hv => mul_pos hab (hb i v hv)) ?_ ht
    intro v hv
    change -(|G a a| * y v (i, some a)) + G b a * y v (i, some b) ≤ F v (i, some a)
    rw [h2, ← Finset.sum_erase_add _ _ (Finset.mem_univ a),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ b⟩)]
    have hnonneg := Finset.sum_nonneg fun j (hj : j ∈ (Finset.univ.erase a).erase b) =>
      mul_nonneg (hGPos j a (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)))
        (hyPos v hv (i, some j))
    have hsrc : 0 ≤ ∑ j, β i j a * F v (j, none) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hβPos i j a) (hPPos v hv j)
    nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le (G a a)) (hyPos v hv (i, some a))]
  have hReach (k : Fin d) (hr : Relation.ReflTransGen (fun a b => 0 < G b a) k l) :
      ∀ i t, t ∈ Ioc 0 T → 0 < y t (i, some k) := by
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact hBase
    | head hab _ ih => exact hstep _ _ hab ih
  have hfirst := hReach M.first hreach
  have hpPos (t : ℝ) (ht : t ∈ Ioc 0 T) (i : Fin K) : 0 < y t (i, none) := by
    refine strict_of_positive_forcing (κ := 0)
      (g := fun v => s (T - v) i * y v (i, some M.first)) le_rfl
      ((continuous_apply (i, none)).comp_continuousOn hyc)
      (fun v hv => hyPos v hv _) (hF' _) (fun v hv => heF v hv _)
      (((hS i).comp (continuous_const.sub continuous_id).continuousOn
        (fun v hv => href v hv)).mul ((continuous_apply (i, some M.first)).comp_continuousOn hyc))
      (fun v hv => mul_nonneg (hs _ (href v hv) i).le (hyPos v hv _))
      (fun v hv => mul_pos (hs _ (href v (Ioc_subset_Icc_self hv)) i) (hfirst i v hv)) ?_ ht
    intro v hv
    rw [zero_mul, neg_zero, zero_add, h1]
    exact le_add_of_nonneg_right (mul_nonneg (hu.2.1 _ i) (hyPos v hv _))
  have hqPos (i : Fin K) (t : ℝ) (ht : t ∈ Ico 0 T) : 0 < q t i := by
    have h := hpPos (T - t) ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩ i
    have h' : 0 < s t i * q t i := by simpa [y, p, pack] using h
    exact pos_of_mul_pos_right h' (hs t (Ico_subset_Icc_self ht) i).le
  have hd (i : Fin K) (t : ℝ) (ht : t ∈ I) :=
    derivative_of_primitive hT (hA i) (fun r hr => hEs r hr i) ht
  have hmono (i : Fin K) : StrictMonoOn (fun t => ψs t i) I := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (hψs i)
      (fun t ht => (hd i t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    rw [show interior I = Ioo 0 T by exact interior_Icc] at ht
    exact mul_pos (hqPos i t ⟨ht.1.le, ht.2⟩) (hf i t (Ioo_subset_Icc_self ht))
  refine ⟨fun i t ht => ?_, fun i t ht => ?_, fun i t ht => ?_⟩
  · exact ⟨sub_pos.mp (hqPos i t ht), (hsT i) ▸ hmono i (Ico_subset_Icc_self ht) hh ht.2⟩
  · exact ⟨A t i, hd i t (Ico_subset_Icc_self ht),
      mul_pos (hqPos i t ht) (hf i t (Ico_subset_Icc_self ht))⟩
  · have hZ := hyPos (T - t) (href t (Ico_subset_Icc_self ht)) (i, some M.first)
    exact ⟨B t i M.first, derivative_of_primitive hT (hB i M.first)
      (fun r hr => hEx r hr i M.first) (Ico_subset_Icc_self ht), by simpa [y, pack] using hZ⟩

end MathlibExt.Biology.Epidemiology.WeeklyBangBangVaccination

namespace WantedExt.Biology.Epidemiology.WeeklyBangBangVaccinationWanted

open MeasureTheory Set
open MathlibExt.Biology.Epidemiology.WeeklyBangBangVaccination

variable {K d : ℕ}

/-- **Weekly bang-bang structure of optimal vaccination with linear costs and supply
constraints** (Moschen and Aronna). For the metapopulation vaccination model `M` with
admissible data, susceptible initial fractions `s₀ > 0` and nonnegative initial stages `x₀`:

1. (Proposition 1) Every admissible control has exactly one trajectory on `[0, T]` from the
   given initial state; it stays in the nonnegative orthant, and its susceptible fractions are
   bounded below by positive constants `lᵢ`.
2. (Proposition 2) If the susceptible fractions of the admissible processes have a common
   positive lower bound, as the proof of Proposition 2 uses at (4), then the problem (7) has a
   global minimiser.
3. (Proposition 3) If `Dε > 0` on `[0, T]`, as the proof of Proposition 3 uses, then every
   Pontryagin multiplier of an optimal process is normal: `λ₀ > 0`.
4. (Lemma 1, Theorems 1 and 2) Assume in addition the source's Assumption 1: `fⱼ`, `f₀` and `g`
   are linear with `βᵢⱼ ≥ 0`, `∇f₀ ≥ 0` and `Dg` Metzler, and vaccination reaches a
   cost-bearing stage. Let `(s, x, V, u)` be an optimal process with `fᵢ(x(t)) > 0`, and let
   `(ψˢ, ψˣ, ψⱽ, λ, r, r')` be a normalized multiplier of it (`λ₀ = 1`). Then:
   * (Lemma 1, shadow prices) `ψ₁^{x⁽ⁱ⁾}(t) < ψᵢˢ(t) < 0`, `ψ̇ᵢˢ(t) > 0` and
     `ψ̇₁^{x⁽ⁱ⁾}(t) ≥ 0` for every `t ∈ [0, T)`: a newly infected individual costs more than a
     susceptible one, and both shadow prices relax towards zero.
   * (Theorem 1, no singular arcs) On a week window `W_{w,ε}` there is no open interval on
     which `0 < uᵢ s⁽ⁱ⁾ < vᵢᵐᵃˣ` almost everywhere, so each group is vaccinated either at full
     capacity or not at all.
   * (Theorem 2, one switch per week) On each week window there is a switching time `τ` with
     `uᵢ s⁽ⁱ⁾ = vᵢᵐᵃˣ` almost everywhere before `τ` and `uᵢ = 0` almost everywhere from `τ` on,
     and `τ` is at or before every time of the window at which the stock is exhausted
     (`V = Dε`). So vaccination that happens during a week started at the beginning of the
     week, once it stops it stays off for the rest of the week, and it stops as soon as the
     stock is exhausted.

The source states Propositions 2 and 3 without these hypotheses; its proofs use them.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025),
Propositions 1-3, Lemma 1, Theorem 1 and Theorem 2; published as IEEE Control Systems Letters 9
(2025), 492-497, <https://doi.org/10.1109/lcsys.2025.3575227>. -/
public theorem weekly_bang_bang_optimal_vaccination (M : Model K d) (hM : M.IsAdmissible)
    (s₀ : Fin K → ℝ) (x₀ : Fin K → Fin d → ℝ) (hs₀ : ∀ i, 0 < s₀ i) (hx₀ : ∀ i k, 0 ≤ x₀ i k) :
    (∀ u, M.IsControl u →
        (∃ s x V, M.IsSolution u s x V ∧ (∀ i, s 0 i = s₀ i) ∧ (∀ i k, x 0 i k = x₀ i k) ∧
          V 0 = 0) ∧
        ∀ s x V, M.IsSolution u s x V → (∀ i, s 0 i = s₀ i) → (∀ i k, x 0 i k = x₀ i k) →
          V 0 = 0 →
          (∀ t ∈ Icc 0 M.horizon, (∀ i, 0 ≤ s t i) ∧ (∀ i k, 0 ≤ x t i k) ∧ 0 ≤ V t) ∧
            (∃ l : Fin K → ℝ, (∀ i, 0 < l i) ∧ ∀ t ∈ Icc 0 M.horizon, ∀ i, l i ≤ s t i) ∧
            ∀ s' x' V', M.IsSolution u s' x' V' → (∀ i, s' 0 i = s₀ i) →
              (∀ i k, x' 0 i k = x₀ i k) → V' 0 = 0 →
              ∀ t ∈ Icc 0 M.horizon,
                (∀ i, s t i = s' t i) ∧ (∀ i k, x t i k = x' t i k) ∧ V t = V' t) ∧
    ((∃ l : Fin K → ℝ, (∀ i, 0 < l i) ∧ ∀ u s x V, M.IsProcess s₀ x₀ u s x V →
        ∀ t ∈ Icc 0 M.horizon, ∀ i, l i ≤ s t i) →
      ∃ u s x V, M.IsOptimalProcess s₀ x₀ u s x V) ∧
    ((∀ t ∈ Icc 0 M.horizon, 0 < M.Dsmooth t) →
      ∀ u s x V lam₀ ψs ψx ψV lam r r', M.IsOptimalProcess s₀ x₀ u s x V →
        M.IsMultiplier u s x V lam₀ ψs ψx ψV lam r r' → 0 < lam₀) ∧
    ∀ β c G, M.IsLinearData β c G →
      ∀ u s x V ψs ψx ψV lam r r', M.IsOptimalProcess s₀ x₀ u s x V →
        M.IsMultiplier u s x V 1 ψs ψx ψV lam r r' →
        (∀ i, ∀ t ∈ Icc 0 M.horizon, 0 < M.f i (x t)) →
        (∀ i, ∀ t ∈ Ico 0 M.horizon, ψx t i M.first < ψs t i ∧ ψs t i < 0) ∧
        (∀ i, ∀ t ∈ Ico 0 M.horizon, ∃ a,
          HasDerivWithinAt (fun τ => ψs τ i) a (Icc 0 M.horizon) t ∧ 0 < a) ∧
        (∀ i, ∀ t ∈ Ico 0 M.horizon, ∃ b,
          HasDerivWithinAt (fun τ => ψx τ i M.first) b (Icc 0 M.horizon) t ∧ 0 ≤ b) ∧
        (∀ i w, w < M.weeks → ∀ t₁ t₂ : ℝ, t₁ < t₂ → Ioo t₁ t₂ ⊆ M.weekWindow w →
          ¬∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
            0 < u t i * s t i ∧ u t i * s t i < M.vmax i) ∧
        ∀ i w, w < M.weeks → ∃ τ ∈ M.weekWindow w,
          (∀ᵐ t ∂volume.restrict (M.weekWindow w ∩ Iio τ), u t i * s t i = M.vmax i) ∧
          (∀ᵐ t ∂volume.restrict (M.weekWindow w ∩ Ici τ), u t i = 0) ∧
          ∀ t ∈ M.weekWindow w, V t = M.Dsmooth t → τ ≤ t
    := by
  have susceptible_pos {u s : ℝ → Fin K → ℝ} {x : ℝ → Fin K → Fin d → ℝ} {V : ℝ → ℝ}
      (hp : M.IsProcess s₀ x₀ u s x V) :
      ∀ t ∈ Icc 0 M.horizon, ∀ i, 0 < s t i := by
    obtain ⟨l, hl, hle⟩ := hp.2.1.exists_susceptible_lowerBound hM hp.1
      (fun i => hp.2.2.1 i ▸ hs₀ i)
    exact fun t ht i => (hl i).trans_le (hle t ht i)
  refine ⟨M.trajectory_exists_unique hM s₀ x₀ hs₀ hx₀,
    M.optimal_process_exists hM s₀ x₀ hs₀ hx₀, ?_, ?_⟩
  · intro hD u s x V lam₀ ψs ψx ψV lam r r' hp hm
    exact hm.normal_of_supply_pos hM hp.1 (susceptible_pos hp.1) hD
  · intro β c G hl u s x V ψs ψx ψV lam r r' hp hm hf
    have hs := susceptible_pos hp.1
    obtain ⟨horder, hderiv, hderiv'⟩ := hm.linear_adjoint_signs hM hl hp.1.1 hp.1.2.1 hs hf
    have hmono (i : Fin K) : StrictMonoOn (fun t => ψs t i) (Icc 0 M.horizon) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((continuous_apply i).comp_continuousOn hm.2.1) ?_
      intro t ht
      rw [interior_Icc] at ht
      obtain ⟨a, ha, hpos⟩ := hderiv i t ⟨ht.1.le, ht.2⟩
      rwa [(ha.hasDerivAt (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)).deriv]
    have hswitch (i : Fin K) (w : ℕ) (hw : w < M.weeks) :
        ∃ τ ∈ M.weekWindow w,
          (∀ᵐ t ∂volume.restrict (M.weekWindow w ∩ Iio τ), u t i * s t i = M.vmax i) ∧
          (∀ᵐ t ∂volume.restrict (M.weekWindow w ∩ Ici τ), u t i = 0) ∧
          ∀ t ∈ M.weekWindow w, V t = M.Dsmooth t → τ ≤ t := by
      have hε := hM.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hw' : (w : ℝ) + 1 ≤ M.weeks := by exact_mod_cast hw
      have hsub : M.weekWindow w ⊆ Icc 0 M.horizon := by
        apply Icc_subset_Icc
        · positivity
        · unfold Model.horizon
          linarith
      exact M.weekly_switch_of_strictMono hM hp.1 hm hs i w hw ((hmono i).mono hsub)
    refine ⟨horder, hderiv, hderiv', ?_, hswitch⟩
    intro i w hw t₁ t₂ hlt hsub
    obtain ⟨τ, _, hbefore, hafter, _⟩ := hswitch i w hw
    exact M.no_singular_arc_of_weekly_switch i w τ hbefore hafter hlt hsub

end WantedExt.Biology.Epidemiology.WeeklyBangBangVaccinationWanted
