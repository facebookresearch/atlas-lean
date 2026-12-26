/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.InputToStateStability.Estimate
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global solutions for essentially bounded disturbances

First solve a bounded Lipschitz equation by a weighted contraction on bounded continuous
functions. A nonnegative cutoff of the original field has these properties and preserves
the required sublevel bound. Its solution therefore satisfies the original equation
almost everywhere. The integral equation transfers as well.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory InnerProductSpace Metric WantedExt.Physics
open scoped ContDiff Interval NNReal

namespace InputToStateStability

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {V : EuclideanSpace ℝ (Fin n) → ℝ}

open BoundedContinuousFunction

/-- Integrating an exponential majorant costs the inverse growth rate. -/
theorem weighted_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {a M t : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (h : ∀ᵐ s ∂volume, s ∈ Ioc 0 t → ‖F s‖ ≤ M * Real.exp (a * s)) :
    (Real.exp (a * t))⁻¹ * ‖∫ s in (0 : ℝ)..t, F s‖ ≤ M / a := by
  apply (inv_mul_le_iff₀ (Real.exp_pos (a * t))).mpr
  have he : Continuous (fun s : ℝ => M * Real.exp (a * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  apply (intervalIntegral.norm_integral_le_of_norm_le ht h
    (he.intervalIntegrable 0 t)).trans
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ ha.ne',
    smul_eq_mul, integral_exp, mul_zero, Real.exp_zero]
  calc
    M * (a⁻¹ * (Real.exp (a * t) - 1)) ≤ M * (a⁻¹ * Real.exp (a * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
        (inv_nonneg.mpr ha.le)) hM
    _ = Real.exp (a * t) * (M / a) := by rw [div_eq_mul_inv]; ring

/-- Solve a bounded integral equation by a contraction in exponential weights. -/
theorem weighted_picard {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : ℝ≥0} (x₀ : E) {a M : ℝ} (ha : (K : ℝ) < a) (hM : 0 ≤ M)
    (F : (ℝ →ᵇ E) → ℝ → E) (hi : ∀ y, LocallyIntegrable (F y) volume)
    (hb : ∀ y s, ‖F y s‖ ≤ M)
    (hl : ∀ y z s, dist (F y s) (F z s) ≤ (K : ℝ) * Real.exp (a * s) * dist y z) :
    ∃ y : ℝ →ᵇ E, ∀ t : ℝ, 0 ≤ t →
      Real.exp (a * t) • y t = x₀ + ∫ s in (0 : ℝ)..t, F y s := by
  have hp : 0 < a := K.coe_nonneg.trans_lt ha
  have hi' (y : ℝ →ᵇ E) (s t : ℝ) : IntervalIntegrable (F y) volume s t :=
    intervalIntegrable_iff.mpr <|
      ((hi y).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  let P : ℝ → ℝ := fun t => max 0 t
  let U (y : ℝ →ᵇ E) (t : ℝ) :=
    (Real.exp (a * P t))⁻¹ • (x₀ + ∫ s in (0 : ℝ)..P t, F y s)
  have hc (y : ℝ →ᵇ E) : Continuous (U y) := by
    have hP : Continuous P := continuous_const.max continuous_id
    have he : Continuous (fun t => Real.exp (a * P t)) :=
      Real.continuous_exp.comp (continuous_const.mul hP)
    exact (he.inv₀ fun _ => (Real.exp_pos _).ne').smul
      (continuous_const.add ((intervalIntegral.continuous_primitive (hi' y) 0).comp hP))
  have hU (y : ℝ →ᵇ E) (t : ℝ) : ‖U y t‖ ≤ ‖x₀‖ + M / a := by
    have hP : 0 ≤ P t := le_max_left _ _
    have h1 : 1 ≤ Real.exp (a * P t) := Real.one_le_exp (mul_nonneg hp.le hP)
    have hn : 0 ≤ (Real.exp (a * P t))⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
    unfold U
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hn).trans
    rw [mul_add]
    apply add_le_add (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1))
    apply weighted_integral hp hM hP
    filter_upwards with s hs
    exact (hb y s).trans (le_mul_of_one_le_right hM (Real.one_le_exp (mul_nonneg hp.le hs.1.le)))
  let B := fun y => ofNormedAddCommGroup (U y) (hc y) (‖x₀‖ + M / a) (hU y)
  let k : ℝ≥0 := ⟨K / a, div_nonneg K.coe_nonneg hp.le⟩
  have hB : ContractingWith k B := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact NNReal.coe_lt_coe.mp ((div_lt_one hp).mpr ha)
    intro y z
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro t
    change dist (U y t) (U z t) ≤ (K : ℝ) / a * dist y z
    have hP : 0 ≤ P t := le_max_left _ _
    have hn : 0 ≤ (Real.exp (a * P t))⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
    unfold U
    rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hn, ← intervalIntegral.integral_sub (hi' y 0 (P t)) (hi' z 0 (P t)),
      div_mul_eq_mul_div]
    apply weighted_integral hp (mul_nonneg K.coe_nonneg dist_nonneg) hP
    filter_upwards with s _
    rw [← dist_eq_norm, mul_right_comm]
    exact hl _ _ _
  let y := ContractingWith.fixedPoint B hB
  have hy : B y = y := hB.fixedPoint_isFixedPt
  refine ⟨y, ?_⟩
  intro t ht
  have heq : U y t = y t := congrArg (fun z : ℝ →ᵇ E => z t) hy
  rw [← heq]
  unfold U P
  rw [max_eq_right ht, smul_inv_smul₀ (Real.exp_pos _).ne']

variable {x₀ : EuclideanSpace ℝ (Fin n)} {d : ℝ → EuclideanSpace ℝ (Fin m)}
  {x : ℝ → EuclideanSpace ℝ (Fin n)}

private lemma solution_change {F : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : x 0 = x₀) (hc : ContinuousOn x (Ici 0))
    (hi : ∀ T ∈ Ici (0 : ℝ), IntegrableOn F (Ioc 0 T) volume)
    (he : ∀ t ∈ Ici (0 : ℝ), x t = x₀ + ∫ s in (0 : ℝ)..t, F s)
    (ho : ∀ᵐ t ∂(volume.restrict (Ici 0)), HasDerivAt x (F t) t)
    (hF : ∀ᵐ t ∂volume, 0 ≤ t → F t = f (x t, d t)) :
    IsCaratheodorySolution f x₀ d x := by
  refine ⟨hx, hc, ?_, ?_, ?_⟩
  · intro T hT
    apply (hi T hT).congr_fun_ae
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [hF] with t ht hI
    exact ht hI.1.le
  · intro t ht
    rw [he t ht]
    congr 1
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le ht]
    filter_upwards [hF] with s hs hI
    exact hs hI.1.le
  · apply (ae_restrict_iff' measurableSet_Ici).mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp ho, hF] with t ht hFt hI
    rw [← hFt hI]
    exact ht hI

private lemma bounded_lipschitz_solution {K : ℝ≥0} (hf : LipschitzWith K f)
    {M : ℝ} (hb : ∀ p, ‖f p‖ ≤ M) (x₀ : EuclideanSpace ℝ (Fin n))
    (hd : AEStronglyMeasurable d (volume.restrict (Ici 0))) :
    ∃ x, IsCaratheodorySolution f x₀ d x := by
  let a := (K : ℝ) + 1
  let D := (Ici (0 : ℝ)).indicator d
  let F (y : ℝ →ᵇ EuclideanSpace ℝ (Fin n)) (s : ℝ) :=
    f (Real.exp (a * s) • y s, D s)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hD : AEStronglyMeasurable D volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr hd
  have hi (y : ℝ →ᵇ EuclideanSpace ℝ (Fin n)) : LocallyIntegrable (F y) volume := by
    have hc : Continuous (fun s => Real.exp (a * s) • y s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul y.continuous
    apply (locallyIntegrable_const M).mono
      (hf.continuous.comp_aestronglyMeasurable (hc.aestronglyMeasurable.prodMk hD))
    exact .of_forall fun _ => (hb _).trans (le_abs_self M)
  have hl (y z : ℝ →ᵇ EuclideanSpace ℝ (Fin n)) (s : ℝ) :
      dist (F y s) (F z s) ≤ (K : ℝ) * Real.exp (a * s) * dist y z := by
    unfold F
    apply (hf.dist_le_mul _ _).trans
    rw [Prod.dist_eq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    simp only [dist_self, max_eq_left dist_nonneg]
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (dist_coe_le_dist s) (Real.exp_pos _).le
  have ha : (K : ℝ) < a := lt_add_one _
  obtain ⟨y, hy⟩ := weighted_picard x₀ ha hM F hi (fun _ _ => hb _) hl
  let x := fun t => x₀ + ∫ s in (0 : ℝ)..t, F y s
  have hi' (s t : ℝ) : IntervalIntegrable (F y) volume s t :=
    intervalIntegrable_iff.mpr <|
      ((hi y).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hc : Continuous x :=
    continuous_const.add (intervalIntegral.continuous_primitive hi' 0)
  refine ⟨x, solution_change (F := F y) (by simp [x]) hc.continuousOn
    (fun T _ => (hi' 0 T).1) (fun _ _ => rfl) ?_ ?_⟩
  · apply (ae_restrict_iff' measurableSet_Ici).mpr
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (hi y)] with t ht _
    exact (ht 0).const_add x₀
  · filter_upwards with t ht
    unfold F D
    rw [indicator_of_mem (show t ∈ Ici 0 from ht), hy t ht]

/-- A nonnegative smooth cutoff preserves nonincrease outside the input-dependent
sublevel. The resulting trajectory stays in the region where the cutoff is one a.e. -/
theorem lyapunov_global_solution (hf : ContDiff ℝ 1 f) (h : IsISSLyapunov f V)
    (x₀ : EuclideanSpace ℝ (Fin n)) (d : ℝ → EuclideanSpace ℝ (Fin m))
    (hd : MemLp d ⊤ (volume.restrict (Ici 0))) :
    ∃ x, IsCaratheodorySolution f x₀ d x := by
  obtain ⟨hv, _, a₁, a₂, a₃, χ, ha₁, ha₂, ha₃, hχ, hbnd, hdecay⟩ := h
  obtain ⟨b, hb, hright⟩ := classKInf_inverse ha₁
  let D := (eLpNorm d ⊤ (volume.restrict (Ici 0))).toReal
  let r := max ‖x₀‖ (χ D)
  have hr : 0 ≤ r := (norm_nonneg _).trans (le_max_left _ _)
  have hL := ha₂.1.2.2.2 _ hr
  have hinit : V x₀ ≤ a₂ r := (hbnd _).2.trans
    (ha₂.1.2.1.monotoneOn (norm_nonneg _) hr (le_max_left _ _))
  let R := max (b (a₂ r)) D + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos
    ((hb.2.2.2 _ hL).trans (le_max_left _ _)) one_pos
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    ⟨R, R + 1, hR, lt_add_one _⟩
  let g := fun p => φ p • f p
  have hg : ContDiff ℝ 1 g := φ.contDiff.smul hf
  have hcg : HasCompactSupport g := φ.hasCompactSupport.smul_right (f' := f)
  obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hcg one_ne_zero
  obtain ⟨M, hM⟩ := hcg.exists_bound_of_continuous hg.continuous
  obtain ⟨x, hx⟩ := bounded_lipschitz_solution hK hM x₀ hd.aestronglyMeasurable
  have hgdecay : ∀ x d, χ ‖d‖ ≤ ‖x‖ → ⟪gradient V x, g (x, d)⟫_ℝ ≤ -(0 : ℝ) := by
    intro x d hxd
    unfold g
    rw [real_inner_smul_right, neg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos φ.nonneg
      ((hdecay x d hxd).trans (neg_nonpos.mpr (ha₃.1.2.2.2 _ (norm_nonneg _))))
  have hbound (T : ℝ) (hT : 0 ≤ T) : ‖x T‖ ≤ b (a₂ r) := by
    have hode : ∀ᵐ t ∂volume, t ∈ Ioc 0 T → HasDerivAt x (g (x t, d t)) t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hx.2.2.2.2] with t ht hI
      exact ht hI.1.le
    have he := energy_bound (a₃ := fun _ => 0) hv ha₂.1 monotoneOn_const hχ
      (fun z => (hbnd z).2) hgdecay hT hr le_rfl (trajectory_ac hx hT) hode
      (norm_input_ae hd) (le_max_right ‖x₀‖ (χ D))
    rw [hx.1, mul_zero, sub_zero, max_eq_left hinit] at he
    by_contra! h
    have hlt := ha₁.1.2.1 (hb.2.2.2 _ hL) (norm_nonneg _) h
    rw [hright _ hL] at hlt
    exact hlt.not_ge ((hbnd _).1.trans he)
  refine ⟨x, solution_change hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2 ?_⟩
  filter_upwards [norm_input_ae hd] with t hdt ht
  have hp : (x t, d t) ∈ closedBall 0 φ.rIn := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact (max_le_max (hbound t ht) (hdt ht)).trans (le_add_of_nonneg_right zero_le_one)
  unfold g
  rw [φ.one_of_mem_closedBall hp, one_smul]

/-- Smooth Lyapunov inequalities imply ISS with global solutions for all admissible inputs. -/
theorem lyapunov_to_iss (hf : ContDiff ℝ 1 f) (h : ∃ V, IsISSLyapunov f V) :
    IsInputToStateStable f := by
  obtain ⟨V, hV⟩ := h
  exact lyapunov_to_iss_of_global_existence hV (lyapunov_global_solution hf hV)

end InputToStateStability
