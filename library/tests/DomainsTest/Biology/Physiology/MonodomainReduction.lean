/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.MonodomainReduction
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for the monodomain reduction

All tests use the unit ball `B` of `ℝ³`, whose outer unit normal is `x ↦ x` (`unitBall_normal`),
the time interval `(0,1)` and the capacitance `cm = 1`.

* Classical Neumann: for `M_i = M_e = 1`, the potentials `ui = t + (1 - |x|²)² / 2` and
  `ue = -(1 - |x|²)² / 2` solve the bidomain equations with `h = 0` and `Iapp = 7 - 10 |x|²`,
  without flux through the boundary. The theorem gives the monodomain solution
  `v = t + (1 - |x|²)²`.
* Classical Dirichlet: for `M_i = M_e = 1`, the potentials `ui = 1 - |x|²` and `ue = |x|² - 1` solve
  the bidomain equations with `h = 0` and `Iapp = 6`, and vanish on the boundary. The theorem gives
  the monodomain solution `v = 2 (1 - |x|²)`, which is not zero.
* Weak Neumann: for `M_i = 1` and `M_e = 2`, the constant potentials `ui = 1` and `ue = 0` solve
  the weak bidomain equations with `h = 0`, `Iapp = 0` and `v₀ = 1`, so the constant value of
  `ui + λ ue` need not be `0`.
* Weak Dirichlet: when `M_i = M_e = 1`, the solutions of the bidomain model satisfy `ui = -ue`.
-/

namespace DomainsTest.Biology.Physiology.MonodomainReduction

open MeasureTheory Filter Set Metric
open scoped Topology ContDiff RealInnerProductSpace
open WantedExt.Biology.BidomainModelWanted
open Domains.Biology.Physiology.MonodomainReduction
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On MemH1On)

/-- The open unit ball of `ℝ³`. -/
noncomputable abbrev B : Set Space := ball 0 1

theorem gradient_norm_sq (c d : ℝ) (x : Space) :
    gradient (fun y : Space => c * ‖y‖ ^ 2 + d) x = (2 * c) • x := by
  have h : HasFDerivAt (fun y : Space => c * ‖y‖ ^ 2 + d) (c • (2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul c).add_const d
  refine ext_inner_left ℝ fun w => ?_
  rw [real_inner_comm, inner_gradient_left, h.fderiv]
  simp [real_inner_comm, inner_smul_right]
  ring

theorem unitBall_normal : IsOuterUnitNormal B id := by
  intro p hp
  have hp1 : ‖p‖ = 1 := by
    rwa [frontier_ball (0 : Space) one_ne_zero, mem_sphere_zero_iff_norm] at hp
  have hg : gradient (fun x : Space => 1 * ‖x‖ ^ 2 + -1) p = (2 : ℝ) • p := by
    rw [gradient_norm_sq, mul_one]
  refine ⟨fun x => 1 * ‖x‖ ^ 2 + -1, ⟨by simp [hp1],
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const).contDiffAt, fun h => ?_,
    .of_forall fun x => ?_⟩, .of_forall fun x => ?_, ?_⟩
  · have h1 : gradient (fun x : Space => 1 * ‖x‖ ^ 2 + -1) p = 0 := by rw [gradient, h, map_zero]
    rw [hg] at h1
    have h2 : p = 0 := (smul_eq_zero.1 h1).resolve_left two_ne_zero
    simp [h2] at hp1
  · rw [frontier_ball (0 : Space) one_ne_zero, mem_sphere_zero_iff_norm]
    constructor
    · intro hx
      simp [hx]
    · intro hx
      exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).1 (by linarith)
  · rw [mem_ball_zero_iff]
    show ‖x‖ < 1 ↔ 1 * ‖x‖ ^ 2 + -1 < 0
    rw [one_mul, ← sub_eq_add_neg, sub_neg, sq_lt_one_iff₀ (norm_nonneg x)]
  · rw [hg, norm_smul, hp1, smul_smul]
    simp

/-! ### Classical solutions -/

/-- The conductivities `M_i = 1` and `M_e = a`. -/
noncomputable def scalarM (a : ℝ) : Fin 2 → SpaceTime → Tensor := ![fun _ => 1, fun _ => a • 1]

theorem tensorApply_smul_one (a : ℝ) (ξ : Space) : tensorApply (a • 1) ξ = a • ξ := by
  ext l
  simp [tensorApply, Matrix.one_apply]

theorem scalarM_coercive (a : ℝ) (z : SpaceTime) (ξ : Space) :
    1 * ‖ξ‖ ^ 2 ≤ inner ℝ (tensorApply (scalarM a 0 z) ξ) ξ := by
  have h : tensorApply (scalarM a 0 z) ξ = ξ := by
    simpa [scalarM] using tensorApply_smul_one 1 ξ
  rw [h, real_inner_self_eq_norm_sq, one_mul]

-- The flux of the potential `c |x|² + d`, which does not depend on time.
theorem flux_radial (a c d t : ℝ) (j : Fin 2) :
    flux (scalarM a j) (fun z => c * ‖z.2‖ ^ 2 + d) t = fun x => (![1, a] j * (2 * c)) • x := by
  funext x
  fin_cases j
  · have h := tensorApply_smul_one 1 ((2 * c) • x)
    simp only [one_smul] at h
    simp [flux, scalarM, gradient_norm_sq, h]
  · simp [flux, scalarM, gradient_norm_sq, tensorApply_smul_one, smul_smul]

/-- The potentials `s + c (1 - |x|²)²`, whose gradient vanishes on the boundary of the ball. -/
theorem hasFDerivAt_insulated (c s : ℝ) (x : Space) :
    HasFDerivAt (fun y : Space => s + c * (1 - ‖y‖ ^ 2) ^ 2)
      ((-4 * c * (1 - ‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have h := ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).pow 2).const_mul
    c).const_add s
  refine h.congr_fderiv ?_
  ext w
  simp
  ring

theorem flux_insulated (c t : ℝ) (f : ℝ → ℝ) (j : Fin 2) :
    flux (scalarM 1 j) (fun z => f z.1 + c * (1 - ‖z.2‖ ^ 2) ^ 2) t =
      fun x => (-4 * c * (1 - ‖x‖ ^ 2)) • x := by
  funext x
  have hM : scalarM 1 j (t, x) = (1 : ℝ) • 1 := by fin_cases j <;> simp [scalarM]
  have hg : gradient (fun y : Space => f t + c * (1 - ‖y‖ ^ 2) ^ 2) x =
      (-4 * c * (1 - ‖x‖ ^ 2)) • x := by
    refine ext_inner_left ℝ fun w => ?_
    rw [real_inner_comm, inner_gradient_left, (hasFDerivAt_insulated c (f t) x).fderiv]
    simp [real_inner_comm, inner_smul_right]
  rw [flux, hM, tensorApply_smul_one, one_smul]
  exact hg

theorem divergence_insulated (b : ℝ) (x : Space) :
    DifferentiableAt ℝ (fun y : Space => (b * (1 - ‖y‖ ^ 2)) • y) x ∧
      ∑ l, fderiv ℝ (fun y : Space => (b * (1 - ‖y‖ ^ 2)) • y) x (EuclideanSpace.single l 1) l =
        b * (3 - 5 * ‖x‖ ^ 2) := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).const_mul b).fun_smul
    (hasFDerivAt_id x)
  refine ⟨h.differentiableAt, ?_⟩
  have h1 : fderiv ℝ (fun y : Space => (b * (1 - ‖y‖ ^ 2)) • y) x = _ := h.fderiv
  rw [h1, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three, EuclideanSpace.inner_single_right]
  ring

/-- The Neumann solution `ui = t + (1 - |x|²)² / 2`, `ue = -(1 - |x|²)² / 2`. -/
theorem neumann_solution : IsClassicalBidomainSolution B 1 1 (scalarM 1) 0
    (fun z => 7 - 10 * ‖z.2‖ ^ 2) (fun z => z.1 + 1 / 2 * (1 - ‖z.2‖ ^ 2) ^ 2)
    (fun z => 0 + -1 / 2 * (1 - ‖z.2‖ ^ 2) ^ 2) (fun z => z.1 + 1 * (1 - ‖z.2‖ ^ 2) ^ 2) := by
  have hv (t : ℝ) (x : Space) : HasDerivAt (fun s : ℝ => s + 1 * (1 - ‖x‖ ^ 2) ^ 2) 1 t :=
    (hasDerivAt_id t).add_const _
  refine ⟨fun t _ x _ => by ring, fun t _ x _ => ⟨(hv t x).differentiableAt,
    (hasFDerivAt_insulated _ _ x).differentiableAt, ?_⟩, fun t _ x _ =>
      ⟨(hv t x).differentiableAt, (hasFDerivAt_insulated _ _ x).differentiableAt, ?_⟩⟩
  · rw [flux_insulated _ _ (fun s => s), (hv t x).deriv]
    refine ⟨(divergence_insulated _ x).1, ?_⟩
    rw [(divergence_insulated _ x).2]
    simp
    ring
  · rw [flux_insulated _ _ (fun _ => 0), (hv t x).deriv]
    refine ⟨(divergence_insulated _ x).1, ?_⟩
    rw [(divergence_insulated _ x).2]
    simp
    ring

theorem neumann_flux (c : ℝ) (f : ℝ → ℝ) (j : Fin 2) :
    HasZeroNormalFlux B 1 id (scalarM 1 j) (fun z => f z.1 + c * (1 - ‖z.2‖ ^ 2) ^ 2) :=
  fun t _ => by
    have h1 : Continuous fun x : Space => f t + c * (1 - ‖x‖ ^ 2) ^ 2 := by fun_prop
    have h2 : Continuous fun x : Space => (-4 * c * (1 - ‖x‖ ^ 2)) • x := by fun_prop
    refine ⟨h1.continuousOn, _, h2.continuousOn, fun x _ => by rw [flux_insulated], fun p hp => ?_⟩
    rw [frontier_ball (0 : Space) one_ne_zero, mem_sphere_zero_iff_norm] at hp
    simp [hp]

example : IsClassicalMonodomainSolution B 1 1 (effectiveConductivity (scalarM 1)) 0
      (fun z => 7 - 10 * ‖z.2‖ ^ 2) (fun z => z.1 + 1 * (1 - ‖z.2‖ ^ 2) ^ 2) ∧
    HasZeroNormalFlux B 1 id (effectiveConductivity (scalarM 1))
      fun z => z.1 + 1 * (1 - ‖z.2‖ ^ 2) ^ 2 :=
  (((monodomain_reduction (CM := 1) (lam := 1) (v₀ := 0) isOpen_ball isBounded_ball
    ⟨⟨0, by simp⟩, (convex_ball _ _).isPreconnected⟩ unitBall_normal one_pos one_pos).1
      (fun z _ => by simp [scalarM]) (fun z _ ξ => scalarM_coercive 1 z ξ)).2.1 neumann_solution
        (neumann_flux _ (fun s => s) 0) (neumann_flux _ (fun _ => 0) 1)).2

/-- The Dirichlet solution `ui = 1 - |x|²`, `ue = |x|² - 1`. -/
theorem dirichlet_solution : IsClassicalBidomainSolution B 1 1 (scalarM 1) 0 6
    (fun z => -1 * ‖z.2‖ ^ 2 + 1) (fun z => 1 * ‖z.2‖ ^ 2 + -1)
    (fun z => -2 * ‖z.2‖ ^ 2 + 2) := by
  have hd (c d : ℝ) (x : Space) : DifferentiableAt ℝ (fun y : Space => c * ‖y‖ ^ 2 + d) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul c).differentiableAt.add_const d
  have hdiv (c : ℝ) (x : Space) : HasFDerivAt (fun y : Space => c • y)
      (c • ContinuousLinearMap.id ℝ Space) x := (hasFDerivAt_id x).const_smul c
  have hv (t : ℝ) (x : Space) : DifferentiableAt ℝ (fun _ : ℝ => -2 * ‖x‖ ^ 2 + 2) t :=
    differentiableAt_const _
  refine ⟨fun t _ x _ => by ring, fun t _ x _ => ⟨hv t x, hd _ _ x, ?_⟩,
    fun t _ x _ => ⟨hv t x, hd _ _ x, ?_⟩⟩
  · rw [flux_radial]
    refine ⟨(hdiv _ x).differentiableAt, ?_⟩
    rw [(hdiv _ x).fderiv]
    norm_num [Fin.sum_univ_three]
  · rw [flux_radial]
    refine ⟨(hdiv _ x).differentiableAt, ?_⟩
    rw [(hdiv _ x).fderiv]
    norm_num [Fin.sum_univ_three]

theorem dirichlet_boundary (c : ℝ) :
    HasZeroBoundaryValues B 1 (fun z => c * ‖z.2‖ ^ 2 + -c) := fun t _ => by
  refine ⟨(by fun_prop : Continuous fun x : Space => c * ‖x‖ ^ 2 + -c).continuousOn, fun p hp => ?_⟩
  rw [frontier_ball (0 : Space) one_ne_zero, mem_sphere_zero_iff_norm] at hp
  simp [hp]

example : IsClassicalMonodomainSolution B 1 1 (effectiveConductivity (scalarM 1)) 0 6
      (fun z => -2 * ‖z.2‖ ^ 2 + 2) ∧
    HasZeroBoundaryValues B 1 (fun z => -2 * ‖z.2‖ ^ 2 + 2) :=
  (((monodomain_reduction (CM := 1) (lam := 1) (v₀ := 0) isOpen_ball isBounded_ball
    ⟨⟨0, by simp⟩, (convex_ball _ _).isPreconnected⟩ unitBall_normal one_pos one_pos).1
      (fun z _ => by simp [scalarM]) (fun z _ ξ => scalarM_coercive 1 z ξ)).2.2 dirichlet_solution
        (by simpa using dirichlet_boundary (-1)) (dirichlet_boundary 1)).2

/-! ### Weak solutions -/

theorem integral_deriv_Ioo {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∫ t in Ioo (0 : ℝ) 1, deriv ψ t = ψ 1 - ψ 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_deriv_eq_sub (fun t _ => hψ.differentiable (by simp) t)
    ((hψ.continuous_deriv (by simp)).intervalIntegrable _ _)

theorem eq_zero_of_tsupport {ψ : ℝ → ℝ} {t : ℝ} {s : Set ℝ} (h : tsupport ψ ⊆ s) (ht : t ∉ s) :
    ψ t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => ht (h h')

theorem integral_time_space (f : ℝ → ℝ) (φ : Space → ℝ) :
    ∫ z in cylinder B 1, f z.1 * φ z.2 = (∫ t in Ioo (0 : ℝ) 1, f t) * ∫ x in B, φ x :=
  setIntegral_prod_mul f φ (Ioo 0 1) B

theorem weakPartial_const (c : ℝ) (l : Fin 3) :
    IsWeakPartialDerivOn B l (fun _ => c) fun _ => 0 := by
  intro φ hφ
  have hz (x : Space) (hx : x ∉ B) : fderiv ℝ φ x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun h => hx (hφ.2.2 h)
  have hd : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single l 1) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Space => c) (g := φ) (v := EuclideanSpace.single l 1) (by simp)
    ((hd.integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply (𝕜 := ℝ) _)).const_mul c)
    ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).const_mul c) (fun _ _ => by simp)
    fun x _ => hφ.1.differentiable (by simp) x
  change ∫ x in B, c * fderiv ℝ φ x (EuclideanSpace.single l 1) = -∫ x in B, 0 * φ x
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx]]
  simpa using h

theorem memH1On_const (c : ℝ) : MemH1On B fun _ => c := by
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact ⟨memLp_const c, fun l => ⟨fun _ => 0, memLp_const 0, weakPartial_const c l⟩⟩

/-- The insulated weak solution `ui = 1`, `ue = 0`. -/
theorem weak_neumann_solution : IsWeakBidomainSolution (MemH1On B) univ B 1 1 (scalarM 2) 0 0 1
    (fun _ => 1) (fun _ => 0) fun _ => 1 := by
  have hfin : IsFiniteMeasure (volume.restrict (cylinder B 1)) := ⟨by
    rw [Measure.restrict_apply_univ, cylinder, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top⟩
  have hbal (σ : ℝ) (M : SpaceTime → Tensor) :
      IsWeakCurrentBalance univ B 1 1 σ M 0 0 1 (fun _ => 1) fun _ => 0 := by
    intro ψ φ hψ hψc hψT hφ
    have hM (z : SpaceTime) : tensorApply (M z) 0 = 0 := by
      ext l
      simp [tensorApply]
    have hi : IntegrableOn (fun z : SpaceTime => (1 : ℝ) * deriv ψ z.1 * φ z.2) (cylinder B 1) := by
      have h1 : Integrable (deriv ψ) :=
        (hψ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hψc.deriv
      have h2 : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
      simp only [one_mul]
      exact (h1.mul_prod h2).integrableOn
    refine ⟨hi, by simp [hM], by simp, by simp, ?_, ?_⟩
    · simpa using (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).integrableOn
    · have h1 := integral_time_space (deriv ψ) φ
      rw [integral_deriv_Ioo hψ, eq_zero_of_tsupport hψT (by simp)] at h1
      simp only [weakResidual, hM]
      simp only [neg_mul, one_mul, inner_zero_left, mul_zero, add_zero, Pi.zero_apply, zero_mul,
        sub_zero, Pi.one_apply, integral_neg, h1, zero_sub, neg_neg]
  refine ⟨fun z _ => by simp, fun x _ => rfl, memLp_const 1, memLp_const 0,
    ⟨0, 0, MemLp.zero, MemLp.zero, fun ψ φ hψ _ hψT _ => ?_⟩, fun _ _ => 0, fun _ => MemLp.zero,
    .of_forall fun t => ⟨memH1On_const 1, memH1On_const 0, fun l =>
      ⟨weakPartial_const 1 l, weakPartial_const 0 l⟩⟩, hbal 1 _, hbal (-1) _⟩
  have h1 := integral_time_space (deriv ψ) φ
  rw [integral_deriv_Ioo hψ, eq_zero_of_tsupport hψT (by simp), eq_zero_of_tsupport hψT (by simp),
    sub_self, zero_mul] at h1
  simp [h1]

example : IsWeakMonodomainSolution (MemH1On B) univ B 1 1 (effectiveConductivity (scalarM 2)) 0 0 1
    fun _ => 1 :=
  (((monodomain_reduction (CM := 1) (lam := 2) isOpen_ball isBounded_ball
    ⟨⟨0, by simp⟩, (convex_ball _ _).isPreconnected⟩ unitBall_normal one_pos two_pos).2
      (.of_forall fun z => rfl) (.of_forall fun z ξ => scalarM_coercive 2 z ξ)
        fun l k => memLp_top_const ((1 : Tensor) l k)).2.1 weak_neumann_solution).2

-- With equal conductivities the potentials of the bidomain model are opposite.
example {h : SpaceTime → ℝ → ℝ} {Iapp : Field} {v₀ : Space → ℝ} {ui ue v : Field}
    (hs : IsBidomainSolution B 1 1 (scalarM 1) h Iapp v₀ ui ue v) :
    ∀ᵐ z ∂volume.restrict (cylinder B 1), ui z = -ue z := by
  have h := (((monodomain_reduction (CM := 1) (lam := 1) isOpen_ball isBounded_ball
    ⟨⟨0, by simp⟩, (convex_ball _ _).isPreconnected⟩ unitBall_normal one_pos one_pos).2
      (.of_forall fun z => by simp [scalarM]) (.of_forall fun z ξ => scalarM_coercive 1 z ξ)
        fun l k => memLp_top_const ((1 : Tensor) l k)).2.2 hs).1
  filter_upwards [h] with z hz
  linarith

end DomainsTest.Biology.Physiology.MonodomainReduction
