/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SparsePhaseFieldControlStrongSolutionExistsUnique
import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
public import DomainsTest.Biology.CancerGenomics.SparsePhaseFieldControl
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient
import DomainsTest.Biology.CancerGenomics.CahnHilliardDarcySolute

/-!
# Tests for the existence and uniqueness of strong solutions of the tumour system

* `dataSystem` is a system on the unit ball with a non-constant proliferation function, the smooth
  potential `F₂ r = 1 - r²`, a time-dependent coefficient `h` and nonzero initial data, and
  `dataControl` is a control that varies in time and space. The theorem gives a strong solution,
  and all strong solutions have the same tumour fraction at every point of the closed cylinder.
* For `exampleSystem 1` and the constant control `(1, 1)` the zero state is a strong solution, so
  uniqueness shows that the tumour fraction `φ` of every strong solution vanishes at every point
  of the closed cylinder.
* For `exampleSystem 1` and the zero control the existence part gives a strong solution, and it is
  not the zero state.
-/

open MeasureTheory Set
open scoped ContDiff
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open DomainsTest.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn MemH1On)
open MathlibExt.Analysis.PDE
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute (integral_partialDeriv_eq_zero)

@[expose] public section

open WantedExt.Biology.CancerGenomics.SparsePhaseFieldControlWanted (strongSolution_existsUnique)

namespace DomainsTest.Biology.CancerGenomics.SparsePhaseFieldControlStrongSolutionExistsUnique

/-! ### A system with nonzero data -/

/-- Unit ball, `T = 2`, `α = 2`, `β = 3`, `χ = 1/2`, `F₁ = logPotential`, `F₂ r = 1 - r²`,
`P r = sin r + 1`, `h t x = exp (-t²)`, `μ₀ = 1`, `φ₀ = 1/2` and `σ₀ = 2`. -/
noncomputable def dataSystem : SystemData where
  Ω := Metric.ball 0 1
  T := 2
  α := 2
  β := 3
  χ := 1 / 2
  F₁ := logPotential
  F₂ := fun r => 1 - r ^ 2
  P := fun r => Real.sin r + 1
  h := fun t _ => Real.exp (-t ^ 2)
  μ₀ := fun _ => 1
  φ₀ := fun _ => 1 / 2
  σ₀ := fun _ => 2
  uLow := fun _ => -1
  uHigh := fun _ => 1

/-- The control `u₁ = sin t`, `u₂ = cos (x₀ + t)`. -/
noncomputable def dataControl : Control :=
  ![fun t _ => Real.sin t, fun t x => Real.cos (x 0 + t)]

private theorem const_weakPartial (Ω : Set (E 3)) (c : ℝ) (i : Fin 3) :
    IsWeakPartialDerivOn Ω i (fun _ => c) (fun _ => 0) :=
  Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient.isWeakPartialDerivOn_const Ω i c

private theorem const_memH1On (c : ℝ) : MemH1On (Metric.ball 0 1) (fun _ : E 3 => c) :=
  DomainsTest.Biology.CancerGenomics.CahnHilliardDarcySolute.memH1On_const
    MeasureTheory.measure_ball_lt_top.ne c

theorem dataSystem_assumptions : dataSystem.Assumptions where
  domain := NeumannCylinder.isSmoothBoundedDomain_ball
  T_pos := by norm_num [dataSystem]
  α_pos := by norm_num [dataSystem]
  β_pos := by norm_num [dataSystem]
  χ_pos := by norm_num [dataSystem]
  F₁_singular := isSingularPotential_logPotential
  F₂_contDiff := contDiff_const.sub (contDiff_id.pow 2)
  F₂_lipschitz := by
    refine ⟨2, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have h (r : ℝ) : deriv dataSystem.F₂ r = -(2 * r) := by
      have : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).const_sub 1
      exact this.deriv
    rw [h, h, Real.dist_eq, Real.dist_eq]
    have e : -(2 * x) - -(2 * y) = -2 * (x - y) := by ring
    rw [e, abs_mul]
    norm_num
  P_contDiff := Real.contDiff_sin.add contDiff_const
  P_nonneg := fun r => by
    have := Real.neg_one_le_sin r
    simp only [dataSystem]
    linarith
  P_bounded := by
    have h0 : dataSystem.P = fun r => Real.sin r + 1 := rfl
    have h1 : deriv (fun r => Real.sin r + 1) = Real.cos := by
      funext r
      exact ((Real.hasDerivAt_sin r).add_const 1).deriv
    have h2 : deriv Real.cos = fun r => -Real.sin r := Real.deriv_cos'
    have h3 : deriv (fun r => -Real.sin r) = fun r => -Real.cos r := by
      funext r
      exact (Real.hasDerivAt_sin r).neg.deriv
    intro k hk
    refine ⟨2, fun r => ?_⟩
    have s1 := Real.neg_one_le_sin r
    have s2 := Real.sin_le_one r
    have c1 := Real.neg_one_le_cos r
    have c2 := Real.cos_le_one r
    rw [h0, abs_le]
    interval_cases k <;>
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, h1, h2, h3] <;>
      constructor <;> linarith
  h_memLp := by
    refine memLp_top_of_bound (C := 1) ?_ (ae_of_all _ fun z => ?_)
    · exact (by fun_prop : Continuous fun z : ℝ × E 3 => Real.exp (-z.1 ^ 2)).aestronglyMeasurable
    · change ‖Real.exp (-z.1 ^ 2)‖ ≤ 1
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg z.1])
  h_nonneg := ae_of_all _ fun _ => Real.exp_nonneg _
  μ₀_mem := ⟨const_memH1On 1, memLp_top_const 1⟩
  σ₀_mem := ⟨const_memH1On 2, memLp_top_const 2⟩
  φ₀_neumann := by
    have : IsFiniteMeasure (volume.restrict dataSystem.Ω) := (isFiniteMeasure_restrict.2 MeasureTheory.measure_ball_lt_top.ne)
    refine ⟨memLp_const _, fun _ _ => 0, fun _ => 0, fun i =>
      ⟨MemLp.zero', const_weakPartial _ _ i⟩, MemLp.zero', fun v _ => by simp⟩
  φ₀_separated := ⟨0, 3 / 4, by norm_num, by norm_num,
    ae_of_all _ fun _ => by norm_num [dataSystem]⟩
  bounds := fun _ => by norm_num [dataSystem]

theorem dataControl_memLp (i : Fin 2) :
    MemLp (Function.uncurry (dataControl i)) ⊤ (spaceTimeMeasure dataSystem.Ω dataSystem.T) := by
  fin_cases i
  · refine memLp_top_of_bound (C := 1) ?_ (ae_of_all _ fun z => Real.abs_sin_le_one z.1)
    exact (by fun_prop : Continuous fun z : ℝ × E 3 => Real.sin z.1).aestronglyMeasurable
  · refine memLp_top_of_bound (C := 1) ?_
      (ae_of_all _ fun z => Real.abs_cos_le_one (z.2 0 + z.1))
    exact (by fun_prop : Continuous fun z : ℝ × E 3 =>
      Real.cos (z.2 0 + z.1)).aestronglyMeasurable

/-! ### Uniqueness on the closed cylinder -/

/-- Two strong solutions for the same bounded control have the same tumour fraction at every point
of `[0, T] × Ω̄`. -/
theorem phase_eqOn {S : SystemData} (hS : S.Assumptions) {u : Control}
    (hu : ∀ i, MemLp (Function.uncurry (u i)) ⊤ (spaceTimeMeasure S.Ω S.T))
    {μ φ σ μ' φ' σ' : ℝ → E 3 → ℝ} (h : IsStrongSolution S u μ φ σ)
    (h' : IsStrongSolution S u μ' φ' σ') :
    EqOn (Function.uncurry φ) (Function.uncurry φ') (Icc 0 S.T ×ˢ closure S.Ω) := by
  have hae := ((strongSolution_existsUnique hS hu).2 μ φ σ μ' φ' σ' h h').2.1
  obtain ⟨_, _, _, _, _, _, _, hφ, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, hφ', _⟩ := h'
  have hΩ : IsOpen S.Ω := by
    obtain ⟨ρ, hρ, hΩe, -⟩ := hS.domain.exists_definingFunction
    rw [hΩe]
    exact isOpen_lt hρ.continuous continuous_const
  have hsub : Ioo 0 S.T ×ˢ S.Ω ⊆ Icc 0 S.T ×ˢ closure S.Ω :=
    prod_mono Ioo_subset_Icc_self subset_closure
  rw [spaceTimeMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] at hae
  have h1 : EqOn (Function.uncurry φ) (Function.uncurry φ') (Ioo 0 S.T ×ˢ S.Ω) :=
    Measure.eqOn_open_of_ae_eq hae (isOpen_Ioo.prod hΩ) (hφ.continuousOn.mono hsub)
      (hφ'.continuousOn.mono hsub)
  refine h1.of_subset_closure hφ.continuousOn hφ'.continuousOn hsub ?_
  rw [closure_prod_eq, closure_Ioo hS.T_pos.ne]

/-- The system with nonzero data has a strong solution for `dataControl`, and every other strong
solution has the same tumour fraction on the closed cylinder. -/
theorem dataSystem_solution : ∃ μ φ σ, IsStrongSolution dataSystem dataControl μ φ σ ∧
    ∀ μ' φ' σ', IsStrongSolution dataSystem dataControl μ' φ' σ' →
      ∀ t ∈ Icc (0 : ℝ) 2, ∀ x ∈ closure (Metric.ball (0 : E 3) 1), φ' t x = φ t x := by
  obtain ⟨μ, φ, σ, h⟩ :=
    (strongSolution_existsUnique dataSystem_assumptions dataControl_memLp).1
  exact ⟨μ, φ, σ, h, fun μ' φ' σ' h' t ht x hx =>
    phase_eqOn dataSystem_assumptions dataControl_memLp h' h (x := (t, x)) ⟨ht, hx⟩⟩

/-! ### The control `(1, 1)` keeps the example system at rest -/

/-- For `exampleSystem 1` and the control `(1, 1)`, the tumour fraction of every strong solution
vanishes on the closed cylinder. -/
theorem phase_eq_zero_of_const_control {μ φ σ : ℝ → E 3 → ℝ}
    (h : IsStrongSolution (exampleSystem 1) (fun _ _ _ => 1) μ φ σ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure (Metric.ball (0 : E 3) 1), φ t x = 0 := fun t ht x hx =>
  phase_eqOn (exampleSystem_assumptions zero_le_one) (fun _ => memLp_top_const 1) h
    (const_isStrongSolution 1) (x := (t, x)) ⟨ht, hx⟩

/-! ### The zero control moves the example system -/

/-- An `L²` function on an open set that is orthogonal to all test functions vanishes almost
everywhere. -/
private theorem ae_eq_zero_of_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {ν : Measure F}
    [IsLocallyFiniteMeasure ν] {U : Set F} (hU : IsOpen U) {f : F → ℝ}
    (hf : MemLp f 2 (ν.restrict U)) (h : ∀ g : F → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ U → ∫ x in U, f x * g x ∂ν = 0) : f =ᵐ[ν.restrict U] 0 := by
  have h1 : LocallyIntegrableOn f U ν :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))
  have h2 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero h1 fun g hg hc hs => by
    rw [← h g hg hc hs, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (hs hx'), mul_zero]]
    simp [mul_comm]
  exact (ae_restrict_iff' hU.measurableSet).2 h2

/-- The Neumann Laplacian of a function that vanishes almost everywhere on `Ω` vanishes. -/
theorem neumannLaplacian_eq_zero {Ω : Set (E 3)} (hΩ : IsOpen Ω) {v w : E 3 → ℝ}
    (h : IsNeumannLaplacian Ω v w) (hv : v =ᵐ[volume.restrict Ω] 0) :
    w =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨-, hw, Dv, hDv, hg⟩ := h
  have hD (i : Fin 3) : Dv i =ᵐ[volume.restrict Ω] 0 :=
    ae_eq_zero_of_test hΩ (hDv i).1 fun g h1 h2 h3 => by
      have h4 := (hDv i).2 g ⟨h1, h2, h3⟩
      rw [eq_comm, neg_eq_iff_eq_neg] at h4
      rw [h4, neg_eq_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv] with x hx
      simp [hx]
  refine ae_eq_zero_of_test hΩ hw fun g h1 h2 _ => ?_
  have h4 := hg g h1 h2
  rw [eq_comm, neg_eq_iff_eq_neg] at h4
  rw [h4, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_all_iff.2 hD] with x hx
  simp [hx]

/-- For `exampleSystem 1` and the zero control there is a strong solution, and it is not the zero
state: the source term `P(φ) χ` of the nutrient equation is then not balanced. -/
theorem exists_nonzero_solution : ∃ μ φ σ,
    IsStrongSolution (exampleSystem 1) (fun _ _ _ => 0) μ φ σ ∧
      ¬ (Function.uncurry μ =ᵐ[spaceTimeMeasure (Metric.ball 0 1) 1] 0 ∧
        Function.uncurry φ =ᵐ[spaceTimeMeasure (Metric.ball 0 1) 1] 0 ∧
        Function.uncurry σ =ᵐ[spaceTimeMeasure (Metric.ball 0 1) 1] 0) := by
  obtain ⟨μ, φ, σ, h⟩ := (strongSolution_existsUnique
    (exampleSystem_assumptions zero_le_one) (u := fun _ _ _ => 0) fun _ => MemLp.zero').1
  refine ⟨μ, φ, σ, h, fun ⟨hμ, hφ, hσ⟩ => ?_⟩
  obtain ⟨μt, φt, σt, lμ, lφ, lσ, -, pφ, pσ, -, -, -, -, -, -, eq⟩ := h
  have hB : IsOpen (Metric.ball (0 : E 3) 1) := Metric.isOpen_ball
  have hQ : spaceTimeMeasure (Metric.ball 0 1) 1 =
      volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : E 3) 1) := by
    rw [spaceTimeMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hσt : Function.uncurry σt =ᵐ[spaceTimeMeasure (Metric.ball 0 1) 1] 0 := by
    obtain ⟨-, h2, h3⟩ := pσ.weakTimeDeriv
    change MemLp _ 2 (spaceTimeMeasure (Metric.ball 0 1) 1) at h2
    rw [hQ] at h2 ⊢
    refine ae_eq_zero_of_test (isOpen_Ioo.prod hB) h2 fun g g1 g2 g3 => ?_
    have h4 := h3 g ⟨g1, g2, g3⟩
    rw [eq_comm, neg_eq_iff_eq_neg] at h4
    rw [← hQ]
    refine h4.trans (neg_eq_zero.2 (integral_eq_zero_of_ae ?_))
    filter_upwards [hσ] with z hz
    have hz' : σ z.1 z.2 = 0 := hz
    simp [hz']
  have slice {f : ℝ × E 3 → ℝ} (hf : f =ᵐ[spaceTimeMeasure (Metric.ball 0 1) 1] 0) :
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        (fun x => f (t, x)) =ᵐ[volume.restrict (Metric.ball (0 : E 3) 1)] 0 :=
    Measure.ae_ae_of_ae_prod hf
  have eq' := Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (ν := volume.restrict (Metric.ball (0 : E 3) 1)) eq
  have hfalse : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E 3) 1)), False := by
    filter_upwards [slice hμ, slice hφ, slice hσ, slice hσt, pφ.parabolic.neumann, pσ.neumann,
      eq'] with t a1 a2 a3 a4 a5 a6 a7
    filter_upwards [a1, a2, a3, a4, neumannLaplacian_eq_zero hB a5 a2,
      neumannLaplacian_eq_zero hB a6 a3, a7] with x b1 b2 b3 b4 b5 b6 b7
    simp only [Function.uncurry, Pi.zero_apply] at b1 b2 b3 b4 b5 b6
    have b8 := b7.2.2
    simp [exampleSystem, b1, b2, b3, b4, b5, b6] at b8
  have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_neBot.2 (by simp)
  have : (ae (volume.restrict (Metric.ball (0 : E 3) 1))).NeBot := ae_neBot.2 fun h0 =>
    (Metric.measure_ball_pos volume (0 : E 3) one_pos).ne' (Measure.restrict_eq_zero.1 h0)
  obtain ⟨t, ht⟩ := hfalse.exists
  exact ht.exists.choose_spec

end DomainsTest.Biology.CancerGenomics.SparsePhaseFieldControlStrongSolutionExistsUnique
