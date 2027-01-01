/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisTendstoVanishingChemotaxis
public import DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
import MathlibExt.Analysis.PDE.WeakMollification

/-!
# Tests for the vanishing-chemotaxis limit of the Cahn–Hilliard–Darcy tumour model

The limit theorem is applied to a sequence of nonzero weak solutions on the unit ball of `ℝ³` and
the time interval `(0, 1)`, with `K = 1`, `χₙ = 1 / (2 (n + 1))` and `bₙ = 1 / (n + 1)`. The
coefficients are those of
`DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis.exampleModel`, with boundary
supply `σ_∞ = 1` and initial data `φ₀ = σ₀ = 1` (`feedModel`).

* `feedSolution`: `φ = 1`, `σ = 1`, `μ = 2 - χ`, `p = 0`, `v = 0` is a weak solution for every `χ`
  and `b`; its chemical potential depends on `χ`.
* `exists_normSum_feedSolution_le`: the estimate quantities are bounded uniformly in
  `0 < χ ≤ 1 / 2` and `0 < b ≤ 1`.
* `exists_limit_feedSolution`: the theorem gives a weak solution with `χ = 0` and `b = 0` whose
  fields `φ`, `μ`, `σ` have the integrals of `1`, `2`, `1` against every cylinder test function:
  the limit potential acts as the constant `2` against every cylinder test function, not `2 - χₙ`. The time-derivative and convection pairings of the limit
  vanish, for `H¹` test functions in the equation of `φ` and `W^{1,5}` ones in that of `σ`.
* `limit_feedSolution_ne_zero`: this limit is not the zero state.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisTendstoVanishingChemotaxis

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted

/-! ### The unit sphere has finite surface measure -/

/-- Spherical coordinates. -/
noncomputable def spherical (q : E 2) : E 3 :=
  !₂[Real.sin (q 0) * Real.cos (q 1), Real.sin (q 0) * Real.sin (q 1), Real.cos (q 0)]

theorem sphere_subset_image_spherical :
    sphere (0 : E 3) 1 ⊆ spherical '' closedBall (0 : E 2) 10 := by
  intro x hx
  rw [mem_sphere_zero_iff_norm] at hx
  have hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [hx, Fin.sum_univ_three] at h
    linarith
  have h2 : -1 ≤ x 2 ∧ x 2 ≤ 1 := by
    refine abs_le.mp ((sq_le_one_iff_abs_le_one _).mp ?_)
    linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  set z : ℂ := ⟨x 0, x 1⟩ with hz
  have hn : ‖z‖ = Real.sin (Real.arccos (x 2)) := by
    rw [Real.sin_arccos, Complex.norm_def, Complex.normSq_mk]
    congr 1
    linarith
  refine ⟨!₂[Real.arccos (x 2), Complex.arg z], ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have h3 := Real.arccos_nonneg (x 2)
    have h4 := Real.arccos_le_pi (x 2)
    have h5 := Complex.abs_arg_le_pi z
    have h6 := Real.pi_le_four
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have h7 : Complex.arg z ^ 2 ≤ 4 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h5.trans h6) 2
    nlinarith
  · ext i
    fin_cases i
    · simp [spherical, ← hn, Complex.norm_mul_cos_arg, hz]
    · simp [spherical, ← hn, Complex.norm_mul_sin_arg, hz]
    · simp [spherical, Real.cos_arccos h2.1 h2.2]

theorem surfaceMeasure_ball_univ_lt_top : surfaceMeasure (ball (0 : E 3) 1) univ < ⊤ := by
  have hsm : ContDiff ℝ 1 spherical := by
    unfold spherical
    rw [contDiff_euclidean]
    intro i
    have h0 : ContDiff ℝ 1 fun q : E 2 => q 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : E 2 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ 1 fun q : E 2 => q 1 :=
      (EuclideanSpace.proj (1 : Fin 2) : E 2 →L[ℝ] ℝ).contDiff
    fin_cases i
    · simpa using h0.sin.mul h1.cos
    · simpa using h0.sin.mul h1.sin
    · simpa using h0.cos
  obtain ⟨L, hL⟩ := hsm.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E 2) 10)
  have hfin : Measure.hausdorffMeasure (2 : ℝ) (closedBall (0 : E 2) 10) < ⊤ := by
    have h := (isCompact_closedBall (0 : E 2) 10).measure_lt_top
      (μ := Measure.hausdorffMeasure (Module.finrank ℝ (E 2) : ℝ))
    simpa using h
  rw [surfaceMeasure, smul_apply, Measure.restrict_apply_univ,
    frontier_ball (0 : E 3) one_ne_zero, smul_eq_mul]
  refine ENNReal.mul_lt_top (ENNReal.div_lt_top measure_ball_lt_top.ne (by norm_num)) ?_
  have hd : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [hd]
  refine (measure_mono sphere_subset_image_spherical).trans_lt ?_
  refine (hL.hausdorffMeasure_image_le (by norm_num)).trans_lt ?_
  exact ENNReal.mul_lt_top (by simp) hfin

instance : IsFiniteMeasure (surfaceMeasure (ball (0 : E 3) 1)) :=
  ⟨surfaceMeasure_ball_univ_lt_top⟩

/-! ### Constants as Sobolev functions -/

/-- The derivative witnesses of the constant `c`. -/
noncomputable def constWitness (c : ℝ) (α : Fin 3 → ℕ) (_ : ℝ) (_ : E 3) : ℝ :=
  if α = 0 then c else 0

private theorem isTestFunctionOn_partialDeriv {Ω : Set (E 3)} {ψ : E 3 → ℝ} (hψ : IsTestFunctionOn Ω ψ)
    (i : Fin 3) : IsTestFunctionOn Ω (partialDeriv i ψ) := by
  obtain ⟨hs, hc, hsub⟩ := hψ
  refine ⟨(hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E 3 →L[ℝ] ℝ => L _) (by simp), ?_⟩
  refine (closure_mono fun x hx => ?_).trans ((tsupport_fderiv_subset ℝ).trans hsub)
  intro h0
  exact hx (by simp [partialDeriv, h0])

/-- A mixed derivative of positive order is a partial derivative of a test function. -/
private theorem foldr_eq_partialDeriv {Ω : Set (E 3)} {ψ : E 3 → ℝ} (hψ : IsTestFunctionOn Ω ψ)
    (α : Fin 3 → ℕ) (l : List (Fin 3)) :
    let F := l.foldr (fun j χ => (partialDeriv j)^[α j] χ) ψ
    IsTestFunctionOn Ω F ∧ ((∀ j ∈ l, α j = 0) ∨
      ∃ i χ, IsTestFunctionOn Ω χ ∧ F = partialDeriv i χ) := by
  induction l with
  | nil => exact ⟨hψ, Or.inl (by simp)⟩
  | cons j l ih =>
    simp only [List.foldr_cons] at ih ⊢
    obtain ⟨h1, h2⟩ := ih
    have hit : ∀ m, IsTestFunctionOn Ω ((partialDeriv j)^[m]
        (l.foldr (fun j χ => (partialDeriv j)^[α j] χ) ψ)) := by
      intro m
      induction m with
      | zero => exact h1
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact isTestFunctionOn_partialDeriv ihm j
    refine ⟨hit _, ?_⟩
    rcases Nat.eq_zero_or_pos (α j) with h0 | hpos
    · rw [h0, Function.iterate_zero, id_eq]
      refine h2.imp (fun h k hk => ?_) id
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h0
      · exact h k hk
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      refine Or.inr ⟨j, _, hit m, ?_⟩
      rw [hm, Function.iterate_succ_apply']

private theorem isWeakDerivOn_const {Ω : Set (E 3)} (c : ℝ) {α : Fin 3 → ℕ} (hα : α ≠ 0) :
    CylinderSobolev.IsWeakDerivOn Ω α (fun _ => c) fun _ => 0 := by
  refine ⟨continuous_const.locallyIntegrable.locallyIntegrableOn Ω,
    continuous_const.locallyIntegrable.locallyIntegrableOn Ω, fun ψ hψ => ?_⟩
  obtain ⟨-, h | ⟨i, χ, hχ, h⟩⟩ := foldr_eq_partialDeriv hψ α (List.finRange 3)
  · exact absurd (funext fun j => h j (List.mem_finRange j)) hα
  · have hd : partialDeriv i (fun _ : E 3 => c) = fun _ => 0 := by
      funext x
      simp [partialDeriv]
    rw [mixedDeriv, h, setIntegral_mul_partialDeriv (f := fun _ : E 3 => c) i
      (differentiable_const c) continuous_const (by rw [hd]; exact continuous_const) hχ, hd]
    simp

theorem isSobolevWitness_const (k : ℕ) (ℓ : ℝ≥0∞) (c t : ℝ) :
    IsSobolevWitness k ℓ (ball (0 : E 3) 1) (fun _ => c) fun α => constWitness c α t := by
  refine ⟨memLp_const c, fun α _ => ?_⟩
  change MemLp (constWitness c α t) ℓ _ ∧ CylinderSobolev.IsWeakDerivOn _ α _ (constWitness c α t)
  by_cases h : α = 0
  · subst h
    have he : constWitness c 0 t = fun _ => c := by
      funext x
      simp [constWitness]
    rw [he]
    exact ⟨memLp_const c, CylinderSobolev.isWeakDerivOn_zero_self
      (continuous_const.locallyIntegrable.locallyIntegrableOn _)⟩
  · have he : constWitness c α t = fun _ => 0 := by
      funext x
      simp [constWitness, h]
    rw [he]
    exact ⟨MemLp.zero, isWeakDerivOn_const c h⟩

theorem witnessSobolevNorm_const_lt_top (k : ℕ) (c t : ℝ) :
    (witnessSobolevNorm k 2 (ball (0 : E 3) 1) fun α => constWitness c α t) < ⊤ := by
  refine ENNReal.sum_lt_top.mpr fun α hα => ?_
  exact ((isSobolevWitness_const k 2 c t).2 α (Finset.mem_filter.mp hα).2).1

theorem bochnerSobolevNorm_const_lt_top (k : ℕ) (s : ℝ≥0∞) (c : ℝ) :
    bochnerSobolevNorm k 2 s (ball (0 : E 3) 1) 1 (constWitness c) < ⊤ := by
  have h : (fun t => witnessSobolevNorm k 2 (ball (0 : E 3) 1) fun α => constWitness c α t) =
      fun _ => witnessSobolevNorm k 2 (ball (0 : E 3) 1) fun α => constWitness c α 0 := rfl
  rw [bochnerSobolevNorm, h]
  exact memLp_const_eNorm (by simpa using (witnessSobolevNorm_const_lt_top k c 0).ne)

theorem isBochnerSobolev_const (k : ℕ) (s : ℝ≥0∞) (c : ℝ) :
    IsBochnerSobolev k 2 s (ball (0 : E 3) 1) 1 (fun _ _ => c) (constWitness c) :=
  ⟨aestronglyMeasurable_const, fun _ _ => aestronglyMeasurable_const,
    Eventually.of_forall fun t => isSobolevWitness_const k 2 c t,
    bochnerSobolevNorm_const_lt_top k s c⟩

theorem bochnerSobolevNorm_const_mono (k : ℕ) (s : ℝ≥0∞) {c c' : ℝ} (h : |c| ≤ |c'|) :
    bochnerSobolevNorm k 2 s (ball (0 : E 3) 1) 1 (constWitness c) ≤
      bochnerSobolevNorm k 2 s (ball (0 : E 3) 1) 1 (constWitness c') := by
  refine eLpNorm_mono_eNorm_ae (aestronglyMeasurable_const (b := witnessSobolevNorm k 2
    (ball (0 : E 3) 1) fun α => constWitness c α 0)) (ae_of_all _ fun t => ?_)
  rw [eNorm_eq_self, eNorm_eq_self]
  refine Finset.sum_le_sum fun α _ => ?_
  refine eLpNorm_mono_ae aestronglyMeasurable_const (ae_of_all _ fun x => ?_)
  by_cases hα : α = 0 <;> simp [constWitness, hα, h]

/-- A constant in time has weak time derivative `0` and itself as initial value. -/
theorem isWeakTimeDerivDual_one (ℓ s : ℝ≥0∞) :
    IsWeakTimeDerivDual ℓ s (ball (0 : E 3) 1) 1 (fun _ _ => 1) (fun _ => 1) fun _ _ => 0 := by
  have h := isWeakTimeDerivDual_const 1
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ _ _ => aestronglyMeasurable_const, ?_,
    fun ζ D _ θ hθ _ hs => ?_⟩
  · simp [dualNorm]
  · rw [integral_mul_const, integral_Ioo_deriv hθ hs]
    simp

/-- The constant `1` on the unit ball has trace `1` in `L²` of the unit sphere. -/
theorem isTraceOn_one_two (t : ℝ) :
    IsTraceOn 2 (ball (0 : E 3) 1) (fun _ => 1) (fun α => constWitness 1 α t) fun _ => 1 := by
  have hzero : ∀ μ : Measure (E 3), (∀ᵐ x ∂μ, x ∈ closedBall (0 : E 3) 1) →
      eLpNorm ((plateauBump : E 3 → ℝ) - fun _ => 1) 2 μ = 0 := by
    intro μ hμ
    have hae : ((plateauBump : E 3 → ℝ) - fun _ => 1) =ᵐ[μ] 0 := by
      filter_upwards [hμ] with x hx
      rw [mem_closedBall, dist_zero_right] at hx
      simp [plateauBump_eq_one (hx.trans (by norm_num))]
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  have hball : ∀ᵐ x ∂(volume.restrict (ball (0 : E 3) 1)), x ∈ closedBall (0 : E 3) 1 :=
    ae_restrict_of_forall_mem measurableSet_ball fun x hx => ball_subset_closedBall hx
  have hsurf : ∀ᵐ x ∂(surfaceMeasure (ball (0 : E 3) 1)), x ∈ closedBall (0 : E 3) 1 := by
    rw [surfaceMeasure]
    exact Measure.ae_smul_measure (ae_restrict_of_forall_mem isClosed_frontier.measurableSet
      fun x hx => closure_ball_subset_closedBall (frontier_subset_closure hx)) _
  have hderiv : ∀ i : Fin 3, eLpNorm (partialDeriv i (plateauBump : E 3 → ℝ) -
      constWitness 1 (Pi.single i 1) t) 2 (volume.restrict (ball (0 : E 3) 1)) = 0 := by
    intro i
    have hae : (partialDeriv i (plateauBump : E 3 → ℝ) - constWitness 1 (Pi.single i 1) t)
        =ᵐ[volume.restrict (ball (0 : E 3) 1)] 0 := by
      refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
      rw [mem_ball, dist_zero_right] at hx
      have hev : (plateauBump : E 3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (by
          rw [mem_ball, dist_zero_right]; linarith : x ∈ ball (0 : E 3) 2)) fun y hy => by
            rw [mem_ball, dist_zero_right] at hy
            exact plateauBump_eq_one hy.le
      have h0 : fderiv ℝ (plateauBump : E 3 → ℝ) x = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]
      simp [partialDeriv, h0, constWitness]
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  refine ⟨memLp_const 1, fun _ => plateauBump,
    fun _ => ⟨plateauBump.contDiff, plateauBump.hasCompactSupport⟩, ?_, fun i => ?_, ?_⟩
  · simp only [hzero _ hball]
    exact tendsto_const_nhds
  · simp only [hderiv]
    exact tendsto_const_nhds
  · simp only [hzero _ hsurf]
    exact tendsto_const_nhds

/-! ### A family of nonzero solutions -/

/-- The example coefficients with boundary supply `1` and initial data `1`. -/
noncomputable def feedModel : Model 3 :=
  { exampleModel 3 with
    σInfty := fun _ _ => 1
    φ₀ := fun _ => 1
    σ₀ := fun _ => 1 }

theorem coefficientAssumptions_feedModel {χ : ℝ} (h0 : 0 < χ) (h1 : χ ≤ 1 / 2) :
    CoefficientAssumptions feedModel χ :=
  CoefficientAssumptions.mono (M := feedModel) (coefficientAssumptions_exampleModel 3) h0 h1

theorem dataAssumptions_feedModel : DataAssumptions feedModel (ball (0 : E 3) 1) 1 := by
  obtain ⟨h1, h2, h3, -⟩ := dataAssumptions_exampleModel (ball (0 : E 3) 1) 1
  refine ⟨h1, h2, h3, measurable_const, ?_, memLp_const 1, _, isSobolevWitness_const 1 2 1 0⟩
  exact memLp_const_eNorm (c := eLpNorm (fun _ : E 3 => (1 : ℝ)) 2
    (surfaceMeasure (ball (0 : E 3) 1))) (by rw [eNorm_eq_self]; exact (memLp_const 1).ne)

/-- The state `φ = 1`, `σ = 1`, `μ = 2 - χ`, `p = 0`, `v = 0` is a weak solution for every
chemotaxis coefficient `χ` and boundary constant `b`. -/
noncomputable def feedSolution (χ b : ℝ) :
    RegularWeakSolution feedModel 1 χ b (ball (0 : E 3) 1) 1 (8 / 5) 5 (5 / 4) (8 / 5) (8 / 7)
      (fun _ _ => 1) (fun _ _ => 2 - χ) (fun _ _ => 1) (fun _ _ => 0) fun _ _ _ => 0 where
  Dφ := constWitness 1
  Dμ := constWitness (2 - χ)
  Dσ := constWitness 1
  Dp := fun _ _ _ => 0
  trσ := fun _ _ => 1
  φt := fun _ _ => 0
  σt := fun _ _ => 0
  φ_linfty_h1 := isBochnerSobolev_const _ _ _
  φ_l2_h3 := isBochnerSobolev_const _ _ _
  φ_time := isWeakTimeDerivDual_one _ _
  σ_linfty_l2 := isBochnerSobolev_const _ _ _
  σ_l2_h1 := isBochnerSobolev_const _ _ _
  σ_time := isWeakTimeDerivDual_one _ _
  trσ_measurable := measurable_const
  σ_trace := Eventually.of_forall isTraceOn_one_two
  μ_l2_h1 := isBochnerSobolev_const _ _ _
  p_h1 := isBochnerSobolev_zero
  p_mean := Eventually.of_forall fun _ => by simp
  v_l2 := fun _ => ⟨aestronglyMeasurable_const, by simp⟩
  eq_φ := Eventually.of_forall fun _ _ _ _ => by
    simp [feedModel, exampleModel, Model.Γφ, constWitness]
  eq_μ := Eventually.of_forall fun _ _ _ _ => by
    simp [feedModel, exampleModel, constWitness, sub_mul]
  eq_σ := Eventually.of_forall fun _ _ _ _ _ _ => by
    simp [feedModel, exampleModel, Model.S, constWitness]
  eq_p := Eventually.of_forall fun _ _ _ _ => by simp [feedModel, exampleModel, constWitness]
  eq_v := Eventually.of_forall fun _ _ _ => by simp [constWitness]
  Dv := fun _ _ _ _ => 0
  p_h2 := isBochnerSobolev_zero
  v_h1 := fun _ => isBochnerSobolev_zero

theorem dualNorm_one_lt_top {ℓ : ℝ≥0∞} (hℓ : 1 ≤ ℓ) :
    dualNorm ℓ (ball (0 : E 3) 1) (fun ζ _ => ∫ x in ball (0 : E 3) 1, 1 * ζ x) < ⊤ := by
  set ν : Measure (E 3) := volume.restrict (ball (0 : E 3) 1) with hν
  have hfin : ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / ℓ.toReal) < ⊤ := by
    refine ENNReal.rpow_lt_top_of_nonneg ?_ (measure_ne_top ν univ)
    rcases eq_or_ne ℓ ⊤ with rfl | h
    · simp
    · have h1 : 1 ≤ ℓ.toReal := by simpa using ENNReal.toReal_mono h hℓ
      simpa using inv_le_one_of_one_le₀ h1
  refine lt_of_le_of_lt (iSup₂_le fun ζ D => iSup₂_le fun hW hD => ?_) hfin
  have h0 : eLpNorm ζ ℓ ν = eLpNorm (D 0) ℓ ν := by
    rw [← WeakMollification.norm_of_weak_deriv (m := 0) (p := ℓ) isOpen_ball
      (CylinderSobolev.isWeakDerivOn_zero_self (hW.2 0 (by simp)).2.1) hW.1.aestronglyMeasurable,
      ← WeakMollification.norm_of_weak_deriv isOpen_ball (hW.2 0 (by simp)).2
        (hW.2 0 (by simp)).1.aestronglyMeasurable]
  have h1 : eLpNorm (D 0) ℓ ν ≤ 1 := by
    refine le_trans ?_ hD
    exact Finset.single_le_sum (f := fun α => eLpNorm (D α) ℓ ν) (fun _ _ => zero_le)
      (by simp [CylinderSobolev.multiIndices])
  calc ‖∫ x in ball (0 : E 3) 1, 1 * ζ x‖ₑ ≤ eLpNorm ζ 1 ν := by
        rw [eLpNorm_one_eq_lintegral_eNorm hW.1.aestronglyMeasurable]
        simpa using eNorm_integral_le_lintegral_eNorm (μ := ν) ζ
    _ ≤ eLpNorm ζ ℓ ν * ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / ℓ.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hℓ hW.1.aestronglyMeasurable
    _ ≤ 1 * ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / ℓ.toReal) := by
        gcongr
        exact h0.trans_le h1
    _ = _ := one_mul _

/-- The estimate quantities of the family are bounded uniformly in `χ ∈ (0, 1/2]` and
`b ∈ (0, 1]`. -/
theorem exists_normSum_feedSolution_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ χ b : ℝ, 0 < χ → χ ≤ 1 / 2 → 0 < b → b ≤ 1 →
      (feedSolution χ b).normSum ≤ C := by
  have hconst : ∀ (s : ℝ≥0∞) {a : ℝ≥0∞}, a < ⊤ →
      eLpNorm (fun _ : ℝ => a) s (volume.restrict (Ioo 0 1)) < ⊤ := fun s a ha =>
    memLp_const_eNorm (by simpa using ha.ne)
  set tr := eLpNorm (fun _ : ℝ => eLpNorm (fun _ : E 3 => (1 : ℝ)) 2
    (surfaceMeasure (ball (0 : E 3) 1))) 2 (volume.restrict (Ioo 0 1)) with htr
  have hB := bochnerSobolevNorm_const_lt_top
  refine ⟨bochnerSobolevNorm 1 2 ⊤ (ball (0 : E 3) 1) 1 (constWitness 1) +
    bochnerSobolevNorm 3 2 2 (ball (0 : E 3) 1) 1 (constWitness 1) +
    eLpNorm (fun _ : ℝ => dualNorm 2 (ball (0 : E 3) 1)
      fun ζ _ => ∫ x in ball (0 : E 3) 1, 1 * ζ x) (8 / 5) (volume.restrict (Ioo 0 1)) + 0 +
    bochnerSobolevNorm 0 2 ⊤ (ball (0 : E 3) 1) 1 (constWitness 1) +
    eLpNorm (fun _ : ℝ => dualNorm 5 (ball (0 : E 3) 1)
      fun ζ _ => ∫ x in ball (0 : E 3) 1, 1 * ζ x) (5 / 4) (volume.restrict (Ioo 0 1)) + 0 +
    bochnerSobolevNorm 1 2 2 (ball (0 : E 3) 1) 1 (constWitness 1) +
    bochnerSobolevNorm 1 2 2 (ball (0 : E 3) 1) 1 (constWitness 2) + tr, ?_, ?_⟩
  · refine (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨
      ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨
      ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hB _ _ _, hB _ _ _⟩,
      hconst _ (dualNorm_one_lt_top (by norm_num))⟩, by simp⟩, hB _ _ _⟩,
      hconst _ (dualNorm_one_lt_top (by norm_num))⟩, by simp⟩, hB _ _ _⟩, hB _ _ _⟩,
      hconst _ (memLp_const 1)⟩).ne
  · intro χ b h0 h1 _ hb
    have hμ := bochnerSobolevNorm_const_mono 1 2 (c := 2 - χ) (c' := 2)
      (by rw [abs_of_pos (by linarith), abs_two]; linarith)
    have hsb : ENNReal.ofReal (Real.sqrt b) * tr ≤ tr := by
      calc ENNReal.ofReal (Real.sqrt b) * tr ≤ 1 * tr := by
            gcongr
            exact ENNReal.ofReal_le_one.mpr (Real.sqrt_le_one.mpr hb)
        _ = tr := one_mul _
    have hz1 : ∀ k s, bochnerSobolevNorm k 2 s (ball (0 : E 3) 1) 1 (fun _ _ _ => 0) = 0 := by
      intro k s
      simp [bochnerSobolevNorm, witnessSobolevNorm_zero]
    have hz2 : ∀ ℓ, dualNorm ℓ (ball (0 : E 3) 1) (fun _ _ => 0) = 0 := fun ℓ => dualNorm_zero
    simp only [RegularWeakSolution.normSum, feedSolution, hz1, hz2, zero_mul, mul_zero,
      Finset.sum_const_zero, integral_zero, neg_zero, eLpNorm_fun_zero, add_zero]
    gcongr

/-! ### The limit -/

/-- The chemotaxis coefficients `χₙ = 1 / (2 (n + 1))`. -/
noncomputable def chiSeq (n : ℕ) : ℝ := 1 / 2 * (1 / ((n : ℝ) + 1))

/-- The boundary constants `bₙ = 1 / (n + 1)`. -/
noncomputable def bSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem bSeq_mem (n : ℕ) : 0 < bSeq n ∧ bSeq n ≤ 1 := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨by unfold bSeq; positivity, ?_⟩
  rw [bSeq, div_le_one h]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem chiSeq_mem (n : ℕ) : 0 < chiSeq n ∧ chiSeq n ≤ 1 / 2 := by
  have h := bSeq_mem n
  have he : chiSeq n = 1 / 2 * bSeq n := rfl
  rw [he]
  constructor <;> linarith [h.1, h.2]

private theorem tendsto_chiSeq : Tendsto chiSeq atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  exact h

/-- The theorem applied to the nonzero family: the limit solves the system with `χ = 0` and
`b = 0`, its fields `φ`, `μ`, `σ` act on test functions as the constants `1`, `2`, `1`, and its
time-derivative and convection pairings vanish. -/
theorem exists_limit_feedSolution :
    ∃ (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ)
      (L : RegularWeakSolution feedModel 1 0 0 (ball (0 : E 3) 1) 1 (8 / 5) 5 (5 / 4) (8 / 5)
        (8 / 7) φ μ σ p v),
      (∀ ψ : ℝ → E 3 → ℝ, CylinderSobolev.IsCylinderTestFunction 1 (ball (0 : E 3) 1) ψ →
        (∫ z in Ioo 0 1 ×ˢ ball (0 : E 3) 1, φ z.1 z.2 * ψ z.1 z.2 =
          ∫ z in Ioo 0 1 ×ˢ ball (0 : E 3) 1, ψ z.1 z.2) ∧
        (∫ z in Ioo 0 1 ×ˢ ball (0 : E 3) 1, μ z.1 z.2 * ψ z.1 z.2 =
          2 * ∫ z in Ioo 0 1 ×ˢ ball (0 : E 3) 1, ψ z.1 z.2) ∧
        ∫ z in Ioo 0 1 ×ˢ ball (0 : E 3) 1, σ z.1 z.2 * ψ z.1 z.2 =
          ∫ z in Ioo 0 1 ×ˢ ball (0 : E 3) 1, ψ z.1 z.2) ∧
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 1 →
        (∀ ζ Dζ, IsSobolevWitness 1 2 (ball (0 : E 3) 1) ζ Dζ →
          ∫ t in Ioo 0 1, θ t * L.φt t ζ = 0 ∧
          ∫ t in Ioo 0 1, θ t * ∫ x in ball (0 : E 3) 1,
            φ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x = 0) ∧
        ∀ ζ Dζ, IsSobolevWitness 1 5 (ball (0 : E 3) 1) ζ Dζ →
          ∫ t in Ioo 0 1, θ t * L.σt t ζ = 0 ∧
          ∫ t in Ioo 0 1, θ t * ∫ x in ball (0 : E 3) 1,
            σ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x = 0 := by
  obtain ⟨C, hC, hle⟩ := exists_normSum_feedSolution_le
  obtain ⟨ns, hns, φ, μ, σ, p, v, L, hφ, -, hμ, -, hσ, -, -, -, -, -, hφt, hσt⟩ :=
    tendsto_vanishingChemotaxis (ball (0 : E 3) 1) isBoundedC3Domain_ball 1 one_pos feedModel
      dataAssumptions_feedModel 1 one_pos chiSeq bSeq
      (fun n => ⟨coefficientAssumptions_feedModel (chiSeq_mem n).1 (chiSeq_mem n).2,
        (chiSeq_mem n).2.trans (by norm_num)⟩) bSeq_mem tendsto_chiSeq tendsto_one_div_add_atTop_nhds_zero_nat
      _ _ _ _ _ (fun n => feedSolution (chiSeq n) (bSeq n)) C hC
      (fun n => hle _ _ (chiSeq_mem n).1 (chiSeq_mem n).2 (bSeq_mem n).1 (bSeq_mem n).2)
  refine ⟨φ, μ, σ, p, v, L, fun ψ hψ => ⟨?_, ?_, ?_⟩, fun θ h1 h2 h3 =>
    ⟨fun ζ Dζ hζ => ⟨?_, ?_⟩, fun ζ Dζ hζ => ⟨?_, ?_⟩⟩⟩
  · refine tendsto_nhds_unique (hφ ψ hψ) ?_
    simp
  · refine tendsto_nhds_unique (hμ ψ hψ) ?_
    have h := (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_chiSeq.comp hns.tendsto_atTop)
    rw [sub_zero] at h
    exact (h.mul_const (∫ z in Ioo 0 1 ×ˢ ball (0 : E 3) 1, ψ z.1 z.2)).congr fun j =>
      (integral_const_mul _ _).symm
  · refine tendsto_nhds_unique (hσ ψ hψ) ?_
    simp
  · refine tendsto_nhds_unique (hφt θ h1 h2 h3 ζ Dζ hζ).1 ?_
    simp [feedSolution]
  · refine tendsto_nhds_unique (hφt θ h1 h2 h3 ζ Dζ hζ).2 ?_
    simp
  · refine tendsto_nhds_unique (hσt θ h1 h2 h3 ζ Dζ hζ).1 ?_
    simp [feedSolution]
  · refine tendsto_nhds_unique (hσt θ h1 h2 h3 ζ Dζ hζ).2 ?_
    simp

/-- The limit system has a weak solution whose fields `φ`, `μ` and `σ` are all nonzero. -/
theorem limit_feedSolution_ne_zero :
    ∃ (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ),
      Nonempty (RegularWeakSolution feedModel 1 0 0 (ball (0 : E 3) 1) 1 (8 / 5) 5 (5 / 4) (8 / 5)
        (8 / 7) φ μ σ p v) ∧ φ ≠ 0 ∧ μ ≠ 0 ∧ σ ≠ 0 := by
  obtain ⟨φ, μ, σ, p, v, L, h, -⟩ := exists_limit_feedSolution
  obtain ⟨h1, h2, h3⟩ := h productBump isCylinderTestFunction_productBump
  have hpos := integral_productBump_pos
  refine ⟨φ, μ, σ, p, v, ⟨L⟩, ?_, ?_, ?_⟩ <;> rintro rfl
  · simp only [Pi.zero_apply, zero_mul, integral_zero] at h1
    linarith
  · simp only [Pi.zero_apply, zero_mul, integral_zero] at h2
    linarith
  · simp only [Pi.zero_apply, zero_mul, integral_zero] at h3
    linarith

end DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisTendstoVanishingChemotaxis
