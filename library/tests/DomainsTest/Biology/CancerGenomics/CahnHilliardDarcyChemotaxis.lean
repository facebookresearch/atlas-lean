/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tests for the Cahn–Hilliard–Darcy tumour model with chemotaxis

* The unit ball of `ℝ³` is a bounded domain with `C³` boundary (`IsBoundedC3Domain`).
* Concrete coefficients (`m = n = 1`, `Ψ(t) = t²`, `Λ = Θ = 0`, `A = B = D = 1`) satisfy
  Assumption 2.1 (A1), (A2), (A3), (A5) for `χ = 1/2`, and zero data satisfy (A4), (A6) on any
  domain and horizon.
* With these data the zero state is a `RegularWeakSolution` for every choice of parameters and
  exponents, with estimate quantity `0`. This joint witness of all the equations is the trivial
  solution; it shows that the hypotheses of the existence and limit theorems can hold together,
  not that a nonzero solution exists.
* `CylinderSobolev.IsWeakDerivOn`: the coordinate `x ↦ x₀` has weak derivative `∂₀ x₀ = 1`, and
  constants have weak first derivatives `0`, so the constant `1` lies in `H¹` of the unit ball.
* `witnessSobolevNorm`: at order `0` it is the `Lᵖ` norm of `D 0`
  (`CylinderSobolev.multiIndices_zero`).
* `IsTraceOn`: for `p = ⊤` the constant `1` on the unit ball has trace `1`.
* `IsWeakTimeDerivDual`: `u ≡ c` with `∂ₜu = 0` has initial value `c`, and not `c' ≠ c`.
* `CylinderSobolev.IsCylinderTestFunction`: a product bump `θ(t) ζ(x)` on `(0, 1) × B(0, 1)` is a
  test function with positive integral, and the constant `1` is not a test function.
* `TendstoAgainstTest`: `(1 + 1/(j+1)) w` converges to `w`, while the constants `uⱼ = j` do not
  converge to `0`.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis

/-! ### The unit ball has `C³` boundary -/

theorem norm_sq_sub_inner_sq {x y : E 3} (hx : ‖x‖ = 1) :
    ‖y‖ ^ 2 - ⟪y, x⟫ ^ 2 = ‖y - x‖ ^ 2 - ⟪y - x, x⟫ ^ 2 := by
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hx]
  ring

theorem inner_sq_le_norm_sq (z x : E 3) (hx : ‖x‖ = 1) : ⟪z, x⟫ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h := abs_real_inner_le_norm z x
  rw [hx, mul_one] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The unit ball of `ℝ³` has `C³` boundary: near a boundary point `x` it lies below the graph
of `y ↦ √(1 - ‖y‖² + ⟪y, x⟫²)` over `x^⊥`. -/
theorem hasBoundaryOfClass_ball : HasBoundaryOfClass 3 (ball (0 : E 3) 1) := by
  refine ⟨isOpen_ball, fun x hx => ?_⟩
  rw [frontier_ball (0 : E 3) one_ne_zero, mem_sphere_zero_iff_norm] at hx
  set g : E 3 → ℝ := fun y => Real.sqrt (1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2) with hg
  -- on `B(x, 1/2)` the radicand is at least `3/4`
  have hpos : ∀ y ∈ ball x (1 / 2), 3 / 4 < 1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2 := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have h1 := norm_sq_sub_inner_sq (y := y) hx
    have h2 := inner_sq_le_norm_sq (y - x) x hx
    have h3 : ‖y - x‖ ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
    nlinarith
  have hinner : ∀ y ∈ ball x (1 / 2), 0 < ⟪y, x⟫ := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have h := real_inner_le_norm (x - y) x
    rw [hx, mul_one, norm_sub_rev] at h
    have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
    rw [inner_sub_left, hxx] at h
    linarith
  refine ⟨1 / 2, by norm_num, x, hx, g, ?_, ?_, ?_⟩
  · intro y hy
    have hne : 1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2 ≠ 0 := (lt_trans (by norm_num) (hpos y hy)).ne'
    have hsmooth : ContDiff ℝ 3 fun y : E 3 => 1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2 := by
      have h1 : ContDiff ℝ 3 fun y : E 3 => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
      have h2 : ContDiff ℝ 3 fun y : E 3 => ⟪y, x⟫ :=
        contDiff_id.inner ℝ contDiff_const
      exact (contDiff_const.sub h1).add (h2.pow 2)
    exact (hsmooth.contDiffAt.sqrt hne).contDiffWithinAt
  · intro y s
    simp only [hg]
    congr 1
    rw [norm_add_sq_real, inner_add_left, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hx, norm_smul, hx, Real.norm_eq_abs, RCLike.conj_to_real]
    have hs : |s| ^ 2 = s ^ 2 := sq_abs s
    simp only [mul_one, one_pow, hs]
    ring
  · ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hy1, hy2⟩
      refine ⟨hy2, ?_⟩
      have hy1' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy1
      rw [hg, Real.lt_sqrt (hinner y hy2).le]
      have : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
      linarith
    · rintro ⟨hy2, hy⟩
      refine ⟨?_, hy2⟩
      rw [hg, Real.lt_sqrt (hinner y hy2).le] at hy
      rw [mem_ball_zero_iff]
      have : ‖y‖ ^ 2 < 1 := by linarith
      nlinarith [norm_nonneg y]

/-- The unit ball of `ℝ³` is a bounded domain with `C³` boundary. -/
theorem isBoundedC3Domain_ball : IsBoundedC3Domain (ball (0 : E 3) 1) :=
  ⟨(convex_ball (0 : E 3) 1).isConnected (nonempty_ball.2 one_pos), isBounded_ball,
    hasBoundaryOfClass_ball⟩

/-! ### Coefficients and data satisfying Assumption 2.1 -/

/-- Coefficients `A = B = D = 1`, `m = n = 1`, `Ψ(t) = t²`, `Λ_φ = Θ_φ = Λ_S = Θ_S = 0`, and zero
source, boundary supply and initial data. -/
noncomputable def exampleModel (d : ℕ) : Model d where
  A := 1
  B := 1
  D := 1
  m := fun _ => 1
  n := fun _ => 1
  Ψ := fun t => t ^ 2
  Λφ := fun _ _ => 0
  Θφ := fun _ _ => 0
  ΛS := fun _ _ => 0
  ΘS := fun _ _ => 0
  Γv := fun _ _ => 0
  σInfty := fun _ _ => 0
  φ₀ := fun _ => 0
  σ₀ := fun _ => 0

theorem deriv_sq : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
  funext t
  simp

theorem deriv_deriv_sq : deriv (deriv fun t : ℝ => t ^ 2) = fun _ => 2 := by
  rw [deriv_sq]
  funext t
  simp

theorem coefficientAssumptions_exampleModel (d : ℕ) :
    CoefficientAssumptions (exampleModel d) (1 / 2) := by
  refine ⟨one_pos, one_pos, one_pos, by norm_num, continuous_const, continuous_const,
    ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, fun _ => by simp [exampleModel]⟩,
    continuous_const, continuous_const, continuous_const, continuous_const, ?_,
    fun t => sq_nonneg t, 1, 1, 1, one_pos, one_pos, one_pos, ?_, ?_, ?_, Or.inl ?_⟩
  · exact contDiff_id.pow 2
  · intro φ σ
    simp only [exampleModel, abs_zero]
    exact ⟨le_rfl, zero_le_one, zero_le_one, by positivity, by positivity⟩
  · intro t
    simp [exampleModel]
  · simp [exampleModel]
    norm_num
  · refine ⟨1, 2, one_pos, two_pos, fun t => ⟨?_, ?_, ?_⟩⟩
    · simp [exampleModel]
    · simp only [exampleModel, deriv_sq, abs_mul, abs_two]
      nlinarith [abs_nonneg t]
    · simp [exampleModel, deriv_deriv_sq]

/-- (A5) is monotone in `χ`: the example coefficients also satisfy the assumptions at
`χ = 1/4`. -/
theorem coefficientAssumptions_exampleModel_quarter (d : ℕ) :
    CoefficientAssumptions (exampleModel d) (1 / 4) :=
  (coefficientAssumptions_exampleModel d).mono (by norm_num) (by norm_num)

/-- The example coefficients violate (2.8) at `χ = 1`: `2 χ² / (D R₁) < A` fails for every
admissible `R₁ ≤ 1`, and `Ψ(t) = t² ≥ R₁ t² - R₂` for all `t` forces `R₁ ≤ 1`. -/
theorem not_coefficientAssumptions_exampleModel_one (d : ℕ) :
    ¬ CoefficientAssumptions (exampleModel d) 1 := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, R₀, R₁, R₂, -, hR₁, hR₂, -, hlow, hA, -⟩
  simp only [exampleModel] at hlow hA
  -- `R₁ ≤ 1`: evaluate the lower bound at a large `t`
  have hR₁le : R₁ ≤ 1 := by
    by_contra h
    push Not at h
    have ht := hlow (Real.sqrt (R₂ / (R₁ - 1)) + 1)
    have hpos : 0 < R₁ - 1 := by linarith
    set u := Real.sqrt (R₂ / (R₁ - 1)) with hu
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have husq : u ^ 2 = R₂ / (R₁ - 1) := Real.sq_sqrt (div_nonneg hR₂.le hpos.le)
    have : R₂ ≤ (R₁ - 1) * u ^ 2 := by rw [husq]; field_simp; rfl
    nlinarith
  have : 2 * 1 ^ 2 / (1 * R₁) ≥ 2 := by
    rw [one_pow, one_mul, mul_one, ge_iff_le, le_div_iff₀ hR₁]
    linarith
  linarith

theorem dataAssumptions_exampleModel {d : ℕ} (Ω : Set (E d)) (T : ℝ) :
    DataAssumptions (exampleModel d) Ω T := by
  refine ⟨aestronglyMeasurable_const,
    Eventually.of_forall fun t => ⟨MemLp.zero, by simp [exampleModel]⟩,
    ?_, measurable_const, ?_, MemLp.zero, fun _ _ => 0, MemLp.zero,
    fun α _ => ⟨MemLp.zero, CylinderSobolev.isWeakDerivOn_zero Ω α⟩⟩
  · simp [exampleModel]
  · simp [exampleModel]

/-! ### The zero solution -/

theorem witnessSobolevNorm_zero {d k : ℕ} {p : ℝ≥0∞} {Ω : Set (E d)} :
    (witnessSobolevNorm k p Ω fun _ => (fun _ => 0 : E d → ℝ)) = 0 := by
  simp [witnessSobolevNorm]

theorem isSobolevWitness_zero {d k : ℕ} {p : ℝ≥0∞} {Ω : Set (E d)} :
    IsSobolevWitness k p Ω (fun _ => 0) fun _ _ => 0 :=
  ⟨MemLp.zero, fun α _ => ⟨MemLp.zero, CylinderSobolev.isWeakDerivOn_zero Ω α⟩⟩

theorem isBochnerSobolev_zero {d k : ℕ} {p s : ℝ≥0∞} {Ω : Set (E d)} {T : ℝ} :
    IsBochnerSobolev k p s Ω T (fun _ _ => 0) fun _ _ _ => 0 := by
  refine ⟨aestronglyMeasurable_const, fun _ _ => aestronglyMeasurable_const,
    Eventually.of_forall fun _ => isSobolevWitness_zero, ?_⟩
  simp [witnessSobolevNorm_zero]

theorem dualNorm_zero {d : ℕ} {ℓ : ℝ≥0∞} {Ω : Set (E d)} :
    dualNorm ℓ Ω (fun _ _ => 0) = 0 := by
  simp [dualNorm]

theorem isWeakTimeDerivDual_zero {d : ℕ} {ℓ s : ℝ≥0∞} {Ω : Set (E d)} {T : ℝ} :
    IsWeakTimeDerivDual ℓ s Ω T (fun _ _ => 0) (fun _ => 0) fun _ _ => 0 := by
  refine ⟨MemLp.zero, aestronglyMeasurable_const, Eventually.of_forall fun _ => MemLp.zero, ?_,
    fun _ _ _ => aestronglyMeasurable_const, ?_, fun _ _ _ θ _ _ _ => ?_⟩
  · simp
  · simp [dualNorm_zero]
  · simp

theorem isTraceOn_zero {d : ℕ} {p : ℝ≥0∞} {Ω : Set (E d)} :
    IsTraceOn p Ω (fun _ => 0) (fun _ _ => 0) fun _ => 0 := by
  refine ⟨MemLp.zero, fun _ _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩, ?_,
    fun i => ?_, ?_⟩
  · simp
  · have : partialDeriv i (fun _ : E d => (0 : ℝ)) = fun _ => 0 := by
      funext x
      simp [partialDeriv]
    simp [this]
  · simp

/-- With the example data, the zero state `φ = μ = σ = p = 0`, `v = 0` is a weak solution with
the regularity (2.13), for every permeability, chemotaxis coefficient, boundary constant, domain,
horizon and exponents. -/
noncomputable def zeroSolution {d : ℕ} (K χ b : ℝ) (Ω : Set (E d)) (T : ℝ)
    (sφ ℓ sσ kp q : ℝ≥0∞) :
    RegularWeakSolution (exampleModel d) K χ b Ω T sφ ℓ sσ kp q (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) fun _ _ _ => 0 where
  Dφ := fun _ _ _ => 0
  Dμ := fun _ _ _ => 0
  Dσ := fun _ _ _ => 0
  Dp := fun _ _ _ => 0
  trσ := fun _ _ => 0
  φt := fun _ _ => 0
  σt := fun _ _ => 0
  φ_linfty_h1 := isBochnerSobolev_zero
  φ_l2_h3 := isBochnerSobolev_zero
  φ_time := isWeakTimeDerivDual_zero
  σ_linfty_l2 := isBochnerSobolev_zero
  σ_l2_h1 := isBochnerSobolev_zero
  σ_time := isWeakTimeDerivDual_zero
  trσ_measurable := measurable_const
  σ_trace := Eventually.of_forall fun _ => isTraceOn_zero
  μ_l2_h1 := isBochnerSobolev_zero
  p_h1 := isBochnerSobolev_zero
  p_mean := Eventually.of_forall fun _ => by simp
  v_l2 := fun _ => ⟨aestronglyMeasurable_const, by simp⟩
  eq_φ := Eventually.of_forall fun _ _ _ _ => by simp [exampleModel, Model.Γφ]
  eq_μ := Eventually.of_forall fun _ _ _ _ => by simp [exampleModel]
  eq_σ := Eventually.of_forall fun _ _ _ _ _ _ => by simp [exampleModel, Model.S]
  eq_p := Eventually.of_forall fun _ _ _ _ => by simp [exampleModel]
  eq_v := Eventually.of_forall fun _ _ _ => by simp
  Dv := fun _ _ _ _ => 0
  p_h2 := isBochnerSobolev_zero
  v_h1 := fun _ => isBochnerSobolev_zero

/-- The estimate quantity (2.14) of the zero solution is `0`. -/
theorem normSum_zeroSolution {d : ℕ} (K χ b : ℝ) (Ω : Set (E d)) (T : ℝ)
    (sφ ℓ sσ kp q : ℝ≥0∞) : (zeroSolution K χ b Ω T sφ ℓ sσ kp q).normSum = 0 := by
  simp [RegularWeakSolution.normSum, zeroSolution, bochnerSobolevNorm, witnessSobolevNorm_zero,
    dualNorm_zero]

/-- The hypotheses of the three-dimensional existence theorem hold together: the unit ball, the
example data at `χ = 1/2`, and a weak solution in the sense of Definition 2.1 with the regularity
(2.13) and estimate quantity `0` for `K = b = 1`. -/
theorem threeDimensional_hypotheses_nonvacuous :
    IsBoundedC3Domain (ball (0 : E 3) 1) ∧ DataAssumptions (exampleModel 3) (ball 0 1) 1 ∧
      CoefficientAssumptions (exampleModel 3) (1 / 2) ∧
      ∃ (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ)
        (S : RegularWeakSolution (exampleModel 3) 1 (1 / 2) 1 (ball 0 1) 1 (8 / 5) 5 (5 / 4)
          (8 / 5) (8 / 7) φ μ σ p v), S.normSum = 0 :=
  ⟨isBoundedC3Domain_ball, dataAssumptions_exampleModel _ _,
    coefficientAssumptions_exampleModel 3, _, _, _, _, _, zeroSolution _ _ _ _ _ _ _ _ _ _,
    normSum_zeroSolution _ _ _ _ _ _ _ _ _ _⟩

/-! ### Weak derivatives: a nonzero witness -/

theorem foldr_single_apply {d : ℕ} (i : Fin d) (ψ : E d → ℝ) (l : List (Fin d)) (hl : l.Nodup) :
    l.foldr (fun j φ => (partialDeriv j)^[(Pi.single i 1 : Fin d → ℕ) j] φ) ψ =
      if i ∈ l then partialDeriv i ψ else ψ := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldr_cons, ih hl.2, List.mem_cons]
    by_cases hji : j = i
    · subst hji
      simp [hl.1]
    · have : (Pi.single i 1 : Fin d → ℕ) j = 0 := Pi.single_eq_of_ne hji _
      rw [this]
      simp [Ne.symm hji]

theorem mixedDeriv_single_apply {d : ℕ} (i : Fin d) (ψ : E d → ℝ) :
    mixedDeriv (Pi.single i 1) ψ = partialDeriv i ψ := by
  rw [mixedDeriv, foldr_single_apply i ψ _ (List.nodup_finRange d)]
  simp

/-- Integration by parts against a test function on `Ω`: for `f` differentiable everywhere with
`f` and `∂ᵢ f` continuous, `∫_Ω f ∂ᵢψ = -∫_Ω (∂ᵢ f) ψ`. -/
theorem setIntegral_mul_partialDeriv {d : ℕ} {Ω : Set (E d)} {f : E d → ℝ} (i : Fin d)
    (hf : Differentiable ℝ f) (hfc : Continuous f) (hfc' : Continuous (partialDeriv i f))
    {ψ : E d → ℝ} (hψ : IsTestFunctionOn Ω ψ) :
    ∫ x in Ω, f x * partialDeriv i ψ x = -∫ x in Ω, partialDeriv i f x * ψ x := by
  obtain ⟨hs, hc, hsub⟩ := hψ
  set v : E d := EuclideanSpace.single i 1 with hv
  have hdiff : Differentiable ℝ ψ := hs.differentiable (by simp)
  have hcontd : Continuous fun x => fderiv ℝ ψ x v :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs' : HasCompactSupport fun x => fderiv ℝ ψ x v :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E d →L[ℝ] ℝ => L v) (by simp)
  have h1 : Integrable fun x => fderiv ℝ f x v * ψ x :=
    (hfc'.mul hs.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h2 : Integrable fun x => f x * fderiv ℝ ψ x v :=
    (hfc.mul hcontd).integrable_of_hasCompactSupport hcs'.mul_left
  have h3 : Integrable fun x => f x * ψ x :=
    (hfc.mul hs.continuous).integrable_of_hasCompactSupport hc.mul_left
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3 (fun x _ => hf x)
    (fun x _ => hdiff x)
  have z1 : ∀ x ∉ Ω, f x * partialDeriv i ψ x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport ψ := fun h => hx (hsub h)
    have h0 : fderiv ℝ ψ x = 0 :=
      Function.notMem_support.mp fun h => hx' (support_fderiv_subset ℝ h)
    simp [partialDeriv, h0]
  have z2 : ∀ x ∉ Ω, partialDeriv i f x * ψ x = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    setIntegral_eq_integral_of_forall_compl_eq_zero z2]
  exact key

/-- The first coordinate `x ↦ x₀` has weak derivative `∂₀ x₀ = 1` on every set. -/
theorem isWeakDerivOn_coord (Ω : Set (E 3)) :
    CylinderSobolev.IsWeakDerivOn Ω (Pi.single 0 1)
      (EuclideanSpace.proj (0 : Fin 3) : E 3 →L[ℝ] ℝ) fun _ => 1 := by
  set p : E 3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3) with hp
  have hd : partialDeriv 0 (p : E 3 → ℝ) = fun _ => 1 := by
    funext x
    simp only [partialDeriv, ContinuousLinearMap.fderiv, hp]
    simp
  refine ⟨p.continuous.locallyIntegrable.locallyIntegrableOn Ω,
    continuous_const.locallyIntegrable.locallyIntegrableOn Ω, fun ψ hψ => ?_⟩
  rw [mixedDeriv_single_apply,
    setIntegral_mul_partialDeriv (f := (p : E 3 → ℝ)) 0 (p.differentiable (𝕜 := ℝ)) p.continuous
      (by rw [hd]; exact continuous_const) hψ, hd]
  simp

/-- A nonzero constant has weak first derivatives `0` on every set. -/
theorem isWeakDerivOn_const_single {d : ℕ} (Ω : Set (E d)) (c : ℝ) (i : Fin d) :
    CylinderSobolev.IsWeakDerivOn Ω (Pi.single i 1) (fun _ => c) fun _ => 0 := by
  refine ⟨continuous_const.locallyIntegrable.locallyIntegrableOn Ω,
    continuous_const.locallyIntegrable.locallyIntegrableOn Ω, fun ψ hψ => ?_⟩
  have hd : partialDeriv i (fun _ : E d => c) = fun _ => 0 := by
    funext x
    simp [partialDeriv]
  rw [mixedDeriv_single_apply,
    setIntegral_mul_partialDeriv (f := fun _ : E d => c) i (differentiable_const c)
      continuous_const (by rw [hd]; exact continuous_const) hψ, hd]
  simp

/-- A multi-index of order at most `1` is `0` or a unit vector. -/
theorem eq_zero_or_single_of_sum_le_one {d : ℕ} {α : Fin d → ℕ} (h : ∑ i, α i ≤ 1) :
    α = 0 ∨ ∃ i, α = Pi.single i 1 := by
  by_cases h0 : ∀ i, α i = 0
  · exact Or.inl (funext h0)
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  have hle : α i ≤ 1 :=
    le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)) h
  refine Or.inr ⟨i, funext fun j => ?_⟩
  by_cases hji : j = i
  · subst hji
    simp only [Pi.single_eq_same]
    omega
  · rw [Pi.single_eq_of_ne hji]
    have hpair : α i + α j ≤ ∑ k, α k := by
      have := Finset.sum_le_sum_of_subset (f := α) (Finset.subset_univ {i, j})
      rwa [Finset.sum_pair (Ne.symm hji)] at this
    omega

/-- The constant `1` lies in `H¹(Ω)` on a set of finite measure, with witnesses `D 0 = 1` and
`D α = 0` otherwise. -/
theorem isSobolevWitness_one {d : ℕ} (Ω : Set (E d)) [IsFiniteMeasure (volume.restrict Ω)] :
    IsSobolevWitness 1 2 Ω (fun _ => 1) fun α => if α = 0 then fun _ => 1 else fun _ => 0 := by
  refine ⟨memLp_const 1, fun α hα => ?_⟩
  rcases eq_zero_or_single_of_sum_le_one hα with rfl | ⟨i, rfl⟩
  · refine ⟨by simpa using memLp_const (1 : ℝ), ?_⟩
    simp only [↓reduceIte]
    exact CylinderSobolev.isWeakDerivOn_zero_self
      (continuous_const.locallyIntegrable.locallyIntegrableOn Ω)
  · have hne : (Pi.single i 1 : Fin d → ℕ) ≠ 0 := by
      intro h
      have := congrFun h i
      simp at this
    simp only [hne, ↓reduceIte]
    exact ⟨MemLp.zero, isWeakDerivOn_const_single Ω 1 i⟩

/-- At order `0` the witness norm is the `Lᵖ` norm of `D 0`: the only multi-index of order `0`
is `0` (`CylinderSobolev.multiIndices_zero`). -/
theorem witnessSobolevNorm_zero_order {d : ℕ} {p : ℝ≥0∞} {Ω : Set (E d)}
    (D : (Fin d → ℕ) → E d → ℝ) :
    witnessSobolevNorm 0 p Ω D = eLpNorm (D 0) p (volume.restrict Ω) := by
  rw [witnessSobolevNorm, CylinderSobolev.multiIndices_zero, Finset.sum_singleton]

/-! ### Boundary traces: the constant `1` -/

/-- A smooth bump on `ℝ³` equal to `1` on the closed ball of radius `2`. -/
noncomputable def plateauBump : ContDiffBump (0 : E 3) := ⟨2, 3, by norm_num, by norm_num⟩

theorem plateauBump_eq_one {x : E 3} (hx : ‖x‖ ≤ 2) : plateauBump x = 1 :=
  plateauBump.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hx)

/-- On the unit ball of `ℝ³`, the constant `1` with witnesses `D 0 = 1` and `D α = 0` otherwise
has boundary trace `1` for `p = ⊤`: the constant sequence `plateauBump` approximates it with no
error, since it equals `1` on a neighbourhood of the closed unit ball. -/
theorem isTraceOn_one :
    IsTraceOn ⊤ (ball (0 : E 3) 1) (fun _ => 1)
      (fun α => if α = 0 then fun _ => 1 else fun _ => 0) fun _ => 1 := by
  have hzero : ∀ μ : Measure (E 3), (∀ᵐ x ∂μ, x ∈ closedBall (0 : E 3) 1) →
      eLpNorm ((plateauBump : E 3 → ℝ) - fun _ => 1) ⊤ μ = 0 := by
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
  have hderiv : ∀ i : Fin 3, eLpNorm (partialDeriv i (plateauBump : E 3 → ℝ) - fun _ => 0) ⊤
      (volume.restrict (ball (0 : E 3) 1)) = 0 := by
    intro i
    have hae : (partialDeriv i (plateauBump : E 3 → ℝ) - fun _ => 0)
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
      simp [partialDeriv, h0]
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  refine ⟨memLp_top_const 1, fun _ => plateauBump,
    fun _ => ⟨plateauBump.contDiff, plateauBump.hasCompactSupport⟩, ?_, fun i => ?_, ?_⟩
  · simp only [hzero _ hball]
    exact tendsto_const_nhds
  · have hne : (Pi.single i 1 : Fin 3 → ℕ) ≠ 0 := by
      intro h
      have := congrFun h i
      simp at this
    simp only [hne, ↓reduceIte, hderiv]
    exact tendsto_const_nhds
  · simp only [hzero _ hsurf]
    exact tendsto_const_nhds

/-! ### Weak time derivatives: the initial datum matters -/

instance : Fact (volume (ball (0 : E 3) 1) < ⊤) := ⟨measure_ball_lt_top⟩

/-- For `θ ∈ C_c^∞(ℝ)` with `tsupport θ ⊆ (-∞, 1)`, `∫₀¹ θ' = -θ(0)`. -/
theorem integral_Ioo_deriv {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ Iio 1) :
    ∫ t in Ioo 0 1, deriv θ t = -θ 0 := by
  have hdiff : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hcont : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  have h1 : θ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl 1 (hs h)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hdiff x).hasDerivAt)
      (hcont.intervalIntegrable 0 1), h1, zero_sub]

/-- A function constant in time with matching initial datum: `u ≡ c`, `u₀ = c` and `∂ₜu = 0`
satisfy the weak time-derivative predicate on the unit ball of `ℝ³` and `(0, 1)`. -/
theorem isWeakTimeDerivDual_const (c : ℝ) :
    IsWeakTimeDerivDual 2 2 (ball (0 : E 3) 1) 1 (fun _ _ => c) (fun _ => c) fun _ _ => 0 := by
  have hT : volume (Ioo (0 : ℝ) 1) < ⊤ := by simp
  have hc : eLpNorm (fun _ : E 3 => c) 2 (volume.restrict (ball (0 : E 3) 1)) < ⊤ :=
    (memLp_const c).eLpNorm_lt_top
  refine ⟨memLp_const c, aestronglyMeasurable_const, Eventually.of_forall fun _ => memLp_const c,
    ?_, fun _ _ _ => aestronglyMeasurable_const, ?_, fun ζ D _ θ hθ _ hs => ?_⟩
  · rw [eLpNorm_one_eq_lintegral_eNorm, lintegral_const]
    · exact ENNReal.mul_lt_top (by simpa using hc) (by simp)
    · exact aestronglyMeasurable_const
  · simp [dualNorm]
  · rw [integral_mul_const, integral_Ioo_deriv hθ hs]
    simp

/-- A mismatched initial datum fails: if `c' ≠ c`, then `u ≡ c` with `∂ₜu = 0` does not have
initial value `c'` in the weak sense. -/
theorem not_isWeakTimeDerivDual_const {c c' : ℝ} (h : c' ≠ c) :
    ¬ IsWeakTimeDerivDual 2 2 (ball (0 : E 3) 1) 1 (fun _ _ => c) (fun _ => c') fun _ _ => 0 := by
  intro hW
  let θ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hθ0 : θ 0 = 1 := θ.one_of_mem_closedBall (by simp [θ])
  have hθs : tsupport θ ⊆ Iio 1 := by
    rw [θ.tsupport_eq]
    intro t ht
    simp only [mem_closedBall, Real.dist_eq, sub_zero, θ] at ht
    exact (abs_le.mp ht).2.trans_lt (by norm_num)
  have hid := hW.2.2.2.2.2.2 (fun _ => 1) _ (isSobolevWitness_one (ball (0 : E 3) 1)) θ
    θ.contDiff θ.hasCompactSupport hθs
  rw [integral_mul_const, integral_Ioo_deriv θ.contDiff hθs, hθ0] at hid
  simp only [mul_one, integral_const, smul_eq_mul, mul_zero] at hid
  have hpos : 0 < (volume.restrict (ball (0 : E 3) 1)).real univ := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have : ((volume.restrict (ball (0 : E 3) 1)).real univ) * (c - c') = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hpos.ne' h1
  · exact h (by linarith)

/-! ### Space-time test functions and convergence against them -/

/-- The product bump `θ(t) ζ(x)` with `θ` a bump on `[1/4, 3/4]` and `ζ` a bump on the ball of
radius `1/4`. -/
noncomputable def productBump (t : ℝ) (x : E 3) : ℝ :=
  (⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ : ContDiffBump (1 / 2 : ℝ)) t *
    (⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : E 3)) x

theorem productBump_support_subset {z : ℝ × E 3} (hz : productBump z.1 z.2 ≠ 0) :
    z ∈ closedBall (1 / 2 : ℝ) (1 / 4) ×ˢ closedBall (0 : E 3) (1 / 4) := by
  set θ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set ζ : ContDiffBump (0 : E 3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have h1 : θ z.1 ≠ 0 := left_ne_zero_of_mul hz
  have h2 : ζ z.2 ≠ 0 := right_ne_zero_of_mul hz
  have m1 : z.1 ∈ Function.support θ := h1
  have m2 : z.2 ∈ Function.support ζ := h2
  rw [θ.support_eq] at m1
  rw [ζ.support_eq] at m2
  exact ⟨ball_subset_closedBall m1, ball_subset_closedBall m2⟩

theorem isCylinderTestFunction_productBump :
    CylinderSobolev.IsCylinderTestFunction 1 (ball (0 : E 3) 1) productBump := by
  set θ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set ζ : ContDiffBump (0 : E 3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hK : IsClosed (closedBall (1 / 2 : ℝ) (1 / 4) ×ˢ closedBall (0 : E 3) (1 / 4)) :=
    isClosed_closedBall.prod isClosed_closedBall
  have htsub : tsupport (Function.uncurry productBump) ⊆
      closedBall (1 / 2 : ℝ) (1 / 4) ×ˢ closedBall (0 : E 3) (1 / 4) :=
    closure_minimal (fun z hz => productBump_support_subset hz) hK
  refine ⟨?_, ?_, htsub.trans ?_⟩
  · exact (θ.contDiff.comp contDiff_fst).mul (ζ.contDiff.comp contDiff_snd)
  · exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
      (isClosed_tsupport _) htsub
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    simp only [mem_closedBall, Real.dist_eq] at ht
    rw [mem_closedBall, dist_zero_right] at hx
    refine ⟨⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩, ?_⟩
    rw [mem_ball, dist_zero_right]
    linarith

theorem integral_productBump_pos :
    0 < ∫ z in Ioo 0 1 ×ˢ ball (0 : E 3) 1, productBump z.1 z.2 := by
  set θ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set ζ : ContDiffBump (0 : E 3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hzero : ∀ z ∉ Ioo 0 1 ×ˢ ball (0 : E 3) 1, productBump z.1 z.2 = 0 := by
    intro z hz
    by_contra hne
    exact hz (isCylinderTestFunction_productBump.2.2 (subset_tsupport _ hne))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, Measure.volume_eq_prod]
  have : (fun z : ℝ × E 3 => productBump z.1 z.2) = fun z => θ z.1 * ζ z.2 := rfl
  rw [this, integral_prod_mul (fun t => θ t) (fun x => ζ x)]
  exact mul_pos θ.integral_pos ζ.integral_pos

/-- The zero function is a test function on every cylinder. -/
theorem isCylinderTestFunction_zero {d : ℕ} (Ω : Set (E d)) (T : ℝ) :
    CylinderSobolev.IsCylinderTestFunction T Ω fun _ _ => 0 := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
  have : Function.uncurry (fun (_ : ℝ) (_ : E d) => (0 : ℝ)) = 0 := rfl
  rw [this, tsupport_zero]
  exact empty_subset _

/-- The constant `1` is not a test function on `(0, T) × Ω`: its support is everything. -/
theorem not_isCylinderTestFunction_one {d : ℕ} (Ω : Set (E d)) (T : ℝ) :
    ¬ CylinderSobolev.IsCylinderTestFunction T Ω fun _ _ => (1 : ℝ) := by
  rintro ⟨-, -, hs⟩
  have hmem : ((T + 1, 0) : ℝ × E d) ∈
      tsupport (Function.uncurry fun (_ : ℝ) (_ : E d) => (1 : ℝ)) :=
    subset_tsupport _ (by simp [Function.uncurry])
  have := (hs hmem).1.2
  linarith

/-- A sequence `(1 + 1/(j+1)) w` converges to `w` against test functions. -/
theorem tendstoAgainstTest_scale {d : ℕ} (Ω : Set (E d)) (T : ℝ) (w : ℝ → E d → ℝ) :
    TendstoAgainstTest Ω T (fun j t x => (1 + 1 / ((j : ℝ) + 1)) * w t x) w := by
  intro ψ _
  have hrw : ∀ j : ℕ, (∫ z in Ioo 0 T ×ˢ Ω, (1 + 1 / ((j : ℝ) + 1)) * w z.1 z.2 * ψ z.1 z.2) =
      (1 + 1 / ((j : ℝ) + 1)) * ∫ z in Ioo 0 T ×ˢ Ω, w z.1 z.2 * ψ z.1 z.2 := by
    intro j
    rw [← integral_const_mul]
    congr 1
    funext z
    ring
  simp only [hrw]
  have hlim : Tendsto (fun j : ℕ => 1 + 1 / ((j : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hlim
  simpa using hlim.mul_const (∫ z in Ioo 0 T ×ˢ Ω, w z.1 z.2 * ψ z.1 z.2)

/-- The constants `uⱼ = j` do not converge to `0` against test functions: against the product
bump the integrals are `j` times a positive number. -/
theorem not_tendstoAgainstTest_natCast :
    ¬ TendstoAgainstTest (ball (0 : E 3) 1) 1 (fun j _ _ => (j : ℝ)) fun _ _ => 0 := by
  intro h
  have hlim := h productBump isCylinderTestFunction_productBump
  simp only [zero_mul, MeasureTheory.integral_zero] at hlim
  have hrw : ∀ j : ℕ, (∫ z in Ioo 0 1 ×ˢ ball (0 : E 3) 1, (j : ℝ) * productBump z.1 z.2) =
      (j : ℝ) * ∫ z in Ioo 0 1 ×ˢ ball (0 : E 3) 1, productBump z.1 z.2 :=
    fun j => integral_const_mul _ _
  simp only [hrw] at hlim
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_natCast_atTop_atTop.atTop_mul_const integral_productBump_pos) 0 hlim

end DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
