/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Lattice.SmoothingParameter
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MathlibExt.Analysis.Distribution.GaussianSchwartz
import MathlibExt.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Moments of the discrete Gaussian above twice the smoothing parameter

Let `L` be a full-rank lattice in a finite-dimensional real inner-product space, `0 < ε < 1`,
and `s > 0` with `s ≥ 2 η_ε(L)`. For `x` drawn from the discrete Gaussian `D_{L,s,c}`, the vector
`x - c` and its squared norm are integrable, the mean of `⟪x - c, u⟫` in every unit direction `u`
is at most `ε / (1 - ε) * s` in absolute value, and the second moment of `⟪x - c, u⟫` is within
`ε / (1 - ε) * s²` of `s² / (2π)`. Summing over an orthonormal basis bounds `‖𝔼[x - c]‖²` and
`𝔼 ‖x - c‖²` (`Cslib.Crypto.DiscreteGaussian.discreteGaussian_moment_bounds`).

The proof applies Poisson summation to the Gaussian `ρ_{s,c}(x) = exp (-π ‖x - c‖² / s²)` alone:
for every center `c`, `∑_{x ∈ L} ρ_{s,c}(x) = K ∑_{y ∈ L^*} ρ_{1/s}(y) cos (2π ⟪y, c⟫)`, a sum
over the dual lattice `L^*`, with a constant `K` that does not depend on `c`; this follows from
the summation formula over `ℤ^ι` through a basis of `L`.
Moving the center to `c + t u` multiplies the weights by `exp (2π t ⟪x - c, u⟫ / s²)`, up to
the constant factor `exp (-π t² / s²)`, so the first and second directional moments are
derivatives at `t = 0` of these lattice sums. Difference quotients bound them: by convexity for
the first moment, and by dominated convergence for the second. The weighted dual terms with
`y ≠ 0` are bounded by `ρ_{2/s}(y)`, whose sum is at most `ε` because `s / 2 ≥ η_ε(L)`.
Micciancio and Regev apply Poisson summation to the moments themselves instead.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures* (Lemmas 4.2 and 4.3)][micciancio2007gaussian]
-/

set_option autoImplicit false

open MeasureTheory

namespace Cslib.Crypto.DiscreteGaussian

private lemma gaussianFunction_pos {E : Type*} [NormedAddCommGroup E] (s : ℝ) (c x : E) :
    0 < gaussianFunction s c x :=
  Real.exp_pos _

private lemma summable_gaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c : E) :
    Summable fun x : L => gaussianFunction s c (x : E) := by
  have h := ENNReal.summable_toReal (discreteGaussian_exists L s hs c).2.1
  exact h.congr fun x => ENNReal.toReal_ofReal (Real.exp_pos _).le

private lemma exists_integral_comp_eq {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (A : EuclideanSpace ℝ ι ≃L[ℝ] E) :
    ∃ J : ℝ, ∀ h : E → ℂ, ∫ t, h (A t) = J • ∫ v, h v := by
  obtain ⟨J, hmap⟩ : ∃ J : NNReal, Measure.map A volume = J • (volume : Measure E) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨J, fun h => ?_⟩
  calc ∫ t, h (A t) = ∫ y, h y ∂(Measure.map A volume) :=
        (integral_map_equiv A.toHomeomorph.toMeasurableEquiv h).symm
    _ = _ := by rw [hmap, integral_smul_nnreal_measure]; rfl

private lemma exists_schwartz_gaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (b : ℝ) (hb : 0 < b) :
    ∃ f : SchwartzMap E ℂ, ∀ v, f v = Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) := by
  obtain ⟨g, hg⟩ :=
    MathlibExt.Analysis.Distribution.GaussianSchwartzWanted.gaussian_mem_schwartz (E := E)
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℝ E (Real.sqrt b) (by positivity)).toContinuousLinearEquiv
  refine ⟨SchwartzMap.postcompCLM Complex.ofRealCLM
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g), fun v => ?_⟩
  simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, hg, Complex.ofRealCLM_apply, e]
  rw [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.smulOfNeZero_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hb.le, Complex.ofReal_exp]
  push_cast
  ring_nf

open Cslib.Crypto.SmoothingParameter

private lemma innerₗ_nondegenerate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (innerₗ E : LinearMap.BilinForm ℝ E).Nondegenerate :=
  ⟨fun x hx => by simpa using hx x, fun y hy => by simpa using hy y⟩

private lemma inner_dualBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Finite ι] [DecidableEq ι] (B : Module.Basis ι ℝ E) (x : E) (i : ι) :
    inner ℝ x (LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate B i) =
      B.repr x i := by
  have h := LinearMap.BilinForm.dualBasis_repr_apply innerₗ_nondegenerate
    (LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate B) x i
  rw [LinearMap.BilinForm.dualBasis_dualBasis innerₗ_nondegenerate
    (LinearMap.BilinForm.isSymm_iff.mpr isSymm_inner)] at h
  rw [h, innerₗ_apply_apply]

/-- The linear isomorphism `ℝ^ι → E` sending the standard basis to `B`. -/
private noncomputable def basisMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ E) :
    EuclideanSpace ℝ ι ≃L[ℝ] E :=
  (EuclideanSpace.equiv ι ℝ).trans B.equivFunL.symm

private lemma basisMap_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ E) (v : ι → ℝ) :
    basisMap B (WithLp.toLp 2 v) = ∑ i, v i • B i :=
  B.equivFun_symm_apply v

private lemma inner_basisMap_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι ℝ E) (x : E) (v : ι → ℝ) :
    inner ℝ ((basisMap B).symm x) (WithLp.toLp 2 v) =
      inner ℝ x
        (∑ i, v i • LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate B i) := by
  rw [PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_dualBasis]
  simp [basisMap, Module.Basis.equivFunL]

private lemma dualLattice_eq_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι ℤ L) :
    dualLattice L = Submodule.span ℤ (Set.range
      (LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate (b.ofZLatticeBasis ℝ L))) := by
  conv_lhs => rw [dualLattice, ← Module.Basis.ofZLatticeBasis_span ℝ L b]
  exact LinearMap.BilinForm.dualSubmodule_span_of_basis _ _ _

private lemma coe_equivFun_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ E) (m : ι → ℤ) :
    (((B.restrictScalars ℤ).equivFun.symm m : Submodule.span ℤ (Set.range B)) : E) =
      ∑ i, (m i : ℝ) • B i := by
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SetLike.val_smul, Module.Basis.restrictScalars_apply, Int.cast_smul_eq_zsmul]

private lemma coe_lattice_equivFun_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L) (n : ι → ℤ) :
    ((b.equivFun.symm n : L) : E) = ∑ i, (n i : ℝ) • b.ofZLatticeBasis ℝ L i := by
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SetLike.val_smul, Module.Basis.ofZLatticeBasis_apply, Int.cast_smul_eq_zsmul]

private lemma discreteTopology_dualLattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : DiscreteTopology (dualLattice L) := by
  classical
  rw [dualLattice_eq_span L (Module.Free.chooseBasis ℤ L)]
  infer_instance

private lemma isZLattice_dualLattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] [DiscreteTopology (dualLattice L)] : IsZLattice ℝ (dualLattice L) := by
  classical
  refine ⟨?_⟩
  rw [dualLattice_eq_span L (Module.Free.chooseBasis ℤ L)]
  exact ZSpan.span_top _

open scoped FourierTransform

/-- The dual-basis vector with integer coordinates `m`. -/
private noncomputable def dualVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι ℝ E) (m : ι → ℤ) : E :=
  ∑ i, (m i : ℝ) • LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate B i

private lemma fourier_comp_basisMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (B : Module.Basis ι ℝ E) (J : ℝ)
    (hJ : ∀ h : E → ℂ, ∫ t, h (basisMap B t) = J • ∫ v, h v) (f : SchwartzMap E ℂ)
    (m : ι → ℤ) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (basisMap B) f)
        (WithLp.toLp 2 (fun i => (m i : ℝ))) = J • 𝓕 (⇑f) (dualVec B m) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, ← hJ]
  congr 1
  ext t
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  rw [dualVec, ← inner_basisMap_symm, ContinuousLinearEquiv.symm_apply_apply]

private lemma ofReal_gaussianFunction {E : Type*} [NormedAddCommGroup E] (s : ℝ) (c x : E) :
    (gaussianFunction s c x : ℂ) =
      Complex.exp (-((Real.pi / s ^ 2 : ℝ) : ℂ) * (‖x - c‖ : ℂ) ^ 2) := by
  rw [gaussianFunction, Complex.ofReal_exp]
  push_cast
  ring_nf

private lemma tsum_gaussian_eq_dual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ L) (s : ℝ) (hs : 0 < s)
    (hsum : Summable fun m : ι → ℤ =>
      gaussianFunction (1 / s) 0 (dualVec (b.ofZLatticeBasis ℝ L) m)) :
    ∃ K : ℝ, ∀ c : E, ∑' x : L, gaussianFunction s c (x : E) =
      K * ∑' m : ι → ℤ, gaussianFunction (1 / s) 0 (dualVec (b.ofZLatticeBasis ℝ L) m) *
        Real.cos (2 * Real.pi * inner ℝ (dualVec (b.ofZLatticeBasis ℝ L) m) c) := by
  set B := b.ofZLatticeBasis ℝ L with hB
  obtain ⟨J, hJ⟩ := exists_integral_comp_eq (basisMap B)
  have hb : 0 < Real.pi / s ^ 2 := by positivity
  obtain ⟨f, hf⟩ := exists_schwartz_gaussian (E := E) (Real.pi / s ^ 2) hb
  set g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (basisMap B) f with hg
  set C : ℝ := J * (s ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2) with hC
  refine ⟨C, fun c => ?_⟩
  have key := SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace g ((basisMap B).symm (-c))
  have hL : ∀ n : ι → ℤ, g ((basisMap B).symm (-c) + WithLp.toLp 2 (fun i => (n i : ℝ))) =
      (gaussianFunction s c ((b.equivFun.symm n : L) : E) : ℂ) := by
    intro n
    rw [hg, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, map_add,
      ContinuousLinearEquiv.apply_symm_apply, basisMap_toLp, coe_lattice_equivFun_symm, hf,
      ofReal_gaussianFunction, neg_add_eq_sub]
  have hfour : ∀ w : E, 𝓕 (⇑f) w =
      (((s ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2) * gaussianFunction (1 / s) 0 w : ℝ) : ℂ) := by
    intro w
    have hfun : (⇑f : E → ℂ) =
        fun v => Complex.exp (-((Real.pi / s ^ 2 : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2) := funext hf
    have hre : 0 < (((Real.pi / s ^ 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; exact hb
    rw [hfun, fourier_gaussian_innerProductSpace hre w]
    have h1 : (Real.pi : ℂ) / ((Real.pi / s ^ 2 : ℝ) : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp
    have h2 : ((Module.finrank ℝ E : ℂ) / 2) = (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, h2, ← Complex.ofReal_cpow (sq_nonneg s), Complex.ofReal_mul, gaussianFunction,
      Complex.ofReal_exp, sub_zero]
    congr 2
    push_cast
    field_simp
  have hR : ∀ m : ι → ℤ, 𝓕 g (WithLp.toLp 2 (fun i => (m i : ℝ))) *
      (𝐞 (inner ℝ (WithLp.toLp 2 (fun i => (m i : ℝ)) : EuclideanSpace ℝ ι)
        ((basisMap B).symm (-c))) : ℂ) =
      ((C * gaussianFunction (1 / s) 0 (dualVec B m) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (-inner ℝ (dualVec B m) c) : ℝ) : ℂ) * Complex.I) := by
    intro m
    have hinner : inner ℝ (WithLp.toLp 2 (fun i => (m i : ℝ)) : EuclideanSpace ℝ ι)
        ((basisMap B).symm (-c)) = -inner ℝ (dualVec B m) c := by
      rw [real_inner_comm, inner_basisMap_symm, inner_neg_left, real_inner_comm]
      rfl
    rw [fourier_comp_basisMap B J hJ f m, hfour, Real.fourierChar_apply, hinner,
      Complex.real_smul, hC]
    push_cast
    ring
  have hLsum : ∑' n : ι → ℤ, g ((basisMap B).symm (-c) + WithLp.toLp 2 (fun i => (n i : ℝ))) =
      ((∑' x : L, gaussianFunction s c (x : E) : ℝ) : ℂ) := by
    rw [tsum_congr hL, Complex.ofReal_tsum]
    exact (b.equivFun.symm.toEquiv).tsum_eq (fun x : L => (gaussianFunction s c (x : E) : ℂ))
  rw [hLsum, tsum_congr hR] at key
  have hsumC : Summable fun m : ι → ℤ =>
      ((C * gaussianFunction (1 / s) 0 (dualVec B m) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (-inner ℝ (dualVec B m) c) : ℝ) : ℂ) * Complex.I) := by
    refine Summable.of_norm_bounded (hsum.mul_left |C|) fun m => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (gaussianFunction_pos _ _ _).le]
  have hre := congrArg Complex.re key
  rw [Complex.ofReal_re, Complex.re_tsum hsumC] at hre
  rw [hre, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_neg, Real.cos_neg]
  ring

/-- Integer coordinates in the dual basis parametrize the dual lattice. -/
private noncomputable def dualEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ L) :
    (ι → ℤ) ≃ dualLattice L :=
  ((LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate
    (b.ofZLatticeBasis ℝ L)).restrictScalars ℤ).equivFun.symm.toEquiv.trans
    (Equiv.subtypeEquivRight fun x => by rw [dualLattice_eq_span L b])

private lemma coe_dualEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ L) (m : ι → ℤ) :
    (dualEquiv L b m : E) = dualVec (b.ofZLatticeBasis ℝ L) m := by
  simp only [dualEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    LinearEquiv.coe_toEquiv]
  rw [coe_equivFun_symm]
  rfl

private lemma tsum_gaussian_eq_tsum_dualLattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ) (hs : 0 < s) :
    ∃ K : ℝ, ∀ c : E, ∑' x : L, gaussianFunction s c (x : E) =
      K * ∑' y : dualLattice L, gaussianFunction (1 / s) 0 (y : E) *
        Real.cos (2 * Real.pi * inner ℝ (y : E) c) := by
  classical
  have := discreteTopology_dualLattice L
  have := isZLattice_dualLattice L
  set b := Module.Free.chooseBasis ℤ L
  have hsum : Summable fun m =>
      gaussianFunction (1 / s) 0 (dualVec (b.ofZLatticeBasis ℝ L) m) := by
    have h := (dualEquiv L b).summable_iff.mpr
      (summable_gaussian (dualLattice L) (1 / s) (by positivity) 0)
    exact h.congr fun m => by simp only [Function.comp_apply, coe_dualEquiv]
  obtain ⟨K, hK⟩ := tsum_gaussian_eq_dual L b s hs hsum
  refine ⟨K, fun c => ?_⟩
  rw [hK c, ← (dualEquiv L b).tsum_eq]
  simp only [coe_dualEquiv]

open Filter Topology

private lemma gaussianFunction_inv {E : Type*} [NormedAddCommGroup E] (t : ℝ) (y : E) :
    gaussianFunction (1 / t) 0 y = Real.exp (-Real.pi * ‖y‖ ^ 2 * t ^ 2) := by
  rw [gaussianFunction, sub_zero, one_div, inv_pow, div_inv_eq_mul]

open scoped Classical in
private lemma gaussianMass_diff_zero_eq {E : Type*} [NormedAddCommGroup E] (M : Submodule ℤ E)
    (σ : ℝ) (hsum : Summable fun y : M => gaussianFunction σ 0 (y : E)) :
    gaussianMass σ 0 ((M : Set E) \ {0}) =
      ENNReal.ofReal (∑' y : M, if (y : E) = 0 then 0 else gaussianFunction σ 0 (y : E)) := by
  have hnn : ∀ y : M, 0 ≤ if (y : E) = 0 then 0 else gaussianFunction σ 0 (y : E) := fun y => by
    split_ifs
    · exact le_rfl
    · exact (gaussianFunction_pos _ _ _).le
  have hsum' : Summable fun y : M => if (y : E) = 0 then 0 else gaussianFunction σ 0 (y : E) :=
    hsum.of_nonneg_of_le hnn fun y => by
      split_ifs
      · exact (gaussianFunction_pos _ _ _).le
      · exact le_rfl
  rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum', gaussianMass,
    tsum_subtype ((M : Set E) \ {0}) (fun x => ENNReal.ofReal (gaussianFunction σ 0 x))]
  have h2 := tsum_subtype (M : Set E)
    (fun x => ENNReal.ofReal (if x = 0 then 0 else gaussianFunction σ 0 x))
  refine Eq.trans ?_ h2.symm
  congr 1
  ext x
  by_cases hx : x ∈ M <;> by_cases h0 : x = 0 <;> simp [Set.indicator, hx, h0]

private lemma gaussianMass_inv_anti {E : Type*} [NormedAddCommGroup E] (A : Set E) {t t' : ℝ}
    (ht' : 0 < t') (h : t' ≤ t) : gaussianMass (1 / t) 0 A ≤ gaussianMass (1 / t') 0 A := by
  refine tsum_le_tsum fun y => ENNReal.ofReal_le_ofReal ?_
  rw [gaussianFunction_inv, gaussianFunction_inv]
  have h2 : t' ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht'.le h 2
  have h3 : Real.pi * ‖(y : E)‖ ^ 2 * t' ^ 2 ≤ Real.pi * ‖(y : E)‖ ^ 2 * t ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  exact Real.exp_le_exp.mpr (by linarith)

private lemma gaussianMass_le_of_forall_gt {E : Type*} [NormedAddCommGroup E] (A : Set E)
    (r : ℝ) (a : ENNReal) (h : ∀ t, r < t → gaussianMass (1 / t) 0 A ≤ a) :
    gaussianMass (1 / r) 0 A ≤ a := by
  rw [gaussianMass, tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let g : ℝ → ENNReal := fun t =>
    ∑ y ∈ F, ENNReal.ofReal (Real.exp (-Real.pi * ‖(y : E)‖ ^ 2 * t ^ 2))
  have hg : Continuous g := by
    refine continuous_finsetSum _ fun y _ => ENNReal.continuous_ofReal.comp ?_
    fun_prop
  have hgt : ∀ t, r < t → g t ≤ a := fun t ht => by
    refine le_trans ?_ (h t ht)
    simp only [g, ← gaussianFunction_inv]
    exact sum_le_tsum F
  have hr : g r ≤ a := le_of_tendsto (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi r) fun t ht => hgt t ht)
  simpa only [g, ← gaussianFunction_inv] using hr

open scoped Classical in
private lemma exists_gaussianMass_dual_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (ε : ℝ) (hε : 0 < ε) :
    ∃ t, 0 < t ∧ gaussianMass (1 / t) 0 ((dualLattice L : Set E) \ {0}) ≤ ENNReal.ofReal ε := by
  have := discreteTopology_dualLattice L
  have := isZLattice_dualLattice L
  have hsum1 := summable_gaussian (dualLattice L) (1 / 1) (by norm_num) 0
  have hlim : Tendsto (fun t : ℝ => ∑' y : dualLattice L,
      if (y : E) = 0 then 0 else gaussianFunction (1 / t) 0 (y : E)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => ∑' y : dualLattice L,
        if (y : E) = 0 then 0 else gaussianFunction (1 / t) 0 (y : E)) atTop
        (𝓝 (∑' _y : dualLattice L, (0 : ℝ))) :=
      tendsto_tsum_of_dominated_convergence hsum1 (fun y => ?_) ?_
    · simpa using h
    · by_cases hy : (y : E) = 0
      · simp [hy]
      · simp only [hy, ite_false, gaussianFunction_inv]
        have hpos : 0 < Real.pi * ‖(y : E)‖ ^ 2 := by positivity
        have : Tendsto (fun t : ℝ => -Real.pi * ‖(y : E)‖ ^ 2 * t ^ 2) atTop atBot := by
          have h2 := (tendsto_pow_atTop (two_ne_zero (α := ℕ))).const_mul_atTop_of_neg
            (r := -Real.pi * ‖(y : E)‖ ^ 2) (by nlinarith)
          exact h2.congr fun t => rfl
        exact Real.tendsto_exp_atBot.comp this
    · filter_upwards [eventually_ge_atTop 1] with t ht y
      by_cases hy : (y : E) = 0
      · simp [hy, (gaussianFunction_pos _ _ _).le]
      · simp only [hy, ite_false, Real.norm_eq_abs, gaussianFunction_inv,
          abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (1 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi * ‖(y : E)‖ ^ 2)
        linarith
  obtain ⟨t, ht⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  refine ⟨t, ht.2, ?_⟩
  rw [gaussianMass_diff_zero_eq (dualLattice L) (1 / t)
    (summable_gaussian _ _ (one_div_pos.mpr ht.2) 0)]
  exact ENNReal.ofReal_le_ofReal ht.1.le

private lemma gaussianMass_dual_le_of_smoothing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (ε : ℝ) (hε : 0 < ε) (s : ℝ)
    (h : 2 * smoothingParameter L ε ≤ s) :
    gaussianMass (2 / s) 0 ((dualLattice L : Set E) \ {0}) ≤ ENNReal.ofReal ε := by
  rw [← one_div_div]
  refine gaussianMass_le_of_forall_gt _ _ _ fun t ht => ?_
  obtain ⟨t₀, ht₀, hm₀⟩ := exists_gaussianMass_dual_le L ε hε
  have hlt : sInf {s : ℝ | 0 < s ∧ gaussianMass (E := E) (1 / s) 0
      (↑(dualLattice L) \ {0}) ≤ ENNReal.ofReal ε} < t := by
    change smoothingParameter L ε < t
    linarith
  have hne : Set.Nonempty {s : ℝ | 0 < s ∧ gaussianMass (E := E) (1 / s) 0
      (↑(dualLattice L) \ {0}) ≤ ENNReal.ofReal ε} := ⟨t₀, ht₀, hm₀⟩
  obtain ⟨t', ⟨ht'pos, ht'⟩, ht't⟩ := exists_lt_of_csInf_lt hne hlt
  exact (gaussianMass_inv_anti _ ht'pos ht't.le).trans ht'

private lemma exp_sub_one_le_mul_exp (w : ℝ) :
    Real.exp w - 1 ≤ w * Real.exp w := by
  have h1 := Real.add_one_le_exp (-w)
  have h2 : Real.exp w * Real.exp (-w) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos w]

private lemma sq_le_exp_add_exp_neg (z : ℝ) : z ^ 2 ≤ Real.exp z + Real.exp (-z) - 2 := by
  have e1 : Real.exp z = Real.exp (z / 2) * Real.exp (z / 2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-z) = Real.exp (-(z / 2)) * Real.exp (-(z / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h : Real.exp z + Real.exp (-z) - 2 = (2 * Real.sinh (z / 2)) ^ 2 := by
    rw [Real.sinh_eq, e1, e2]
    linear_combination (2 : ℝ) * e3
  rw [h]
  have : (z / 2) ^ 2 ≤ Real.sinh (z / 2) ^ 2 := by
    rcases le_total 0 (z / 2) with hz | hz
    · exact pow_le_pow_left₀ hz (Real.self_le_sinh_iff.mpr hz) 2
    · have h1 : Real.sinh (z / 2) ≤ z / 2 := Real.sinh_le_self_iff.mpr hz
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ -(z / 2) - Real.sinh (z / 2))]
  nlinarith

private lemma exp_add_exp_neg_le (z : ℝ) :
    Real.exp z + Real.exp (-z) - 2 ≤ z ^ 2 * Real.exp (z ^ 2 / 2) := by
  have h1 := Real.cosh_le_exp_half_sq z
  rw [Real.cosh_eq] at h1
  have h2 := exp_sub_one_le_mul_exp (z ^ 2 / 2)
  linarith

private lemma abs_cos_add_add_cos_sub_le (a β : ℝ) :
    |Real.cos (a + β) + Real.cos (a - β) - 2 * Real.cos a| ≤ β ^ 2 := by
  rw [Real.cos_add, Real.cos_sub]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := β)
  have h2 := Real.cos_le_one β
  have h3 := Real.neg_one_le_cos a
  have h4 := Real.cos_le_one a
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h4)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ Real.cos a + 1)]

private lemma abs_tsum_le_of_le {β : Type*} {f g : β → ℝ} (hg : Summable g)
    (h : ∀ y, |f y| ≤ g y) : |∑' y, f y| ≤ ∑' y, g y := by
  simpa only [Real.norm_eq_abs] using
    tsum_of_norm_bounded hg.hasSum fun y => (Real.norm_eq_abs (f y)).le.trans (h y)

private lemma summable_mul_cos {β : Type*} {w : β → ℝ} (hw : ∀ y, 0 ≤ w y) (hws : Summable w)
    (θ b : β → ℝ) (t : ℝ) : Summable fun y => w y * Real.cos (θ y + t * b y) :=
  hws.of_norm_bounded fun y => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw y)]
    exact mul_le_of_le_one_right (hw y) (Real.abs_cos_le_one _)

private lemma abs_tsum_cos_sub_le {β : Type*} {w : β → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hws : Summable w) (θ b : β → ℝ) (hwb : Summable fun y => w y * |b y|) (t : ℝ) :
    |∑' y, w y * Real.cos (θ y + t * b y) - ∑' y, w y * Real.cos (θ y + 0 * b y)| ≤
      |t| * ∑' y, w y * |b y| := by
  rw [← (summable_mul_cos hw hws θ b t).tsum_sub (summable_mul_cos hw hws θ b 0),
    ← tsum_mul_left]
  refine abs_tsum_le_of_le (hwb.mul_left |t|) fun y => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw y)]
  have h := Real.abs_cos_sub_cos_le (θ y + t * b y) (θ y + 0 * b y)
  rw [show θ y + t * b y - (θ y + 0 * b y) = t * b y by ring, abs_mul] at h
  calc w y * |Real.cos (θ y + t * b y) - Real.cos (θ y + 0 * b y)| ≤ w y * (|t| * |b y|) :=
        mul_le_mul_of_nonneg_left h (hw y)
    _ = |t| * (w y * |b y|) := by ring

private lemma abs_tsum_cos_add_sub_le {β : Type*} {w : β → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hws : Summable w) (θ b : β → ℝ) (hwb2 : Summable fun y => w y * b y ^ 2) (t : ℝ) :
    |∑' y, w y * Real.cos (θ y + t * b y) + ∑' y, w y * Real.cos (θ y + -t * b y) -
        2 * ∑' y, w y * Real.cos (θ y + 0 * b y)| ≤ t ^ 2 * ∑' y, w y * b y ^ 2 := by
  have hs := (((summable_mul_cos hw hws θ b t).hasSum.add
    (summable_mul_cos hw hws θ b (-t)).hasSum).sub
    ((summable_mul_cos hw hws θ b 0).hasSum.mul_left 2))
  rw [← hs.tsum_eq, ← tsum_mul_left]
  refine abs_tsum_le_of_le (hwb2.mul_left (t ^ 2)) fun y => ?_
  have h := abs_cos_add_add_cos_sub_le (θ y) (t * b y)
  rw [show θ y + -t * b y = θ y - t * b y by ring, show θ y + 0 * b y = θ y by ring,
    show w y * Real.cos (θ y + t * b y) + w y * Real.cos (θ y - t * b y) -
      2 * (w y * Real.cos (θ y)) =
      w y * (Real.cos (θ y + t * b y) + Real.cos (θ y - t * b y) - 2 * Real.cos (θ y)) by ring,
    abs_mul, abs_of_nonneg (hw y)]
  calc w y * |Real.cos (θ y + t * b y) + Real.cos (θ y - t * b y) - 2 * Real.cos (θ y)| ≤
        w y * (t * b y) ^ 2 := mul_le_mul_of_nonneg_left h (hw y)
    _ = t ^ 2 * (w y * b y ^ 2) := by ring

private lemma tilt_zero {α : Type*} (ρ X : α → ℝ) (P : ℝ → ℝ) (κ A : ℝ)
    (htilt : ∀ t, ∑' x, ρ x * Real.exp (κ * t * X x) = Real.exp (A * t ^ 2) * P t) :
    P 0 = ∑' x, ρ x := by
  have h := htilt 0
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_mul] at h
  exact h.symm

/-- The one-sided convexity bound `e^z ≥ 1 + z` applied to tilted sums controls the first
moment by the dual sum. -/
private lemma abs_mul_tsum_mul_le {α β : Type*} (ρ X : α → ℝ) (P : ℝ → ℝ) (w θ b : β → ℝ)
    (K κ A : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A) (hρ : ∀ x, 0 ≤ ρ x) (hw : ∀ y, 0 ≤ w y)
    (hρs : Summable ρ) (hρX : Summable fun x => ρ x * X x)
    (htilt_s : ∀ t, Summable fun x => ρ x * Real.exp (κ * t * X x))
    (htilt : ∀ t, ∑' x, ρ x * Real.exp (κ * t * X x) = Real.exp (A * t ^ 2) * P t)
    (hP : ∀ t, P t = K * ∑' y, w y * Real.cos (θ y + t * b y))
    (hws : Summable w) (hwb : Summable fun y => w y * |b y|) :
    |κ * ∑' x, ρ x * X x| ≤ K * ∑' y, w y * |b y| := by
  set S1 := ∑' x, ρ x * X x
  set W := ∑' y, w y
  set T1 := ∑' y, w y * |b y|
  have hP0 := tilt_zero ρ X P κ A htilt
  have hW : 0 ≤ K * W := mul_nonneg hK (tsum_nonneg hw)
  have hPle : ∀ t, P t ≤ K * W := fun t => by
    rw [hP]
    exact mul_le_mul_of_nonneg_left ((summable_mul_cos hw hws θ b t).tsum_le_tsum
      (fun y => mul_le_of_le_one_right (hw y) (Real.cos_le_one _)) hws) hK
  have hPdiff : ∀ t, P t - P 0 ≤ |t| * (K * T1) := fun t => by
    have h := abs_tsum_cos_sub_le hw hws θ b hwb t
    rw [hP t, hP 0, ← mul_sub]
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hK
    linarith
  have hstep : ∀ t, κ * t * S1 ≤ Real.exp (A * t ^ 2) * P t - P 0 := fun t => by
    rw [← htilt t, hP0, ← tsum_mul_left, ← (htilt_s t).tsum_sub hρs]
    refine (hρX.mul_left (κ * t)).tsum_le_tsum (fun x => ?_) ((htilt_s t).sub hρs)
    have := Real.add_one_le_exp (κ * t * X x)
    nlinarith [hρ x]
  have hbound : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      |κ * S1| ≤ K * T1 + A * Real.exp A * (K * W) * τ := by
    intro τ hτ hτ1
    have he1 : 0 ≤ Real.exp (A * τ ^ 2) - 1 := by
      have := Real.add_one_le_exp (A * τ ^ 2)
      nlinarith [sq_nonneg τ]
    have he2 : Real.exp (A * τ ^ 2) - 1 ≤ A * Real.exp A * τ ^ 2 := by
      have h1 := exp_sub_one_le_mul_exp (A * τ ^ 2)
      have hτ2 : τ ^ 2 ≤ 1 := by nlinarith
      have h2 : Real.exp (A * τ ^ 2) ≤ Real.exp A :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_right hA hτ2)
      nlinarith [sq_nonneg τ]
    have hR : ∀ σ : ℝ, σ ^ 2 = τ ^ 2 → |σ| = τ → κ * σ * S1 ≤
        τ * (K * T1 + A * Real.exp A * (K * W) * τ) := by
      intro σ hσ hσa
      have h1 := hstep σ
      have h2 := hPdiff σ
      have h3 := mul_le_mul_of_nonneg_left (hPle σ) he1
      have h4 := mul_le_mul_of_nonneg_right he2 hW
      rw [hσ] at h1
      rw [hσa] at h2
      nlinarith
    have hpos := hR τ rfl (abs_of_pos hτ)
    have hneg := hR (-τ) (by ring) (by rw [abs_neg, abs_of_pos hτ])
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hlim : Tendsto (fun τ : ℝ => K * T1 + A * Real.exp A * (K * W) * τ) (𝓝[>] 0)
      (𝓝 (K * T1)) := by
    have h : Tendsto (fun τ : ℝ => K * T1 + A * Real.exp A * (K * W) * τ) (𝓝 0)
        (𝓝 (K * T1 + A * Real.exp A * (K * W) * 0)) := (by fun_prop : Continuous
          fun τ : ℝ => K * T1 + A * Real.exp A * (K * W) * τ).tendsto 0
    rw [mul_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with τ hτ
  exact hbound τ hτ.1 hτ.2.le

private lemma tendsto_P {β : Type*} (P : ℝ → ℝ) (w θ b : β → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hw : ∀ y, 0 ≤ w y) (hws : Summable w) (hwb : Summable fun y => w y * |b y|)
    (hP : ∀ t, P t = K * ∑' y, w y * Real.cos (θ y + t * b y)) :
    Tendsto P (𝓝 0) (𝓝 (P 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Tendsto (fun t : ℝ => |t| * (K * ∑' y, w y * |b y|)) (𝓝 0) (𝓝 0) := by
    have h := (by fun_prop : Continuous fun t : ℝ => |t| * (K * ∑' y, w y * |b y|)).tendsto 0
    simpa using h
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hc
  rw [Real.norm_eq_abs, hP t, hP 0, ← mul_sub, abs_mul, abs_of_nonneg hK, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (abs_tsum_cos_sub_le hw hws θ b hwb t) hK

private lemma tendsto_exp_sub_one_div_sq (A : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (A * t ^ 2) - 1) / t ^ 2) (𝓝[≠] 0) (𝓝 A) := by
  have hup : Tendsto (fun t : ℝ => A * Real.exp (A * t ^ 2)) (𝓝[≠] 0) (𝓝 A) := by
    have h := (by fun_prop : Continuous fun t : ℝ => A * Real.exp (A * t ^ 2)).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (pow_ne_zero 2 ht).symm
    rw [le_div_iff₀ ht2]
    linarith [Real.add_one_le_exp (A * t ^ 2)]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (pow_ne_zero 2 ht).symm
    rw [div_le_iff₀ ht2]
    nlinarith [exp_sub_one_le_mul_exp (A * t ^ 2)]

/-- Dominated convergence for the second symmetric difference quotient of the tilted sums
controls the second moment by the dual sum. -/
private lemma abs_sq_mul_tsum_sub_le {α β : Type*} (ρ X : α → ℝ) (P : ℝ → ℝ)
    (w θ b : β → ℝ) (K κ A δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hρ : ∀ x, 0 ≤ ρ x) (hw : ∀ y, 0 ≤ w y) (hρs : Summable ρ)
    (hdom : Summable fun x => ρ x * X x ^ 2 * Real.exp (δ * X x ^ 2))
    (htilt_s : ∀ t, Summable fun x => ρ x * Real.exp (κ * t * X x))
    (htilt : ∀ t, ∑' x, ρ x * Real.exp (κ * t * X x) = Real.exp (A * t ^ 2) * P t)
    (hP : ∀ t, P t = K * ∑' y, w y * Real.cos (θ y + t * b y))
    (hws : Summable w) (hwb : Summable fun y => w y * |b y|)
    (hwb2 : Summable fun y => w y * b y ^ 2) :
    |κ ^ 2 * ∑' x, ρ x * X x ^ 2 - 2 * A * P 0| ≤ K * ∑' y, w y * b y ^ 2 := by
  have hP0 := tilt_zero ρ X P κ A htilt
  set f : ℝ → α → ℝ := fun t x =>
    ρ x * (Real.exp (κ * t * X x) + Real.exp (κ * -t * X x) - 2) / t ^ 2 with hf
  have hlow : ∀ t x, t ≠ 0 → ρ x * (κ ^ 2 * X x ^ 2) ≤ f t x := fun t x ht => by
    have ht2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (pow_ne_zero 2 ht).symm
    rw [hf, le_div_iff₀ ht2]
    have h := sq_le_exp_add_exp_neg (κ * t * X x)
    rw [show -(κ * t * X x) = κ * -t * X x by ring] at h
    have := mul_le_mul_of_nonneg_left h (hρ x)
    nlinarith
  have hup : ∀ t x, t ≠ 0 →
      f t x ≤ ρ x * (κ ^ 2 * X x ^ 2 * Real.exp ((κ * t * X x) ^ 2 / 2)) := fun t x ht => by
    have ht2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (pow_ne_zero 2 ht).symm
    rw [hf, div_le_iff₀ ht2]
    have h := exp_add_exp_neg_le (κ * t * X x)
    rw [show -(κ * t * X x) = κ * -t * X x by ring] at h
    have := mul_le_mul_of_nonneg_left h (hρ x)
    nlinarith
  have hF : Tendsto (fun t => ∑' x, f t x) (𝓝[≠] 0)
      (𝓝 (∑' x, ρ x * (κ ^ 2 * X x ^ 2))) := by
    refine tendsto_tsum_of_dominated_convergence (hdom.mul_left (κ ^ 2)) (fun x => ?_) ?_
    · have hc : Tendsto (fun t => ρ x * (κ ^ 2 * X x ^ 2 * Real.exp ((κ * t * X x) ^ 2 / 2)))
          (𝓝[≠] 0) (𝓝 (ρ x * (κ ^ 2 * X x ^ 2))) := by
        have h := (by fun_prop : Continuous fun t : ℝ =>
          ρ x * (κ ^ 2 * X x ^ 2 * Real.exp ((κ * t * X x) ^ 2 / 2))).tendsto 0
        simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_div, Real.exp_zero, mul_one] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht using hlow t x ht
      · filter_upwards [self_mem_nhdsWithin] with t ht using hup t x ht
    · have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), κ ^ 2 * t ^ 2 / 2 < δ := by
        have h := (by fun_prop : Continuous fun t : ℝ => κ ^ 2 * t ^ 2 / 2).tendsto 0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_div] at h
        exact (h.eventually (gt_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0 x
      have h0 : 0 ≤ f t x := (mul_nonneg (hρ x) (by positivity)).trans (hlow t x ht0)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      refine (hup t x ht0).trans ?_
      have hexp : Real.exp ((κ * t * X x) ^ 2 / 2) ≤ Real.exp (δ * X x ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (X x))
        nlinarith
      have := mul_le_mul_of_nonneg_left hexp
        (mul_nonneg (hρ x) (by positivity : 0 ≤ κ ^ 2 * X x ^ 2))
      nlinarith
  have hFeq : ∀ t, t ≠ 0 → ∑' x, f t x =
      (Real.exp (A * t ^ 2) * (P t + P (-t)) - 2 * P 0) / t ^ 2 := by
    intro t ht
    have hs := ((((htilt_s t).hasSum.add (htilt_s (-t)).hasSum).sub
      (hρs.hasSum.mul_left 2)).div_const (t ^ 2))
    rw [show (fun x => f t x) = fun x => (ρ x * Real.exp (κ * t * X x) +
      ρ x * Real.exp (κ * -t * X x) - 2 * ρ x) / t ^ 2 from funext fun x => by
        simp only [hf]; ring]
    rw [hs.tsum_eq, htilt t, htilt (-t), ← hP0, neg_sq]
    ring
  have hT : Tendsto (fun t => (Real.exp (A * t ^ 2) - 1) / t ^ 2 * (P t + P (-t))) (𝓝[≠] 0)
      (𝓝 (A * (P 0 + P 0))) := by
    have hPc := tendsto_P P w θ b K hK hw hws hwb hP
    have hPc' : Tendsto (fun t => P (-t)) (𝓝 0) (𝓝 (P 0)) := by
      exact hPc.comp ((continuous_neg (G := ℝ)).tendsto' 0 0 neg_zero)
    exact (tendsto_exp_sub_one_div_sq A).mul ((hPc.add hPc').mono_left nhdsWithin_le_nhds)
  have hdiff := (hF.sub hT).abs
  have hlim : ∑' x, ρ x * (κ ^ 2 * X x ^ 2) - A * (P 0 + P 0) =
      κ ^ 2 * ∑' x, ρ x * X x ^ 2 - 2 * A * P 0 := by
    have h : ∑' x, ρ x * (κ ^ 2 * X x ^ 2) = κ ^ 2 * ∑' x, ρ x * X x ^ 2 := by
      rw [← tsum_mul_left]
      exact tsum_congr fun x => by ring
    rw [h]
    ring
  rw [hlim] at hdiff
  refine le_of_tendsto hdiff ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (pow_ne_zero 2 ht).symm
  rw [hFeq t ht, show (Real.exp (A * t ^ 2) * (P t + P (-t)) - 2 * P 0) / t ^ 2 -
    (Real.exp (A * t ^ 2) - 1) / t ^ 2 * (P t + P (-t)) = (P t + P (-t) - 2 * P 0) / t ^ 2 by
      ring, abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
  have h := abs_tsum_cos_add_sub_le hw hws θ b hwb2 t
  rw [hP t, hP (-t), hP 0, show K * ∑' y, w y * Real.cos (θ y + t * b y) +
    K * ∑' y, w y * Real.cos (θ y + -t * b y) - 2 * (K * ∑' y, w y * Real.cos (θ y + 0 * b y)) =
    K * (∑' y, w y * Real.cos (θ y + t * b y) + ∑' y, w y * Real.cos (θ y + -t * b y) -
      2 * ∑' y, w y * Real.cos (θ y + 0 * b y)) by ring, abs_mul, abs_of_nonneg hK]
  calc K * |∑' y, w y * Real.cos (θ y + t * b y) + ∑' y, w y * Real.cos (θ y + -t * b y) -
        2 * ∑' y, w y * Real.cos (θ y + 0 * b y)| ≤ K * (t ^ 2 * ∑' y, w y * b y ^ 2) :=
      mul_le_mul_of_nonneg_left h hK
    _ = (K * ∑' y, w y * b y ^ 2) * t ^ 2 := by ring

private lemma integrable_pmf {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] {F : Type*} [NormedAddCommGroup F] (p : PMF α) (f : α → F)
    (hf : Summable fun a => (p a).toReal * ‖f a‖) : Integrable f p.toMeasure := by
  refine ⟨AEStronglyMeasurable.of_discrete, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have h : ∀ a, ‖f a‖ₑ * p.toMeasure {a} = ENNReal.ofReal ((p a).toReal * ‖f a‖) := fun a => by
    rw [PMF.toMeasure_apply_singleton p a (measurableSet_singleton a),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top a),
      ofReal_norm, mul_comm]
  simp_rw [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun a => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) hf]
  exact ENNReal.ofReal_lt_top

private lemma sq_mul_gaussian_le {E : Type*} [NormedAddCommGroup E] (σ : ℝ) (hσ : 0 < σ)
    (c x : E) :
    ‖x - c‖ ^ 2 * gaussianFunction σ c x ≤
      4 * σ ^ 2 / (3 * Real.pi) * gaussianFunction (2 * σ) c x := by
  unfold gaussianFunction
  set r := ‖x - c‖
  set w := 3 * Real.pi * r ^ 2 / (4 * σ ^ 2)
  have key : w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
  have e : Real.exp (-Real.pi * r ^ 2 / σ ^ 2) =
      Real.exp (-Real.pi * r ^ 2 / (2 * σ) ^ 2) * Real.exp (-w) := by
    rw [← Real.exp_add]
    congr 1
    simp only [w]
    field_simp
    ring
  have hr : r ^ 2 = 4 * σ ^ 2 / (3 * Real.pi) * w := by
    simp only [w]
    field_simp
  have hB : r ^ 2 * Real.exp (-w) ≤ 4 * σ ^ 2 / (3 * Real.pi) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), hr]
    exact mul_le_mul_of_nonneg_left key (by positivity)
  rw [e]
  calc r ^ 2 * (Real.exp (-Real.pi * r ^ 2 / (2 * σ) ^ 2) * Real.exp (-w)) =
      Real.exp (-Real.pi * r ^ 2 / (2 * σ) ^ 2) * (r ^ 2 * Real.exp (-w)) := by ring
    _ ≤ Real.exp (-Real.pi * r ^ 2 / (2 * σ) ^ 2) * (4 * σ ^ 2 / (3 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
    _ = _ := by ring

private lemma summable_sq_mul_gaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (σ : ℝ) (hσ : 0 < σ) (c : E) :
    Summable fun x : L => ‖(x : E) - c‖ ^ 2 * gaussianFunction σ c (x : E) :=
  ((summable_gaussian L (2 * σ) (by positivity) c).mul_left _).of_nonneg_of_le
    (fun x => mul_nonneg (sq_nonneg _) (gaussianFunction_pos _ _ _).le)
    (fun x => sq_mul_gaussian_le σ hσ c x)

private lemma dual_gaussian_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (hs : 0 < s) (u : E) (hu : ‖u‖ = 1) (y : E) :
    s * |inner ℝ y u| * gaussianFunction (1 / s) 0 y ≤ gaussianFunction (2 / s) 0 y ∧
    s ^ 2 * inner ℝ y u ^ 2 * gaussianFunction (1 / s) 0 y ≤ gaussianFunction (2 / s) 0 y := by
  rw [show (2 : ℝ) / s = 1 / (s / 2) from (one_div_div s 2).symm, gaussianFunction_inv,
    gaussianFunction_inv]
  set a := Real.pi * ‖y‖ ^ 2 * s ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hz : |inner ℝ y u| ≤ ‖y‖ := by
    simpa [hu] using abs_real_inner_le_norm y u
  have hz2 : inner ℝ y u ^ 2 ≤ ‖y‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rwa [sq_abs] at this
  have hsz : s ^ 2 * inner ℝ y u ^ 2 ≤ a / Real.pi := by
    rw [ha, le_div_iff₀ Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hz2 (by positivity : 0 ≤ Real.pi * s ^ 2)
    linarith
  have hamgm : s * |inner ℝ y u| ≤ (1 + s ^ 2 * inner ℝ y u ^ 2) / 2 := by
    nlinarith [sq_nonneg (s * |inner ℝ y u| - 1), sq_abs (inner ℝ y u)]
  have key := Real.add_one_le_exp (3 * a / 4)
  have hpi := Real.two_le_pi
  have e1 : Real.exp (-Real.pi * ‖y‖ ^ 2 * s ^ 2) =
      Real.exp (-Real.pi * ‖y‖ ^ 2 * (s / 2) ^ 2) * Real.exp (-(3 * a / 4)) := by
    rw [← Real.exp_add]
    congr 1
    rw [ha]
    ring
  have hfac : a / Real.pi ≤ Real.exp (3 * a / 4) := by
    have : a / Real.pi ≤ a / 2 := div_le_div_of_nonneg_left ha0 (by norm_num) hpi
    linarith
  have hB : ∀ q : ℝ, q ≤ Real.exp (3 * a / 4) →
      q * Real.exp (-Real.pi * ‖y‖ ^ 2 * s ^ 2) ≤ Real.exp (-Real.pi * ‖y‖ ^ 2 * (s / 2) ^ 2) := by
    intro q hq
    rw [e1, Real.exp_neg]
    have h1 := Real.exp_pos (3 * a / 4)
    have h2 := Real.exp_pos (-Real.pi * ‖y‖ ^ 2 * (s / 2) ^ 2)
    calc q * (Real.exp (-Real.pi * ‖y‖ ^ 2 * (s / 2) ^ 2) * (Real.exp (3 * a / 4))⁻¹) =
        Real.exp (-Real.pi * ‖y‖ ^ 2 * (s / 2) ^ 2) * (q / Real.exp (3 * a / 4)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ Real.exp (-Real.pi * ‖y‖ ^ 2 * (s / 2) ^ 2) * 1 := by
          gcongr
          rw [div_le_one h1]
          exact hq
      _ = _ := mul_one _
  constructor
  · exact hB _ (by linarith)
  · exact hB _ (hsz.trans hfac)

private lemma gaussianFunction_mul_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : ℝ) (c u : E) (hu : ‖u‖ = 1) (t : ℝ) (x : E) :
    gaussianFunction s c x * Real.exp (2 * Real.pi / s ^ 2 * t * inner ℝ (x - c) u) =
      Real.exp (Real.pi / s ^ 2 * t ^ 2) * gaussianFunction s (c + t • u) x := by
  unfold gaussianFunction
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [show x - (c + t • u) = (x - c) - t • u by abel, norm_sub_sq_real (x - c) (t • u),
    inner_smul_right, norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs]
  ring

open scoped Classical in
/-- Directional bounds for the unnormalized moments. -/
private lemma directional_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (ε : ℝ) (hε_pos : 0 < ε) (hε_lt_one : ε < 1) (s : ℝ) (hs : 0 < s)
    (hsmoothing : 2 * smoothingParameter L ε ≤ s) (c u : E) (hu : ‖u‖ = 1) :
    |∑' x : L, gaussianFunction s c (x : E) * inner ℝ ((x : E) - c) u| ≤
      ε / (1 - ε) * s * ∑' x : L, gaussianFunction s c (x : E) ∧
    |∑' x : L, gaussianFunction s c (x : E) * inner ℝ ((x : E) - c) u ^ 2 -
      s ^ 2 / (2 * Real.pi) * ∑' x : L, gaussianFunction s c (x : E)| ≤
      ε / (1 - ε) * s ^ 2 * ∑' x : L, gaussianFunction s c (x : E) := by
  have := discreteTopology_dualLattice L
  have := isZLattice_dualLattice L
  obtain ⟨K, hK⟩ := tsum_gaussian_eq_tsum_dualLattice L s hs
  set Z := ∑' x : L, gaussianFunction s c (x : E) with hZ
  set ρ : L → ℝ := fun x => gaussianFunction s c (x : E) with hρ
  set X : L → ℝ := fun x => inner ℝ ((x : E) - c) u with hX
  set P : ℝ → ℝ := fun t => ∑' x : L, gaussianFunction s (c + t • u) (x : E) with hPdef
  set w : dualLattice L → ℝ := fun y => gaussianFunction (1 / s) 0 (y : E) with hw
  set θ : dualLattice L → ℝ := fun y => 2 * Real.pi * inner ℝ (y : E) c with hθ
  set b : dualLattice L → ℝ := fun y => 2 * Real.pi * inner ℝ (y : E) u with hb
  set v : dualLattice L → ℝ := fun y => gaussianFunction (2 / s) 0 (y : E) with hv
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => (gaussianFunction_pos _ _ _).le
  have hw0 : ∀ y, 0 ≤ w y := fun y => (gaussianFunction_pos _ _ _).le
  have hρs : Summable ρ := summable_gaussian L s hs c
  have hws : Summable w := summable_gaussian (dualLattice L) (1 / s) (by positivity) 0
  have hvs : Summable v := summable_gaussian (dualLattice L) (2 / s) (by positivity) 0
  -- the punctured dual masses
  set ε₂ := ∑' y : dualLattice L, if (y : E) = 0 then 0 else v y with hε₂def
  set ε₁ := ∑' y : dualLattice L, if (y : E) = 0 then 0 else w y with hε₁def
  have hite_nn : ∀ y : dualLattice L, 0 ≤ if (y : E) = 0 then 0 else v y := fun y => by
    split_ifs
    · exact le_rfl
    · exact (gaussianFunction_pos _ _ _).le
  have hite_s : Summable fun y : dualLattice L => if (y : E) = 0 then 0 else v y :=
    hvs.of_nonneg_of_le hite_nn fun y => by
      split_ifs
      · exact (gaussianFunction_pos _ _ _).le
      · exact le_rfl
  have hε₂ : ε₂ ≤ ε := by
    have h1 := gaussianMass_dual_le_of_smoothing L ε hε_pos s hsmoothing
    rw [gaussianMass_diff_zero_eq (dualLattice L) (2 / s) hvs] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hε_pos.le).mp h1
  have hwv : ∀ y : dualLattice L, w y ≤ v y := fun y => by
    simp only [hw, hv, gaussianFunction_inv, show (2 : ℝ) / s = 1 / (s / 2) from
      (one_div_div s 2).symm]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (s / 2) ^ 2 ≤ s ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi * ‖(y : E)‖ ^ 2)
    linarith
  have hε₁ : ε₁ ≤ ε₂ := by
    refine Summable.tsum_le_tsum (fun y => ?_) (hite_s.of_nonneg_of_le (fun y => by
      split_ifs
      · exact le_rfl
      · exact hw0 y) fun y => by
        split_ifs
        · exact le_rfl
        · exact hwv y) hite_s
    split_ifs
    · exact le_rfl
    · exact hwv y
  -- dual moment bounds
  have hwb_le : ∀ y, w y * |b y| ≤ 2 * Real.pi / s * (if (y : E) = 0 then 0 else v y) := by
    intro y
    by_cases hy : (y : E) = 0
    · simp [hb, hy]
    · simp only [hy, ite_false]
      have h := (dual_gaussian_bounds s hs u hu (y : E)).1
      have e : w y * |b y| = 2 * Real.pi / s * (s * |inner ℝ (y : E) u| * w y) := by
        simp only [hb, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h (by positivity)
  have hwb2_le : ∀ y, w y * b y ^ 2 ≤
      4 * Real.pi ^ 2 / s ^ 2 * (if (y : E) = 0 then 0 else v y) := by
    intro y
    by_cases hy : (y : E) = 0
    · simp [hb, hy]
    · simp only [hy, ite_false]
      have h := (dual_gaussian_bounds s hs u hu (y : E)).2
      have e : w y * b y ^ 2 = 4 * Real.pi ^ 2 / s ^ 2 * (s ^ 2 * inner ℝ (y : E) u ^ 2 * w y) := by
        simp only [hb]
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h (by positivity)
  have hwb : Summable fun y => w y * |b y| :=
    (hite_s.mul_left _).of_nonneg_of_le (fun y => mul_nonneg (hw0 y) (abs_nonneg _)) hwb_le
  have hwb2 : Summable fun y => w y * b y ^ 2 :=
    (hite_s.mul_left _).of_nonneg_of_le (fun y => mul_nonneg (hw0 y) (sq_nonneg _)) hwb2_le
  have hT1 : ∑' y, w y * |b y| ≤ 2 * Real.pi / s * ε₂ := by
    rw [hε₂def, ← tsum_mul_left]
    exact hwb.tsum_le_tsum hwb_le (hite_s.mul_left _)
  have hT2 : ∑' y, w y * b y ^ 2 ≤ 4 * Real.pi ^ 2 / s ^ 2 * ε₂ := by
    rw [hε₂def, ← tsum_mul_left]
    exact hwb2.tsum_le_tsum hwb2_le (hite_s.mul_left _)
  -- Poisson summation along the line `c + t u`
  have hP : ∀ t, P t = K * ∑' y, w y * Real.cos (θ y + t * b y) := fun t => by
    rw [hPdef]
    refine (hK (c + t • u)).trans (congrArg (K * ·) (tsum_congr fun y => ?_))
    simp only [hw, hθ, hb, inner_add_right, inner_smul_right]
    ring_nf
  -- tilting the center
  have htilt_pt : ∀ (t : ℝ) (x : L), ρ x * Real.exp (2 * Real.pi / s ^ 2 * t * X x) =
      Real.exp (Real.pi / s ^ 2 * t ^ 2) * gaussianFunction s (c + t • u) (x : E) := by
    intro t x
    exact gaussianFunction_mul_exp s c u hu t x
  have htilt_s : ∀ t, Summable fun x => ρ x * Real.exp (2 * Real.pi / s ^ 2 * t * X x) :=
    fun t => ((summable_gaussian L s hs (c + t • u)).mul_left _).congr fun x => (htilt_pt t x).symm
  have htilt : ∀ t, ∑' x, ρ x * Real.exp (2 * Real.pi / s ^ 2 * t * X x) =
      Real.exp (Real.pi / s ^ 2 * t ^ 2) * P t := fun t => by
    rw [tsum_congr (htilt_pt t), tsum_mul_left]
  -- the constant `K` is positive
  set C₀ := ∑' y, w y * Real.cos (θ y + 0 * b y) with hC₀def
  have hZK : Z = K * C₀ := by
    have h := hP 0
    simp only [hPdef, zero_smul, add_zero] at h
    exact h
  have hC₀ : 1 - ε₁ ≤ C₀ := by
    have hcs := summable_mul_cos hw0 hws θ b 0
    rw [hC₀def, hcs.tsum_eq_add_tsum_ite 0]
    have h0 : w 0 * Real.cos (θ 0 + 0 * b 0) = 1 := by
      simp [hw, hθ, hb, gaussianFunction]
    rw [h0]
    have hle : ∀ y : dualLattice L, -(if (y : E) = 0 then 0 else w y) ≤
        if y = 0 then 0 else w y * Real.cos (θ y + 0 * b y) := fun y => by
      by_cases hy : y = 0
      · simp [hy]
      · have hy' : (y : E) ≠ 0 := by simpa using hy
        simp only [hy, hy', ite_false]
        have := Real.neg_one_le_cos (θ y + 0 * b y)
        nlinarith [hw0 y]
    have hs1 : Summable fun y : dualLattice L => if (y : E) = 0 then 0 else w y :=
      hws.of_nonneg_of_le (fun y => by split_ifs; exacts [le_rfl, hw0 y])
        (fun y => by split_ifs; exacts [hw0 y, le_rfl])
    have hs2 : Summable fun y : dualLattice L =>
        if y = 0 then 0 else w y * Real.cos (θ y + 0 * b y) := by
      refine hws.of_norm_bounded fun y => ?_
      split_ifs
      · simpa using hw0 y
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 y)]
        exact mul_le_of_le_one_right (hw0 y) (Real.abs_cos_le_one _)
    have := hs1.neg.tsum_le_tsum hle hs2
    rw [tsum_neg] at this
    linarith
  have hZpos : 0 < Z := hρs.tsum_pos hρ0 0 (gaussianFunction_pos _ _ _)
  have hC₀pos : 0 < C₀ := by linarith
  have hKpos : 0 < K := by
    rw [hZK] at hZpos
    exact pos_of_mul_pos_left hZpos hC₀pos.le
  -- lattice-side summability
  have hXle : ∀ x : L, |X x| ≤ ‖(x : E) - c‖ := fun x => by
    simpa [hX, hu] using abs_real_inner_le_norm ((x : E) - c) u
  have hρX : Summable fun x => ρ x * X x := by
    refine (hρs.add (summable_sq_mul_gaussian L s hs c)).of_norm_bounded fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 x)]
    have h1 := hXle x
    have h2 : 0 ≤ 1 + ‖(x : E) - c‖ ^ 2 - |X x| := by nlinarith [sq_nonneg (‖(x : E) - c‖ - 1)]
    have h3 := mul_nonneg (hρ0 x) h2
    simp only [hρ] at h3 ⊢
    linarith
  have hdom : Summable fun x =>
      ρ x * X x ^ 2 * Real.exp (3 * Real.pi / (4 * s ^ 2) * X x ^ 2) := by
    refine (summable_sq_mul_gaussian L (2 * s) (by positivity) c).of_nonneg_of_le
      (fun x => mul_nonneg (mul_nonneg (hρ0 x) (sq_nonneg _)) (Real.exp_pos _).le) fun x => ?_
    have hX2 : X x ^ 2 ≤ ‖(x : E) - c‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hXle x) 2
      rwa [sq_abs] at this
    have he : ρ x * Real.exp (3 * Real.pi / (4 * s ^ 2) * ‖(x : E) - c‖ ^ 2) =
        gaussianFunction (2 * s) c (x : E) := by
      simp only [hρ, gaussianFunction]
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have hexp : Real.exp (3 * Real.pi / (4 * s ^ 2) * X x ^ 2) ≤
        Real.exp (3 * Real.pi / (4 * s ^ 2) * ‖(x : E) - c‖ ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hX2 (by positivity))
    calc ρ x * X x ^ 2 * Real.exp (3 * Real.pi / (4 * s ^ 2) * X x ^ 2) ≤
        ρ x * ‖(x : E) - c‖ ^ 2 * Real.exp (3 * Real.pi / (4 * s ^ 2) * ‖(x : E) - c‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX2 (hρ0 x)) hexp (Real.exp_pos _).le
            (mul_nonneg (hρ0 x) (sq_nonneg _))
      _ = ‖(x : E) - c‖ ^ 2 * (ρ x * Real.exp (3 * Real.pi / (4 * s ^ 2) * ‖(x : E) - c‖ ^ 2)) := by
          ring
      _ = ‖(x : E) - c‖ ^ 2 * gaussianFunction (2 * s) c (x : E) := by rw [he]
  -- the abstract moment estimates
  have hM := abs_mul_tsum_mul_le ρ X P w θ b K (2 * Real.pi / s ^ 2) (Real.pi / s ^ 2)
    hKpos.le (by positivity) hρ0 hw0 hρs hρX htilt_s htilt hP hws hwb
  have hV := abs_sq_mul_tsum_sub_le ρ X P w θ b K (2 * Real.pi / s ^ 2) (Real.pi / s ^ 2)
    (3 * Real.pi / (4 * s ^ 2)) hKpos.le (by positivity) hρ0 hw0 hρs hdom htilt_s htilt hP
    hws hwb hwb2
  have hP0 : P 0 = Z := by
    simp only [hPdef, zero_smul, add_zero]
    rfl
  rw [hP0] at hV
  have hZlow : K * (1 - ε) ≤ Z := by
    rw [hZK]
    exact mul_le_mul_of_nonneg_left (by linarith) hKpos.le
  have hq : 0 ≤ ε / (1 - ε) := div_nonneg hε_pos.le (by linarith)
  set S1 := ∑' x, ρ x * X x with hS1def
  set S2 := ∑' x, ρ x * X x ^ 2 with hS2def
  have hκ : 0 < 2 * Real.pi / s ^ 2 := by positivity
  constructor
  · have hS1 : |S1| ≤ K * s * ε₂ := by
      rw [abs_mul, abs_of_pos hκ] at hM
      have h2 := mul_le_mul_of_nonneg_left hT1 hKpos.le
      have h3 : 2 * Real.pi / s ^ 2 * |S1| ≤ 2 * Real.pi / s ^ 2 * (K * s * ε₂) := by
        calc 2 * Real.pi / s ^ 2 * |S1| ≤ K * (2 * Real.pi / s * ε₂) := hM.trans h2
          _ = 2 * Real.pi / s ^ 2 * (K * s * ε₂) := by field_simp
      exact le_of_mul_le_mul_left h3 hκ
    calc |S1| ≤ K * s * ε₂ := hS1
      _ ≤ K * s * ε := by gcongr
      _ = ε / (1 - ε) * s * (K * (1 - ε)) := by field_simp [(by linarith : (1 : ℝ) - ε ≠ 0)]
      _ ≤ ε / (1 - ε) * s * Z := by gcongr
  · have e : (2 * Real.pi / s ^ 2) ^ 2 * S2 - 2 * (Real.pi / s ^ 2) * Z =
        4 * Real.pi ^ 2 / s ^ 4 * (S2 - s ^ 2 / (2 * Real.pi) * Z) := by
      field_simp
      ring
    have hκ2 : 0 < 4 * Real.pi ^ 2 / s ^ 4 := by positivity
    have hS2 : |S2 - s ^ 2 / (2 * Real.pi) * Z| ≤ K * s ^ 2 * ε₂ := by
      rw [e, abs_mul, abs_of_pos hκ2] at hV
      have h2 := mul_le_mul_of_nonneg_left hT2 hKpos.le
      have h3 : 4 * Real.pi ^ 2 / s ^ 4 * |S2 - s ^ 2 / (2 * Real.pi) * Z| ≤
          4 * Real.pi ^ 2 / s ^ 4 * (K * s ^ 2 * ε₂) := by
        calc 4 * Real.pi ^ 2 / s ^ 4 * |S2 - s ^ 2 / (2 * Real.pi) * Z| ≤
            K * (4 * Real.pi ^ 2 / s ^ 2 * ε₂) := hV.trans h2
          _ = 4 * Real.pi ^ 2 / s ^ 4 * (K * s ^ 2 * ε₂) := by field_simp
      exact le_of_mul_le_mul_left h3 hκ2
    calc |S2 - s ^ 2 / (2 * Real.pi) * Z| ≤ K * s ^ 2 * ε₂ := hS2
      _ ≤ K * s ^ 2 * ε := by gcongr
      _ = ε / (1 - ε) * s ^ 2 * (K * (1 - ε)) := by
        field_simp [(by linarith : (1 : ℝ) - ε ≠ 0)]
      _ ≤ ε / (1 - ε) * s ^ 2 * Z := by gcongr

/-- **Mean and second-moment bounds for discrete Gaussians above twice the smoothing
parameter.** Let `L` be a discrete full-rank lattice in a finite-dimensional real
inner-product space `E`, with its Borel measurable structure, and put `n = finrank ℝ E`.
Let `0 < ε < 1`, `s > 0`, `s ≥ 2 * smoothingParameter L ε`, `c : E`, and `‖u‖ = 1`.
For a probability mass function `D` on `L` satisfying
`D x = ENNReal.ofReal (gaussianFunction s c x) / gaussianMass s c L`, expectations are
Bochner integrals against `D.toMeasure`. The centered vector and its squared norm are
integrable, and
`|𝔼 ⟪x - c, u⟫| ≤ (ε / (1 - ε)) * s`,
`|𝔼[⟪x - c, u⟫²] - s² / (2 * π)| ≤ (ε / (1 - ε)) * s²`,
`‖𝔼[x - c]‖² ≤ (ε / (1 - ε))² * s² * n`, and
`𝔼 ‖x - c‖² ≤ (1 / (2 * π) + ε / (1 - ε)) * s² * n`.
The explicit positive width is the usual discrete Gaussian convention; integrability is
part of the conclusion, rather than an additional moment hypothesis.

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007. -/
public theorem discreteGaussian_moment_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (ε : ℝ) (hε_pos : 0 < ε) (hε_lt_one : ε < 1)
    (s : ℝ) (hs : 0 < s)
    (hsmoothing : 2 * Cslib.Crypto.SmoothingParameter.smoothingParameter L ε ≤ s)
    (c u : E) (hu : ‖u‖ = 1) (D : PMF L)
    (hD : ∀ x : L, D x =
      ENNReal.ofReal (gaussianFunction s c (x : E)) / gaussianMass s c (L : Set E)) :
    Integrable (fun x : L => (x : E) - c) D.toMeasure ∧
    Integrable (fun x : L => ‖(x : E) - c‖ ^ 2) D.toMeasure ∧
    |∫ x : L, inner ℝ ((x : E) - c) u ∂D.toMeasure| ≤ ε / (1 - ε) * s ∧
    |(∫ x : L, (inner ℝ ((x : E) - c) u) ^ 2 ∂D.toMeasure) -
      s ^ 2 / (2 * Real.pi)| ≤ ε / (1 - ε) * s ^ 2 ∧
    ‖∫ x : L, ((x : E) - c) ∂D.toMeasure‖ ^ 2 ≤
      (ε / (1 - ε)) ^ 2 * s ^ 2 * (Module.finrank ℝ E : ℝ) ∧
    (∫ x : L, ‖(x : E) - c‖ ^ 2 ∂D.toMeasure) ≤
      (1 / (2 * Real.pi) + ε / (1 - ε)) * s ^ 2 * (Module.finrank ℝ E : ℝ) := by
  have hs0 := summable_gaussian L s hs c
  have hs2 := summable_sq_mul_gaussian L s hs c
  set Z := ∑' x : L, gaussianFunction s c (x : E) with hZ
  have hZpos : 0 < Z :=
    hs0.tsum_pos (fun x => (gaussianFunction_pos _ _ _).le) 0 (gaussianFunction_pos _ _ _)
  have hmass : gaussianMass s c (L : Set E) = ENNReal.ofReal Z :=
    (ENNReal.ofReal_tsum_of_nonneg (fun x => (gaussianFunction_pos _ _ _).le) hs0).symm
  have hDx : ∀ x : L, (D x).toReal = gaussianFunction s c (x : E) / Z := fun x => by
    rw [hD x, hmass, ENNReal.toReal_div, ENNReal.toReal_ofReal (gaussianFunction_pos _ _ _).le,
      ENNReal.toReal_ofReal hZpos.le]
  have hle1 : ∀ x : L, ‖(x : E) - c‖ ≤ 1 + ‖(x : E) - c‖ ^ 2 := fun x => by
    nlinarith [sq_nonneg (‖(x : E) - c‖ - 1)]
  have hint : ∀ f : L → ℝ, (∀ x, |f x| ≤ 1 + ‖(x : E) - c‖ ^ 2) → Integrable f D.toMeasure := by
    intro f hf
    refine integrable_pmf D f (((hs0.add hs2).div_const Z).of_nonneg_of_le
      (fun x => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) fun x => ?_)
    rw [hDx, Real.norm_eq_abs, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hZpos.le
    have := mul_le_mul_of_nonneg_left (hf x) (gaussianFunction_pos s c (x : E)).le
    linarith
  have hint1 : Integrable (fun x : L => (x : E) - c) D.toMeasure := by
    refine integrable_pmf D _ (((hs0.add hs2).div_const Z).of_nonneg_of_le
      (fun x => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) fun x => ?_)
    rw [hDx, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hZpos.le
    have := mul_le_mul_of_nonneg_left (hle1 x) (gaussianFunction_pos s c (x : E)).le
    linarith
  have hint2 : Integrable (fun x : L => ‖(x : E) - c‖ ^ 2) D.toMeasure :=
    hint _ fun x => by rw [abs_of_nonneg (sq_nonneg _)]; linarith
  have hintv : ∀ v : E, ‖v‖ = 1 →
      Integrable (fun x : L => inner ℝ ((x : E) - c) v) D.toMeasure ∧
      Integrable (fun x : L => inner ℝ ((x : E) - c) v ^ 2) D.toMeasure := by
    intro v hv
    have hle : ∀ x : L, |inner ℝ ((x : E) - c) v| ≤ ‖(x : E) - c‖ := fun x => by
      simpa [hv] using abs_real_inner_le_norm ((x : E) - c) v
    refine ⟨hint _ fun x => (hle x).trans (hle1 x), hint _ fun x => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have := pow_le_pow_left₀ (abs_nonneg _) (hle x) 2
    rw [sq_abs] at this
    linarith
  have hdir : ∀ v : E, ‖v‖ = 1 →
      |∫ x : L, inner ℝ ((x : E) - c) v ∂D.toMeasure| ≤ ε / (1 - ε) * s ∧
      |(∫ x : L, inner ℝ ((x : E) - c) v ^ 2 ∂D.toMeasure) - s ^ 2 / (2 * Real.pi)| ≤
        ε / (1 - ε) * s ^ 2 := by
    intro v hv
    obtain ⟨h1, h2⟩ := directional_bounds L ε hε_pos hε_lt_one s hs hsmoothing c v hv
    rw [PMF.integral_eq_tsum D _ (hintv v hv).1, PMF.integral_eq_tsum D _ (hintv v hv).2]
    simp only [hDx, smul_eq_mul]
    have e1 : ∑' x : L, gaussianFunction s c (x : E) / Z * inner ℝ ((x : E) - c) v =
        (∑' x : L, gaussianFunction s c (x : E) * inner ℝ ((x : E) - c) v) / Z := by
      rw [← tsum_div_const]
      exact tsum_congr fun x => by ring
    have e2 : ∑' x : L, gaussianFunction s c (x : E) / Z * inner ℝ ((x : E) - c) v ^ 2 =
        (∑' x : L, gaussianFunction s c (x : E) * inner ℝ ((x : E) - c) v ^ 2) / Z := by
      rw [← tsum_div_const]
      exact tsum_congr fun x => by ring
    rw [e1, e2]
    constructor
    · rw [abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
      exact h1
    · rw [show (∑' x : L, gaussianFunction s c (x : E) * inner ℝ ((x : E) - c) v ^ 2) / Z -
          s ^ 2 / (2 * Real.pi) = ((∑' x : L, gaussianFunction s c (x : E) *
            inner ℝ ((x : E) - c) v ^ 2) - s ^ 2 / (2 * Real.pi) * Z) / Z by
          field_simp, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
      exact h2
  set e := stdOrthonormalBasis ℝ E
  have he : ∀ i, ‖e i‖ = 1 := fun i => e.orthonormal.1 i
  refine ⟨hint1, hint2, (hdir u hu).1, (hdir u hu).2, ?_, ?_⟩
  · rw [← e.sum_sq_inner_left]
    have hcomm : ∀ i, inner ℝ (∫ x : L, ((x : E) - c) ∂D.toMeasure) (e i) =
        ∫ x : L, inner ℝ ((x : E) - c) (e i) ∂D.toMeasure := fun i => by
      rw [real_inner_comm, ← integral_inner hint1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
    simp_rw [hcomm]
    calc ∑ i, (∫ x : L, inner ℝ ((x : E) - c) (e i) ∂D.toMeasure) ^ 2 ≤
        ∑ _i : Fin (Module.finrank ℝ E), (ε / (1 - ε) * s) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdir (e i) (he i)).1 2
      _ = (ε / (1 - ε)) ^ 2 * s ^ 2 * (Module.finrank ℝ E : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · have hfun : (fun x : L => ‖(x : E) - c‖ ^ 2) =
        fun x : L => ∑ i, inner ℝ ((x : E) - c) (e i) ^ 2 :=
      funext fun x => (e.sum_sq_inner_left _).symm
    rw [hfun, integral_finsetSum _ fun i _ => (hintv (e i) (he i)).2]
    calc ∑ i, ∫ x : L, inner ℝ ((x : E) - c) (e i) ^ 2 ∂D.toMeasure ≤
        ∑ _i : Fin (Module.finrank ℝ E), (1 / (2 * Real.pi) + ε / (1 - ε)) * s ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := (abs_le.mp (hdir (e i) (he i)).2).2
          have e3 : (1 / (2 * Real.pi) + ε / (1 - ε)) * s ^ 2 =
              s ^ 2 / (2 * Real.pi) + ε / (1 - ε) * s ^ 2 := by ring
          linarith
      _ = (1 / (2 * Real.pi) + ε / (1 - ε)) * s ^ 2 * (Module.finrank ℝ E : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end Cslib.Crypto.DiscreteGaussian
