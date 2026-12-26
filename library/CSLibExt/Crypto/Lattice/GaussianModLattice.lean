/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Lattice.SmoothingParameter
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.MeasureTheory.Measure.WithDensity
import MathlibExt.Analysis.Distribution.GaussianSchwartz
import MathlibExt.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# A Gaussian reduced modulo a lattice is close to uniform

Let `L` be a full-rank lattice in a finite-dimensional real inner-product space `E`, the integer
span of a basis `b` of `E`. This file defines two finite measures on the quotient `E / L`: the
continuous Gaussian of width `s` and center `c` reduced modulo `L` (`gaussianModLattice`), and the
normalized volume of the half-open cell of `b` pushed to `E / L` (`uniformModLattice`). For
`s > 0` both are probability measures, and their total variation distance is at most
`ρ_{1/s}(L^* ∖ {0}) / 2`, where `ρ_{1/s}(L^* ∖ {0})` is the sum of `ρ_{1/s}(w) = exp (-π s² ‖w‖²)`
over the nonzero vectors `w` of the dual lattice `L^*`. So for every `ε > 0` the distance is at
most `ε / 2` once `s` is at least the smoothing parameter `η_ε(L)`
(`gaussianModLattice_closeToUniform`).

## Implementation notes

The proof follows Micciancio and Regev's proof of their Lemma 4.1. Poisson summation over `ℤ^ι`
(`SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace`) is carried to `L` along the coordinate map
`t ↦ ∑ i, t i • b i`, which sends volume to `vol(F)⁻¹ • volume`, where `F` is the cell of `b`.
With the Fourier transform of the Gaussian (`fourier_gaussian_innerProductSpace`), the periodized
Gaussian `x ↦ ∑_{y ∈ L} ρ_{s,c}(x + y)` is `(sⁿ / vol F) ∑_{w ∈ L^*} ρ_{1/s}(w) e(⟪w, x - c⟫)`,
where `ρ_{s,c}(x) = exp (-π ‖x - c‖² / s²)`, `n` is the dimension and `e(t) = exp (2π i t)`. So
at every point it differs from `sⁿ / vol F` by at most `sⁿ / vol F` times `ρ_{1/s}(L^* ∖ {0})`.
Writing `μ` and `ν` for the Gaussian and the uniform measure on `E / L`, unfolding both over `F`
gives `|μ B - ν B| ≤ ρ_{1/s}(L^* ∖ {0}) ν B` for every measurable `B ⊆ E / L`, and comparing `B`
with its complement gives the factor `1 / 2`. Since `smoothingParameter` is an infimum, the
second claim also shows that for `ε > 0` some width `t > 0` has `ρ_{1/t}(L^* ∖ {0}) ≤ ε`, and
that then every width `s > 0` with `η_ε(L) ≤ s` does too: the mass decreases as the width grows,
and its finite partial sums are continuous in the width.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures* (Lemma 4.1)][micciancio2007gaussian]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*
  (Claim 3.8)][regev2009lattices]
-/

@[expose] public section

namespace Cslib.Crypto.GaussianModLattice

set_option autoImplicit false

open MeasureTheory Module
open Cslib.Crypto.DiscreteGaussian Cslib.Crypto.SmoothingParameter
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal InnerProductSpace FourierTransform

/-- Let `L` be an integer submodule of a finite-dimensional real inner-product space `E`,
let `s` be real and let `c ∈ E`. Let `μ` be volume on `E` with density `gaussianFunction s c`.
The measure on `E / L` is the pushforward of `μ(E)⁻¹ μ` by the quotient map. -/
noncomputable def gaussianModLattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) (s : ℝ) (c : E) : FiniteMeasure (E ⧸ L.toAddSubgroup) := by
  let μ : Measure E := volume.withDensity fun x => ENNReal.ofReal (gaussianFunction s c x)
  exact ⟨((μ Set.univ)⁻¹ • μ).map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup),
    by infer_instance⟩

/-- Let `L` be an integer submodule of a finite-dimensional real inner-product space `E`.
For a real basis of `E`, let `F` be the set of points whose coordinates in that basis lie in
`[0,1)`. Restrict volume to `F`, divide by the volume of `F`, and push the resulting measure
forward by the quotient map `E → E / L`. -/
noncomputable def uniformModLattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    FiniteMeasure (E ⧸ L.toAddSubgroup) := by
  let μ : Measure E := volume.restrict (ZSpan.fundamentalDomain b)
  exact ⟨((μ Set.univ)⁻¹ • μ).map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup),
    by infer_instance⟩

/-! ### Coordinates of the basis and change of variables -/

/-- The continuous linear equivalence `EuclideanSpace ℝ ι ≃L[ℝ] E` sending the standard basis
to `b`. -/
private noncomputable def coordEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) : EuclideanSpace ℝ ι ≃L[ℝ] E :=
  (EuclideanSpace.equiv ι ℝ).trans b.equivFunL.symm

private lemma coordEquiv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (v : EuclideanSpace ℝ ι) :
    coordEquiv b v = ∑ i, v i • b i := by
  change b.equivFun.symm (WithLp.ofLp v) = _
  rw [Basis.equivFun_symm_apply]

private lemma coordEquiv_symm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (u : E) (i : ι) :
    (coordEquiv b).symm u i = b.repr u i := by
  simp [coordEquiv]

private lemma pi_basisFun_map_equivFun_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Finite ι] (b : Basis ι ℝ E) : (Pi.basisFun ℝ ι).map b.equivFun.symm = b := by
  classical
  cases nonempty_fintype ι
  refine Basis.eq_of_apply_eq fun i => ?_
  simp [Basis.equivFun_symm_apply, Pi.single_apply]

private lemma volume_fundamentalDomain_ne_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Finite ι] (b : Basis ι ℝ E) :
    volume (ZSpan.fundamentalDomain b) ≠ ⊤ :=
  (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne

private lemma addHaar_eq_inv_smul_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    b.addHaar = (volume (ZSpan.fundamentalDomain b))⁻¹ • (volume : Measure E) := by
  have hP : volume (ZSpan.fundamentalDomain b) = volume (parallelepiped ℝ b) :=
    measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b volume)
  have h := Measure.addHaarMeasure_unique (volume : Measure E) b.parallelepiped
  rw [← Basis.addHaar_def, Basis.coe_parallelepiped] at h
  have h0 : volume (ZSpan.fundamentalDomain b) ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero b
  have ht := volume_fundamentalDomain_ne_top b
  rw [hP] at h0 ht ⊢
  calc b.addHaar = (volume (parallelepiped ℝ b))⁻¹ • (volume (parallelepiped ℝ b) • b.addHaar) := by
        rw [smul_smul, ENNReal.inv_mul_cancel h0 ht, one_smul]
    _ = _ := by rw [← h]

private lemma map_coordEquiv_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    Measure.map (coordEquiv b) volume =
      (volume (ZSpan.fundamentalDomain b))⁻¹ • (volume : Measure E) := by
  have h1 : (coordEquiv b : EuclideanSpace ℝ ι → E) = b.equivFunL.symm ∘ WithLp.ofLp := rfl
  rw [h1, ← Measure.map_map b.equivFunL.symm.continuous.measurable
    (PiLp.continuous_ofLp 2 _).measurable, (PiLp.volume_preserving_ofLp ι).map_eq]
  have h2 : (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar := by
    rw [Basis.addHaar_def, Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]
  rw [h2, Basis.map_addHaar]
  have h3 : (Pi.basisFun ℝ ι).map (b.equivFunL.symm : (ι → ℝ) ≃L[ℝ] E).toLinearEquiv = b :=
    pi_basisFun_map_equivFun_symm b
  rw [h3, addHaar_eq_inv_smul_volume]

/-- Change of variables along `coordEquiv b`. -/
private lemma integral_comp_coordEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (φ : E → ℂ) :
    ∫ v, φ (coordEquiv b v) =
      ((volume (ZSpan.fundamentalDomain b)).toReal)⁻¹ • ∫ u, φ u := by
  have h := integral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (coordEquiv b).toHomeomorph.toMeasurableEquiv φ
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at h
  rw [← h, map_coordEquiv_volume, integral_smul_measure, ENNReal.toReal_inv]

/-! ### Dual vectors -/

/-- The dual vector of `m : ι → ℤ` for the basis `b`: the vector `w` with
`⟪w, u⟫ = ∑ i, m i * b.repr u i` for all `u`. -/
private noncomputable def dualVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (m : ι → ℤ) : E :=
  ContinuousLinearMap.adjoint ((coordEquiv b).symm : E →L[ℝ] EuclideanSpace ℝ ι)
    (WithLp.toLp 2 fun i => (m i : ℝ))

private lemma inner_dualVec_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (m : ι → ℤ) (u : E) :
    ⟪dualVec b m, u⟫_ℝ =
      ⟪(WithLp.toLp 2 fun i => (m i : ℝ) : EuclideanSpace ℝ ι), (coordEquiv b).symm u⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

private lemma inner_dualVec_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (m : ι → ℤ) (u : E) :
    ⟪u, dualVec b m⟫_ℝ =
      ⟪(coordEquiv b).symm u, (WithLp.toLp 2 fun i => (m i : ℝ) : EuclideanSpace ℝ ι)⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

private lemma inner_dualVec_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (m : ι → ℤ) (u : E) :
    ⟪dualVec b m, u⟫_ℝ = ∑ i, (m i : ℝ) * b.repr u i := by
  rw [inner_dualVec_left, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_eq_re_inner, RCLike.inner_apply]
  simp [coordEquiv_symm_apply, mul_comm]

private lemma inner_dualVec_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (m : ι → ℤ) (j : ι) :
    ⟪dualVec b m, b j⟫_ℝ = m j := by
  classical
  rw [inner_dualVec_eq_sum]
  simp [Basis.repr_self, Finsupp.single_apply]

private lemma dualVec_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    Function.Injective (dualVec b) := by
  intro m m' h
  funext j
  have h1 := inner_dualVec_basis b m j
  rw [h, inner_dualVec_basis] at h1
  exact_mod_cast h1.symm

private lemma dualVec_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    dualVec b 0 = 0 := by
  simp only [dualVec, Pi.zero_apply, Int.cast_zero]
  rw [show (WithLp.toLp 2 fun _ : ι => (0 : ℝ)) = 0 from rfl, map_zero]

private lemma dualVec_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (m : ι → ℤ) :
    dualVec b m = 0 ↔ m = 0 := by
  rw [← dualVec_zero b]
  exact (dualVec_injective b).eq_iff

private lemma dualVec_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (hb : L = Submodule.span ℤ (Set.range b)) (m : ι → ℤ) :
    dualVec b m ∈ dualLattice L := by
  subst hb
  rw [dualLattice, LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  rw [Basis.mem_span_iff_repr_mem] at hy
  choose k hk using hy
  rw [innerₗ_apply_apply, inner_dualVec_eq_sum, Submodule.mem_one]
  exact ⟨∑ i, m i * k i, by simp [← hk]⟩

private lemma exists_dualVec_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (hb : L = Submodule.span ℤ (Set.range b)) {w : E} (hw : w ∈ dualLattice L) :
    ∃ m, dualVec b m = w := by
  rw [dualLattice, LinearMap.BilinForm.mem_dualSubmodule] at hw
  have h : ∀ i, ∃ k : ℤ, (k : ℝ) = ⟪w, b i⟫_ℝ := fun i => by
    obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hw (b i) (hb ▸ Submodule.subset_span ⟨i, rfl⟩))
    exact ⟨k, by simpa using hk⟩
  choose m hm using h
  refine ⟨m, ext_inner_right ℝ fun u => ?_⟩
  rw [inner_dualVec_eq_sum]
  conv_rhs => rw [← b.sum_repr u]
  rw [inner_sum]
  simp [inner_smul_right, hm, mul_comm]

/-- The Gaussian mass of the nonzero dual vectors, as a sum over integer coordinates. -/
private lemma gaussianMass_dual_eq_tsum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) {ι : Type*}
    [Fintype ι] (b : Basis ι ℝ E) (hb : L = Submodule.span ℤ (Set.range b)) (t : ℝ) :
    gaussianMass (E := E) t 0 (↑(dualLattice L) \ {0}) =
      ∑' m : ι → ℤ, if m = 0 then 0 else ENNReal.ofReal (gaussianFunction t 0 (dualVec b m)) := by
  classical
  rw [gaussianMass, tsum_subtype (↑(dualLattice L) \ {0} : Set E)
    (fun x => ENNReal.ofReal (gaussianFunction t 0 x)), ← (dualVec_injective b).tsum_eq]
  · refine tsum_congr fun m => ?_
    by_cases hm : m = 0
    · subst hm
      rw [ite_eq_left rfl, dualVec_zero]
      exact Set.indicator_of_notMem
        (fun h : (0 : E) ∈ (↑(dualLattice L) \ {0} : Set E) => h.2 rfl) _
    · rw [ite_eq_right hm, Set.indicator_of_mem]
      exact ⟨dualVec_mem L b hb m, fun h => hm ((dualVec_eq_zero_iff b m).mp h)⟩
  · intro x hx
    have hx' : x ∈ (↑(dualLattice L) \ {0} : Set E) := by
      by_contra h
      exact hx (Set.indicator_of_notMem h _)
    exact exists_dualVec_eq L b hb hx'.1

/-! ### Poisson summation for the Gaussian over the lattice -/

/-- The total mass `(π / (π / s²)) ^ (n / 2)` of the Gaussian of width `s > 0` in dimension `n`
is `sⁿ`. -/
private lemma pi_div_pi_div_sq_rpow (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (Real.pi / (Real.pi / s ^ 2)) ^ ((n : ℝ) / 2) = s ^ n := by
  rw [div_div_cancel₀ Real.pi_ne_zero, Real.rpow_div_two_eq_sqrt _ (by positivity),
    Real.sqrt_sq hs.le, Real.rpow_natCast]

private lemma gaussianFunction_one_div (E : Type*) [NormedAddCommGroup E] (t : ℝ) (w : E) :
    gaussianFunction (1 / t) 0 w = Real.exp (-Real.pi * ‖w‖ ^ 2 * t ^ 2) := by
  simp only [gaussianFunction, sub_zero, one_div, inv_pow, div_inv_eq_mul]

/-- The Fourier transform of the centred Gaussian of width `s > 0`. -/
private lemma fourier_gaussianFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) (w : E) :
    𝓕 (fun u : E => ((gaussianFunction s 0 u : ℝ) : ℂ)) w =
      ((s ^ finrank ℝ E * gaussianFunction (1 / s) 0 w : ℝ) : ℂ) := by
  have hb : 0 < (((Real.pi / s ^ 2 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have h1 : (fun u : E => ((gaussianFunction s 0 u : ℝ) : ℂ)) =
      fun v => Complex.exp (-(((Real.pi / s ^ 2 : ℝ)) : ℂ) * (‖v‖ : ℂ) ^ 2) := by
    funext u
    rw [gaussianFunction, sub_zero, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [h1, fourier_gaussian_innerProductSpace hb, Complex.ofReal_mul,
    ← pi_div_pi_div_sq_rpow (finrank ℝ E) hs, Complex.ofReal_cpow (by positivity),
    gaussianFunction_one_div, Complex.ofReal_exp]
  congr 1
  · push_cast
    ring_nf
  · congr 1
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp

/-- The Fourier transform of the Gaussian composed with `coordEquiv b`, at an integer point, is
a multiple of the Gaussian of width `1 / s` at the corresponding dual vector. -/
private lemma fourier_gaussian_comp_coordEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) {s : ℝ} (hs : 0 < s) (m : ι → ℤ) :
    𝓕 (fun v : EuclideanSpace ℝ ι => ((gaussianFunction s 0 (coordEquiv b v) : ℝ) : ℂ))
        (WithLp.toLp 2 fun i => (m i : ℝ)) =
      (((volume (ZSpan.fundamentalDomain b)).toReal⁻¹ * s ^ finrank ℝ E *
        gaussianFunction (1 / s) 0 (dualVec b m) : ℝ) : ℂ) := by
  set ξ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (m i : ℝ)
  let φ : E → ℂ := fun u =>
    Real.fourierChar (-⟪(coordEquiv b).symm u, ξ⟫_ℝ) • ((gaussianFunction s 0 u : ℝ) : ℂ)
  rw [Real.fourier_eq]
  have h1 : ∀ v : EuclideanSpace ℝ ι, Real.fourierChar (-⟪v, ξ⟫_ℝ) •
      ((gaussianFunction s 0 (coordEquiv b v) : ℝ) : ℂ) = φ (coordEquiv b v) := by
    intro v
    simp only [φ, ContinuousLinearEquiv.symm_apply_apply]
  simp_rw [h1]
  rw [integral_comp_coordEquiv]
  have h2 : ∫ u, φ u = 𝓕 (fun u : E => ((gaussianFunction s 0 u : ℝ) : ℂ)) (dualVec b m) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [φ, inner_dualVec_right]
    rfl
  rw [h2, fourier_gaussianFunction hs, Complex.real_smul]
  push_cast
  ring

/-- Poisson summation for the Gaussian over the integer coordinates of the basis `b`. -/
private lemma tsum_gaussian_eq_tsum_dual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) {s : ℝ} (hs : 0 < s) (x : E) :
    ∑' n : ι → ℤ, ((gaussianFunction s 0
        (x + coordEquiv b (WithLp.toLp 2 fun i => (n i : ℝ))) : ℝ) : ℂ) =
      ∑' m : ι → ℤ, (((volume (ZSpan.fundamentalDomain b)).toReal⁻¹ * s ^ finrank ℝ E *
        gaussianFunction (1 / s) 0 (dualVec b m) : ℝ) : ℂ) *
          (Real.fourierChar ⟪dualVec b m, x⟫_ℝ : ℂ) := by
  obtain ⟨g₀, hg₀⟩ :=
    MathlibExt.Analysis.Distribution.GaussianSchwartzWanted.gaussian_mem_schwartz (E := E)
  have ha : Real.sqrt Real.pi / s ≠ 0 := by positivity
  let σ : E ≃L[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℝ E (Real.sqrt Real.pi / s) ha).toContinuousLinearEquiv
  let G : SchwartzMap (EuclideanSpace ℝ ι) ℂ := SchwartzMap.postcompCLM Complex.ofRealCLM
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ ((coordEquiv b).trans σ) g₀)
  have hG : ∀ v, G v = ((gaussianFunction s 0 (coordEquiv b v) : ℝ) : ℂ) := by
    intro v
    simp only [G, SchwartzMap.postcompCLM_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      Complex.ofRealCLM_apply, hg₀, gaussianFunction, sub_zero]
    congr 2
    change -‖(Real.sqrt Real.pi / s) • coordEquiv b v‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  have key := SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace G ((coordEquiv b).symm x)
  have hL : ∀ n : ι → ℤ, G ((coordEquiv b).symm x + WithLp.toLp 2 fun i => (n i : ℝ)) =
      ((gaussianFunction s 0
        (x + coordEquiv b (WithLp.toLp 2 fun i => (n i : ℝ))) : ℝ) : ℂ) := by
    intro n
    rw [hG, map_add, ContinuousLinearEquiv.apply_symm_apply]
  have hR : ∀ m : ι → ℤ, 𝓕 G (WithLp.toLp 2 fun i => (m i : ℝ)) =
      (((volume (ZSpan.fundamentalDomain b)).toReal⁻¹ * s ^ finrank ℝ E *
        gaussianFunction (1 / s) 0 (dualVec b m) : ℝ) : ℂ) := by
    intro m
    rw [SchwartzMap.fourier_coe, show (⇑G) = fun v : EuclideanSpace ℝ ι =>
      ((gaussianFunction s 0 (coordEquiv b v) : ℝ) : ℂ) from funext hG]
    exact fourier_gaussian_comp_coordEquiv b hs m
  have hχ : ∀ m : ι → ℤ,
      ⟪(WithLp.toLp 2 fun i => (m i : ℝ) : EuclideanSpace ℝ ι), (coordEquiv b).symm x⟫_ℝ =
        ⟪dualVec b m, x⟫_ℝ := fun m => (inner_dualVec_left b m x).symm
  simp only [hL, hR, hχ] at key
  exact key

/-! ### The periodized Gaussian is close to its mean -/

/-- Integer coordinates of the lattice spanned by `b`. -/
private noncomputable def latticeEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    (ι → ℤ) ≃ Submodule.span ℤ (Set.range b) :=
  (b.restrictScalars ℤ).equivFun.symm.toEquiv

private lemma coe_latticeEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (n : ι → ℤ) :
    (latticeEquiv b n : E) = coordEquiv b (WithLp.toLp 2 fun i => (n i : ℝ)) := by
  rw [coordEquiv_apply, latticeEquiv, LinearEquiv.coe_toEquiv, Basis.equivFun_symm_apply,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul, Basis.restrictScalars_apply, Int.cast_smul_eq_zsmul]

private lemma gaussianFunction_add_eq {E : Type*} [NormedAddCommGroup E] (s : ℝ) (c x y : E) :
    gaussianFunction s c (x + y) = gaussianFunction s 0 (x - c + y) := by
  simp only [gaussianFunction, sub_zero, sub_add_eq_add_sub]

private lemma gaussianFunction_pos {E : Type*} [NormedAddCommGroup E] (s : ℝ) (c x : E) :
    0 < gaussianFunction s c x :=
  Real.exp_pos _

/-- Gaussian weights over the translates of a full-rank lattice are summable. -/
private lemma summable_gaussianFunction_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {s : ℝ} (hs : 0 < s) (c x : E) :
    Summable fun y : L => gaussianFunction s c (x + y) := by
  have h := (discreteGaussian_exists L s hs (c - x)).2.1
  have h' : (∑' y : L, ENNReal.ofReal (gaussianFunction s (c - x) y)) ≠ ⊤ := h
  refine (ENNReal.summable_toReal h').congr fun y => ?_
  have hy : (y : E) - (c - x) = x + y - c := by abel
  rw [ENNReal.toReal_ofReal (gaussianFunction_pos _ _ _).le, gaussianFunction, gaussianFunction,
    hy]

/-- The mean `sⁿ / vol(F)` of the periodized Gaussian. -/
private noncomputable def meanDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} (b : Basis ι ℝ E) (s : ℝ) : ℝ :=
  (volume (ZSpan.fundamentalDomain b)).toReal⁻¹ * s ^ finrank ℝ E

private lemma meanDensity_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Finite ι]
    (b : Basis ι ℝ E) {s : ℝ} (hs : 0 < s) : 0 < meanDensity b s := by
  have h0 : 0 < (volume (ZSpan.fundamentalDomain b)).toReal :=
    ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b)
      (volume_fundamentalDomain_ne_top b)
  exact mul_pos (inv_pos.mpr h0) (pow_pos hs _)

/-- Poisson summation for the periodized Gaussian with center `c`, summed over the lattice. -/
private lemma tsum_lattice_eq_tsum_dual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) {s : ℝ} (hs : 0 < s) (c x : E) :
    ((∑' y : Submodule.span ℤ (Set.range b), gaussianFunction s c (x + y) : ℝ) : ℂ) =
      ∑' m : ι → ℤ, ((meanDensity b s * gaussianFunction (1 / s) 0 (dualVec b m) : ℝ) : ℂ) *
        (Real.fourierChar ⟪dualVec b m, x - c⟫_ℝ : ℂ) := by
  rw [Complex.ofReal_tsum, ← (latticeEquiv b).tsum_eq]
  simp_rw [coe_latticeEquiv, gaussianFunction_add_eq s c x]
  rw [tsum_gaussian_eq_tsum_dual b hs (x - c)]
  rfl

/-- The Gaussian weights of the dual vectors are summable: otherwise the dual side of the
Poisson summation formula would vanish at the center. -/
private lemma summable_gaussianFunction_dualVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) {s : ℝ} (hs : 0 < s) :
    Summable fun m : ι → ℤ => gaussianFunction (1 / s) 0 (dualVec b m) := by
  by_contra hns
  have h := tsum_lattice_eq_tsum_dual b hs 0 0
  have hns' : ¬Summable fun m : ι → ℤ =>
      ((meanDensity b s * gaussianFunction (1 / s) 0 (dualVec b m) : ℝ) : ℂ) *
        (Real.fourierChar ⟪dualVec b m, (0 : E) - 0⟫_ℝ : ℂ) := by
    simp only [sub_zero, inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
    rw [Complex.summable_ofReal, summable_mul_left_iff (meanDensity_pos b hs).ne']
    exact hns
  rw [tsum_eq_zero_of_not_summable hns', Complex.ofReal_eq_zero] at h
  have hpos : 0 < ∑' y : Submodule.span ℤ (Set.range b), gaussianFunction s 0 (0 + y) :=
    (summable_gaussianFunction_add _ hs 0 0).tsum_pos
      (fun _ => (gaussianFunction_pos _ _ _).le) 0 (gaussianFunction_pos _ _ _)
  exact hpos.ne' h

/-- The Gaussian weight of the nonzero dual vectors, as a real number. -/
private noncomputable def dualDefect {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ E) (s : ℝ) : ℝ :=
  ∑' m : ι → ℤ, if m = 0 then 0 else gaussianFunction (1 / s) 0 (dualVec b m)

private lemma dualDefect_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (s : ℝ) :
    0 ≤ dualDefect b s :=
  tsum_nonneg fun m => by
    split_ifs
    · exact le_rfl
    · exact (gaussianFunction_pos _ _ _).le

private lemma summable_dualDefect_terms {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) {s : ℝ} (hs : 0 < s) :
    Summable fun m : ι → ℤ => if m = 0 then 0 else gaussianFunction (1 / s) 0 (dualVec b m) :=
  (summable_gaussianFunction_dualVec b hs).of_nonneg_of_le
    (fun m => by
      split_ifs
      · exact le_rfl
      · exact (gaussianFunction_pos _ _ _).le)
    (fun m => by
      split_ifs
      · exact (gaussianFunction_pos _ _ _).le
      · exact le_rfl)

/-- The Gaussian mass of the nonzero dual vectors is the real number `dualDefect b s`. -/
private lemma gaussianMass_dual_eq_ofReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (hb : L = Submodule.span ℤ (Set.range b)) {s : ℝ} (hs : 0 < s) :
    gaussianMass (E := E) (1 / s) 0 (↑(dualLattice L) \ {0}) =
      ENNReal.ofReal (dualDefect b s) := by
  rw [gaussianMass_dual_eq_tsum L b hb, dualDefect,
    ENNReal.ofReal_tsum_of_nonneg _ (summable_dualDefect_terms b hs)]
  · refine tsum_congr fun m => ?_
    split_ifs <;> simp
  · intro m
    split_ifs
    · exact le_rfl
    · exact (gaussianFunction_pos _ _ _).le

/-- The periodized Gaussian differs from its mean by at most the mean times the Gaussian
weight of the nonzero dual vectors. -/
private lemma abs_tsum_sub_meanDensity_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) {s : ℝ} (hs : 0 < s) (c x : E) :
    |(∑' y : Submodule.span ℤ (Set.range b), gaussianFunction s c (x + y)) - meanDensity b s| ≤
      meanDensity b s * dualDefect b s := by
  classical
  set K := meanDensity b s
  let a : (ι → ℤ) → ℂ := fun m =>
    ((K * gaussianFunction (1 / s) 0 (dualVec b m) : ℝ) : ℂ) *
      (Real.fourierChar ⟪dualVec b m, x - c⟫_ℝ : ℂ)
  have hnorm : ∀ m, ‖a m‖ = K * gaussianFunction (1 / s) 0 (dualVec b m) := by
    intro m
    rw [norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg (mul_pos (meanDensity_pos b hs) (gaussianFunction_pos _ _ _)).le]
  have hsum : Summable a := by
    refine Summable.of_norm ?_
    simp_rw [hnorm]
    exact (summable_gaussianFunction_dualVec b hs).mul_left K
  have ha0 : a 0 = K := by
    simp only [a, dualVec_zero, inner_zero_left, AddChar.map_zero_eq_one, Circle.coe_one,
      mul_one, gaussianFunction, sub_zero, norm_zero]
    norm_num
  have h := tsum_lattice_eq_tsum_dual b hs c x
  rw [hsum.tsum_eq_add_tsum_ite 0, ha0] at h
  have h2 : (((∑' y : Submodule.span ℤ (Set.range b), gaussianFunction s c (x + y)) - K : ℝ) :
      ℂ) = ∑' m, if m = 0 then 0 else a m := by
    rw [Complex.ofReal_sub, h]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h2]
  refine tsum_of_norm_bounded ((summable_dualDefect_terms b hs).hasSum.mul_left K) fun m => ?_
  split_ifs
  · simp
  · exact (hnorm m).le

/-! ### The two laws on the quotient -/

/-- The total Gaussian mass `∫ ρ_{s,c} = sⁿ`. -/
private lemma lintegral_gaussianFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) (c : E) :
    ∫⁻ x, ENNReal.ofReal (gaussianFunction s c x) = ENNReal.ofReal (s ^ finrank ℝ E) := by
  have ha : 0 < Real.pi / s ^ 2 := by positivity
  have hi : Integrable (fun x : E => Real.exp (-(Real.pi / s ^ 2) * ‖x‖ ^ 2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := E) (b := Complex.ofReal (Real.pi / s ^ 2)) (by rw [Complex.ofReal_re]; exact ha)
      0 0).norm
    simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re] using h
  have hf : (fun x => gaussianFunction s c x) =
      fun x => Real.exp (-(Real.pi / s ^ 2) * ‖x - c‖ ^ 2) := by
    funext x
    simp only [gaussianFunction]
    ring_nf
  have hi' : Integrable (fun x => gaussianFunction s c x) := by
    rw [hf]
    exact hi.comp_sub_right c
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (Filter.Eventually.of_forall fun x => (gaussianFunction_pos s c x).le), hf,
    integral_sub_right_eq_self (fun x => Real.exp (-(Real.pi / s ^ 2) * ‖x‖ ^ 2)) c,
    GaussianFourier.integral_rexp_neg_mul_sq_norm ha, pi_div_pi_div_sq_rpow _ hs]

/-- Unfolding an integral over a lattice-invariant set onto the fundamental domain. -/
private lemma setLIntegral_preimage_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Finite ι] (b : Basis ι ℝ E) (f : E → ℝ≥0∞) (hf : Measurable f)
    (B : Set (E ⧸ (Submodule.span ℤ (Set.range b)).toAddSubgroup)) (hB : MeasurableSet B) :
    ∫⁻ x in QuotientAddGroup.mk ⁻¹' B, f x =
      ∫⁻ x in QuotientAddGroup.mk ⁻¹' B ∩ ZSpan.fundamentalDomain b,
        ∑' y : Submodule.span ℤ (Set.range b), f (x + y) := by
  set S : Set E := QuotientAddGroup.mk ⁻¹' B
  have hS : MeasurableSet S := QuotientAddGroup.measurable_coe hB
  have hinv : ∀ (y : Submodule.span ℤ (Set.range b)) (x : E), (y : E) + x ∈ S ↔ x ∈ S := by
    intro y x
    simp only [S, Set.mem_preimage, QuotientAddGroup.mk_add,
      (QuotientAddGroup.eq_zero_iff (N := (Submodule.span ℤ (Set.range b)).toAddSubgroup)
        (y : E)).mpr y.2, zero_add]
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)) E volume :=
    inferInstanceAs
      (VAddInvariantMeasure (Submodule.span ℤ (Set.range b)).toAddSubgroup E volume)
  have hF := ZSpan.isAddFundamentalDomain b (volume : Measure E)
  rw [← lintegral_indicator hS, hF.lintegral_eq_tsum'']
  have h1 : ∀ y : Submodule.span ℤ (Set.range b),
      (∫⁻ x in ZSpan.fundamentalDomain b, S.indicator f (y +ᵥ x)) =
        ∫⁻ x in ZSpan.fundamentalDomain b, S.indicator (fun x => f (x + y)) x := by
    intro y
    refine lintegral_congr fun x => ?_
    rw [Submodule.vadd_def, vadd_eq_add]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem ((hinv y x).mpr hx), Set.indicator_of_mem hx, add_comm]
    · rw [Set.indicator_of_notMem (fun h => hx ((hinv y x).mp h)), Set.indicator_of_notMem hx]
  simp_rw [h1]
  rw [← lintegral_tsum fun y : Submodule.span ℤ (Set.range b) =>
    (Measurable.indicator (f := fun x => f (x + (y : E)))
    (hf.comp (measurable_add_const _)) hS).aemeasurable]
  have h2 : ∀ x, ∑' y : Submodule.span ℤ (Set.range b), S.indicator (fun x => f (x + y)) x =
      S.indicator (fun x => ∑' y : Submodule.span ℤ (Set.range b), f (x + y)) x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, tsum_zero]
  simp_rw [h2]
  rw [lintegral_indicator hS, Measure.restrict_restrict hS]

private lemma gaussianModLattice_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Finite ι] (b : Basis ι ℝ E) [DiscreteTopology (Submodule.span ℤ (Set.range b))]
    [IsZLattice ℝ (Submodule.span ℤ (Set.range b))] {s : ℝ} (hs : 0 < s) (c : E)
    (B : Set (E ⧸ (Submodule.span ℤ (Set.range b)).toAddSubgroup)) (hB : MeasurableSet B) :
    (gaussianModLattice (Submodule.span ℤ (Set.range b)) s c).toMeasure B =
      (ENNReal.ofReal (s ^ finrank ℝ E))⁻¹ *
        ∫⁻ x in QuotientAddGroup.mk ⁻¹' B ∩ ZSpan.fundamentalDomain b, ENNReal.ofReal
          (∑' y : Submodule.span ℤ (Set.range b), gaussianFunction s c (x + y)) := by
  have hmk := QuotientAddGroup.measurable_coe
    (S := (Submodule.span ℤ (Set.range b)).toAddSubgroup) (G := E)
  have hm : Measurable fun x : E => ENNReal.ofReal (gaussianFunction s c x) := by
    unfold gaussianFunction
    fun_prop
  change (Measure.map _ (_ • _)) B = _
  rw [Measure.map_apply hmk hB, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_gaussianFunction hs c,
    withDensity_apply _ (hmk hB), setLIntegral_preimage_eq b _ hm B hB]
  congr 1
  refine lintegral_congr fun x => ?_
  exact (ENNReal.ofReal_tsum_of_nonneg (fun y => (gaussianFunction_pos _ _ _).le)
    (summable_gaussianFunction_add _ hs c x)).symm

private lemma gaussianModLattice_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) {s : ℝ} (hs : 0 < s) (c : E) :
    (gaussianModLattice L s c).toMeasure Set.univ = 1 := by
  have hmk := QuotientAddGroup.measurable_coe (S := L.toAddSubgroup) (G := E)
  change (Measure.map _ (_ • _)) Set.univ = _
  rw [Measure.map_apply hmk MeasurableSet.univ, Set.preimage_univ, smul_apply,
    smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_gaussianFunction hs c]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hs _)).ne' ENNReal.ofReal_ne_top

private lemma uniformModLattice_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (B : Set (E ⧸ L.toAddSubgroup)) (hB : MeasurableSet B) :
    (uniformModLattice L b).toMeasure B =
      (volume (ZSpan.fundamentalDomain b))⁻¹ *
        volume (QuotientAddGroup.mk ⁻¹' B ∩ ZSpan.fundamentalDomain b) := by
  have hmk := QuotientAddGroup.measurable_coe (S := L.toAddSubgroup) (G := E)
  change (Measure.map _ (_ • _)) B = _
  rw [Measure.map_apply hmk hB, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.restrict_apply (hmk hB)]

private lemma uniformModLattice_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    (uniformModLattice L b).toMeasure Set.univ = 1 := by
  rw [uniformModLattice_apply L b _ MeasurableSet.univ, Set.preimage_univ, Set.univ_inter]
  exact ENNReal.inv_mul_cancel (ZSpan.measure_fundamentalDomain_ne_zero b)
    (volume_fundamentalDomain_ne_top b)

/-- To bound the total variation distance of two probability measures by `δ / 2`, it suffices
that `|μ B - ν B| ≤ δ ν B` for every measurable `B`. -/
private lemma totalVariationDist_le_of_abs_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ Set.univ = 1)
    (hν : ν Set.univ = 1) {δ : ℝ}
    (h : ∀ B, MeasurableSet B → |(μ B).toReal - (ν B).toReal| ≤ δ * (ν B).toReal) :
    totalVariationDist μ ν ≤ δ / 2 := by
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  have : IsProbabilityMeasure ν := ⟨hν⟩
  refine ciSup_le fun B => ?_
  obtain ⟨B, hB⟩ := B
  have h1 := h B hB
  have h2 := h Bᶜ hB.compl
  rw [prob_compl_eq_one_sub hB, prob_compl_eq_one_sub hB,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at h2
  have h3 : |(μ B).toReal - (ν B).toReal| ≤ δ * (1 - (ν B).toReal) := by
    rw [abs_sub_comm]
    convert h2 using 2
    ring
  change |(μ B).toReal - (ν B).toReal| ≤ δ / 2
  linarith

/-- Setwise comparison of the Gaussian modulo the lattice with the uniform law. -/
private lemma abs_gaussian_sub_uniform_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) [DiscreteTopology (Submodule.span ℤ (Set.range b))]
    [IsZLattice ℝ (Submodule.span ℤ (Set.range b))] {s : ℝ} (hs : 0 < s) (c : E)
    (B : Set (E ⧸ (Submodule.span ℤ (Set.range b)).toAddSubgroup)) (hB : MeasurableSet B) :
    |((gaussianModLattice (Submodule.span ℤ (Set.range b)) s c).toMeasure B).toReal -
        ((uniformModLattice (Submodule.span ℤ (Set.range b)) b).toMeasure B).toReal| ≤
      dualDefect b s *
        ((uniformModLattice (Submodule.span ℤ (Set.range b)) b).toMeasure B).toReal := by
  set F := ZSpan.fundamentalDomain b
  set S : Set E := QuotientAddGroup.mk ⁻¹' B ∩ F
  set K := meanDensity b s
  set δ := dualDefect b s
  set C := s ^ finrank ℝ E
  set V := (volume F).toReal
  have hC : 0 < C := pow_pos hs _
  have hK : K = V⁻¹ * C := rfl
  have hδ : 0 ≤ δ := dualDefect_nonneg b s
  have hSF : volume S ≤ volume F := measure_mono Set.inter_subset_right
  have hSt : volume S ≠ ⊤ := ne_top_of_le_ne_top (volume_fundamentalDomain_ne_top b) hSF
  set I := ∫⁻ x in S, ENNReal.ofReal
    (∑' y : Submodule.span ℤ (Set.range b), gaussianFunction s c (x + y))
  have hbd := abs_tsum_sub_meanDensity_le b hs c
  have hup : I ≤ ENNReal.ofReal (K * (1 + δ)) * volume S := by
    rw [← setLIntegral_const]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.mp (hbd x)).2
    linarith
  have hlo : ENNReal.ofReal (K * (1 - δ)) * volume S ≤ I := by
    rw [← setLIntegral_const]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.mp (hbd x)).1
    linarith
  have hIt : I ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt) hup
  have hup' : I.toReal ≤ K * (1 + δ) * (volume S).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt) hup
    rwa [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (meanDensity_pos b hs).le (by linarith))] at this
  have hlo' : K * (1 - δ) * (volume S).toReal ≤ I.toReal := by
    have := ENNReal.toReal_mono hIt hlo
    rw [ENNReal.toReal_mul] at this
    refine le_trans ?_ this
    gcongr
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  rw [gaussianModLattice_apply b hs c B hB, uniformModLattice_apply _ b B hB,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hC.le]
  change |C⁻¹ * I.toReal - V⁻¹ * (volume S).toReal| ≤ δ * (V⁻¹ * (volume S).toReal)
  have hCK : C⁻¹ * K = V⁻¹ := by
    rw [hK]
    field_simp
  have hp : 0 ≤ (volume S).toReal := ENNReal.toReal_nonneg
  have hu : C⁻¹ * I.toReal ≤ V⁻¹ * (1 + δ) * (volume S).toReal := by
    calc C⁻¹ * I.toReal ≤ C⁻¹ * (K * (1 + δ) * (volume S).toReal) :=
          mul_le_mul_of_nonneg_left hup' (inv_nonneg.mpr hC.le)
      _ = V⁻¹ * (1 + δ) * (volume S).toReal := by rw [← hCK]; ring
  have hl : V⁻¹ * (1 - δ) * (volume S).toReal ≤ C⁻¹ * I.toReal := by
    calc V⁻¹ * (1 - δ) * (volume S).toReal = C⁻¹ * (K * (1 - δ) * (volume S).toReal) := by
          rw [← hCK]; ring
      _ ≤ C⁻¹ * I.toReal := mul_le_mul_of_nonneg_left hlo' (inv_nonneg.mpr hC.le)
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The smoothing parameter -/

/-- The Gaussian mass of the nonzero dual vectors decreases as the width `t` grows. -/
private lemma gaussianMass_dual_antitone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℤ E) {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h : t₁ ≤ t₂) :
    gaussianMass (E := E) (1 / t₂) 0 (↑(dualLattice L) \ {0}) ≤
      gaussianMass (E := E) (1 / t₁) 0 (↑(dualLattice L) \ {0}) := by
  refine tsum_le_tsum fun w => ENNReal.ofReal_le_ofReal ?_
  rw [gaussianFunction_one_div, gaussianFunction_one_div]
  refine Real.exp_le_exp.mpr ?_
  have h2 : t₁ ^ 2 ≤ t₂ ^ 2 := pow_le_pow_left₀ h₁.le h 2
  have h3 : 0 ≤ Real.pi * ‖(w : E)‖ ^ 2 := by positivity
  nlinarith

open Filter Topology in
/-- For large widths the Gaussian mass of the nonzero dual vectors is small. -/
private lemma exists_gaussianMass_dual_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) {ι : Type*} [Finite ι] (b : Basis ι ℝ E)
    (hb : L = Submodule.span ℤ (Set.range b)) {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧
      gaussianMass (E := E) (1 / t) 0 (↑(dualLattice L) \ {0}) ≤ ENNReal.ofReal ε := by
  cases nonempty_fintype ι
  have hlim : Tendsto (fun t => dualDefect b t) atTop (𝓝 0) := by
    have h : Tendsto (fun t => ∑' m : ι → ℤ,
        if m = 0 then 0 else gaussianFunction (1 / t) 0 (dualVec b m)) atTop
        (𝓝 (∑' _ : ι → ℤ, (0 : ℝ))) :=
      tendsto_tsum_of_dominated_convergence (summable_dualDefect_terms b hs) (fun m => ?_) ?_
    · rw [tsum_zero] at h
      exact h
    · by_cases hm : m = 0
      · simp only [hm, ite_true]
        exact tendsto_const_nhds
      · simp only [hm, ite_false, gaussianFunction_one_div]
        have hw : 0 < ‖dualVec b m‖ :=
          norm_pos_iff.mpr ((dualVec_eq_zero_iff b m).not.mpr hm)
        have hneg : -Real.pi * ‖dualVec b m‖ ^ 2 < 0 := by
          have : 0 < Real.pi * ‖dualVec b m‖ ^ 2 := by positivity
          linarith
        exact Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg hneg)
    · filter_upwards [eventually_ge_atTop s] with t hst m
      split_ifs
      · simp
      · rw [Real.norm_of_nonneg (gaussianFunction_pos _ _ _).le, gaussianFunction_one_div,
          gaussianFunction_one_div]
        refine Real.exp_le_exp.mpr ?_
        have h2 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.le hst 2
        have h3 : 0 ≤ Real.pi * ‖dualVec b m‖ ^ 2 := by positivity
        nlinarith
  obtain ⟨t, ht, ht0⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  refine ⟨t, ht0, ?_⟩
  rw [gaussianMass_dual_eq_ofReal L b hb ht0]
  exact ENNReal.ofReal_le_ofReal ht.le

open Filter Topology in
/-- The Gaussian mass of the nonzero dual vectors is lower semicontinuous from the right in
the width. -/
private lemma gaussianMass_dual_le_of_forall_gt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℤ E) {s : ℝ} {a : ℝ≥0∞}
    (h : ∀ t, s < t → gaussianMass (E := E) (1 / t) 0 (↑(dualLattice L) \ {0}) ≤ a) :
    gaussianMass (E := E) (1 / s) 0 (↑(dualLattice L) \ {0}) ≤ a := by
  rw [gaussianMass, tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have hcont : Continuous fun t : ℝ =>
      ∑ x ∈ T, ENNReal.ofReal (gaussianFunction (1 / t) 0 (x : E)) := by
    simp_rw [gaussianFunction_one_div]
    exact continuous_finsetSum _ fun x _ => ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto (x := 𝓝[>] s)
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
  exact (sum_le_tsum T).trans (h t ht)

/-- Above the smoothing parameter, the Gaussian mass of the nonzero dual vectors is at most
`ε`. -/
private lemma gaussianMass_dual_le_of_smoothingParameter_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type*} [Finite ι]
    (b : Basis ι ℝ E) (hb : L = Submodule.span ℤ (Set.range b)) {s : ℝ} (hs : 0 < s)
    {ε : ℝ} (hε : 0 < ε) (hle : smoothingParameter L ε ≤ s) :
    gaussianMass (E := E) (1 / s) 0 (↑(dualLattice L) \ {0}) ≤ ENNReal.ofReal ε := by
  have hne : {t : ℝ | 0 < t ∧
      gaussianMass (E := E) (1 / t) 0 (↑(dualLattice L) \ {0}) ≤ ENNReal.ofReal ε}.Nonempty :=
    exists_gaussianMass_dual_le L b hb hs hε
  refine gaussianMass_dual_le_of_forall_gt L fun t ht => ?_
  obtain ⟨a, ⟨ha0, ha⟩, hat⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt hle ht)
  exact (gaussianMass_dual_antitone L ha0 hat.le).trans ha

/-! ### The main result -/

/-- **A Gaussian reduced modulo a lattice is close to uniform.** Let `L` be a full-rank
lattice in a finite-dimensional real inner-product space, `s > 0`, and `c` any center.
The total variation distance between the continuous Gaussian of width `s` and center `c`,
reduced modulo `L`, and the uniform law on `E / L` is at most
`ρ_{1/s}(L^* ∖ {0}) / 2`. For every `ε > 0`, if `s ≥ smoothingParameter L ε`,
the same distance is at most `ε / 2`.

The basis condition identifies the cell used to construct the uniform law with a fundamental
domain of `L`. Both laws are bundled finite measures. The first inequality is written in
`ℝ≥0∞` using `ENNReal.ofReal` of the nonnegative total variation distance, preserving the
Gaussian mass without converting a potentially infinite sum to a real number.

Sources: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007; O. Regev, "On Lattices, Learning with Errors,
Random Linear Codes, and Cryptography", Journal of the ACM 56(6), 2009. -/
public theorem gaussianModLattice_closeToUniform {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (hb : L = Submodule.span ℤ (Set.range b)) (s : ℝ) (hs : 0 < s) (c : E) :
    let d := totalVariationDist (gaussianModLattice L s c).toMeasure
      (uniformModLattice L b).toMeasure
    ENNReal.ofReal d ≤ gaussianMass (E := E) (1 / s) 0 (↑(dualLattice L) \ {0}) / 2 ∧
      ∀ ε : ℝ, 0 < ε → smoothingParameter L ε ≤ s → d ≤ ε / 2 := by
  intro d
  have hmass := gaussianMass_dual_eq_ofReal L b hb hs
  have hd : d ≤ dualDefect b s / 2 := by
    change totalVariationDist (gaussianModLattice L s c).toMeasure
      (uniformModLattice L b).toMeasure ≤ dualDefect b s / 2
    subst hb
    exact totalVariationDist_le_of_abs_sub_le _ _ (gaussianModLattice_univ _ hs c)
      (uniformModLattice_univ _ b) fun B hB => abs_gaussian_sub_uniform_le b hs c B hB
  refine ⟨?_, fun ε hε hle => ?_⟩
  · calc ENNReal.ofReal d ≤ ENNReal.ofReal (dualDefect b s / 2) := ENNReal.ofReal_le_ofReal hd
      _ = gaussianMass (E := E) (1 / s) 0 (↑(dualLattice L) \ {0}) / 2 := by
        rw [hmass, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  · have h := gaussianMass_dual_le_of_smoothingParameter_le L b hb hs hε hle
    rw [hmass, ENNReal.ofReal_le_ofReal_iff hε.le] at h
    linarith

end Cslib.Crypto.GaussianModLattice
