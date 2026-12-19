/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import PhyslibExt.CondensedMatter.Crystallography.BravaisLattice

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import MathlibExt.Analysis.Distribution.GaussianSchwartz
import MathlibExt.Analysis.Fourier.PoissonSummation

/-!
# Meromorphic continuation of the three-dimensional Epstein zeta function

This module proves
`MathlibExt.Geometry.EpsteinZetaThreeDimWanted.epsteinZeta_threeDim_meromorphicContinuation`:
for a Bravais lattice `Λ = B ℤ³` with `|det B| = 1`, the series
`Z Λ s = (1 / 2) * ∑' p ∈ Λ ∖ {0}, |p| ^ (-s)` converges for `3 < s.re` and continues to a
meromorphic function on `ℂ`, holomorphic off a simple pole at `s = 3` and unique on `{3}ᶜ`.

## Proof outline

* The theta function `θ_Λ t = ∑ n : ℤ³, exp (-π t |B n|²)` is continuous on `t > 0`, and
  `θ_Λ t - 1` decays exponentially as `t → ∞`, since `|B n|²` is bounded below on `n ≠ 0`.
* Poisson summation on `ℤ³`, applied to the Gaussian composed with `B`, together with the
  Fourier transform of the Gaussian and the linear change of variables `v ↦ B v`, gives
  `θ_Λ (1 / x) = x ^ (3 / 2) * θ_{Λ*} x`, where `Λ*` has basis matrix `(B⁻¹)ᵀ`.
* Thus `(θ_Λ, θ_{Λ*})` is a functional-equation pair of weight `3 / 2`, whose completed Mellin
  transform `Λ(w) = Λ₀(w) - 1 / w - 1 / (3 / 2 - w)` has `Λ₀` entire. For `3 < s.re`,
  `Λ(s / 2) = π ^ (-s / 2) Γ(s / 2) ∑_{n ≠ 0} |B n| ^ (-s)`.
* The continuation is `π ^ (s / 2) Λ(s / 2) / (2 Γ(s / 2))`, rewritten through `Λ₀` and
  `1 / Γ` so that only the term `1 / (3 / 2 - s / 2)` is singular. Near `s = 3` it equals
  `(s - 3)⁻¹ G(s)` with `G` entire and `G 3 = π ^ (3 / 2) / Γ(3 / 2) ≠ 0`, so the pole is simple.
  Uniqueness follows from the identity theorem on the connected set `{3}ᶜ`.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Geometry.EpsteinZetaThreeDimWanted

noncomputable def epsteinTerm (p : EuclideanSpace ℝ (Fin 3)) (s : ℂ) : ℂ :=
  Complex.exp (-s * Complex.log (‖p‖ : ℂ))

noncomputable def epsteinZetaSeries (Λ : Crystallography.BravaisLattice) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑' p : {p : EuclideanSpace ℝ (Fin 3) // p ∈ Λ.lattice ∧ p ≠ 0},
    epsteinTerm ↑p s

section Helpers

private lemma norm_epsteinTerm (p : EuclideanSpace ℝ (Fin 3)) (hp : p ≠ 0) (s : ℂ) :
    ‖epsteinTerm p s‖ = ‖p‖ ^ (-s.re) := by
  rw [epsteinTerm, Complex.norm_exp, ← Complex.ofReal_log (norm_nonneg p),
    Real.rpow_def_of_pos (norm_pos_iff.mpr hp)]
  congr 1
  simp [Complex.mul_re, mul_comm]

private lemma summable_epsteinTerm (Λ : Crystallography.BravaisLattice) (s : ℂ)
    (hs : 3 < s.re) :
    Summable (fun p : {p : EuclideanSpace ℝ (Fin 3) // p ∈ Λ.lattice ∧ p ≠ 0} =>
      (1 / 2 : ℂ) * epsteinTerm ↑p s) := by
  have hrank : Module.finrank ℤ Λ.lattice = 3 := by
    rw [ZLattice.rank ℝ Λ.lattice]
    simp
  have hsum : Summable (fun p : Λ.lattice => ‖p‖ ^ (-s.re)) :=
    ZLattice.summable_norm_rpow Λ.lattice (-s.re) (by
      rw [hrank]
      norm_num only [Nat.cast_ofNat]
      linarith)
  let inclusion : {p : EuclideanSpace ℝ (Fin 3) // p ∈ Λ.lattice ∧ p ≠ 0} → Λ.lattice :=
    fun p => ⟨p.1, p.2.1⟩
  have hinj : Function.Injective inclusion := by
    intro p q h
    exact Subtype.ext (congrArg (fun x : Λ.lattice => x.1) h)
  have hnorm : Summable (fun p : {p : EuclideanSpace ℝ (Fin 3) //
      p ∈ Λ.lattice ∧ p ≠ 0} => ‖epsteinTerm ↑p s‖) := by
    convert hsum.comp_injective hinj using 1
    ext p
    exact norm_epsteinTerm p.1 p.2.2 s
  exact hnorm.of_norm.mul_left (1 / 2 : ℂ)

private lemma continuation_unique (Λ : Crystallography.BravaisLattice) (F G : ℂ → ℂ)
    (hF : ∀ s : ℂ, 3 < s.re → F s = epsteinZetaSeries Λ s)
    (hG : ∀ s : ℂ, 3 < s.re → G s = epsteinZetaSeries Λ s)
    (hFa : AnalyticOnNhd ℂ F {3}ᶜ) (hGa : AnalyticOnNhd ℂ G {3}ᶜ) :
    Set.EqOn G F {3}ᶜ := by
  have hconn : IsPreconnected ({3}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex])
      (3 : ℂ)).isPreconnected
  have hfour : (4 : ℂ) ∈ ({3}ᶜ : Set ℂ) := by norm_num
  have hlocal : G =ᶠ[nhds (4 : ℂ)] F := by
    have hopen : IsOpen {s : ℂ | 3 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (4 : ℂ) ∈ {s : ℂ | 3 < s.re} by norm_num)] with s hs
    exact (hG s hs).trans (hF s hs).symm
  exact hGa.eqOn_of_preconnected_of_eventuallyEq hFa hconn hfour hlocal

open scoped Real FourierTransform Matrix
open MeasureTheory Filter Asymptotics

private lemma norm_latticeVector_ne_zero (Λ : Crystallography.BravaisLattice) {n : Fin 3 → ℤ}
    (hn : n ≠ 0) : ‖Λ.latticeVector n‖ ≠ 0 := by
  rw [norm_ne_zero_iff]
  intro h
  exact hn (Λ.latticeVector_injective (h.trans (map_zero _).symm))

private lemma exists_sq_le_norm_latticeVector (Λ : Crystallography.BravaisLattice) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : Fin 3 → ℤ, ‖Λ.latticeVector n‖ ≠ 0 → c ≤ ‖Λ.latticeVector n‖ ^ 2 := by
  set L := (Λ.basis.equivFunL : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))
  refine ⟨(1 / (‖L‖ + 1)) ^ 2, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra h
    exact hn0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have h1 : (1 : ℝ) ≤ ‖((n i : ℤ) : ℝ)‖ := by
    rw [Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hi
  have hL : L (Λ.latticeVector n) = fun j => (n j : ℝ) := by
    change Λ.basis.equivFunL (Λ.latticeVector n) = _
    funext j
    rw [Module.Basis.equivFunL_apply]
    exact congrFun (Λ.repr_latticeVector n) j
  have h2 : ‖((n i : ℤ) : ℝ)‖ ≤ ‖L (Λ.latticeVector n)‖ := by
    rw [hL]
    exact norm_le_pi_norm (fun j => (n j : ℝ)) i
  have h3 := L.le_opNorm (Λ.latticeVector n)
  have hpos := norm_nonneg (Λ.latticeVector n)
  have hLn := norm_nonneg L
  have h4 : 1 / (‖L‖ + 1) ≤ ‖Λ.latticeVector n‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact pow_le_pow_left₀ (by positivity) h4 2

private lemma summable_norm_latticeVector_rpow (Λ : Crystallography.BravaisLattice) {r : ℝ}
    (hr : r < -3) : Summable fun n : Fin 3 → ℤ => ‖Λ.latticeVector n‖ ^ r := by
  have hrank : Module.finrank ℤ Λ.lattice = 3 := by
    rw [ZLattice.rank ℝ Λ.lattice]
    simp
  have hsum := ZLattice.summable_norm_rpow Λ.lattice r (by
    rw [hrank]
    norm_num only [Nat.cast_ofNat]
    exact hr)
  let ι : (Fin 3 → ℤ) → Λ.lattice := fun n => ⟨Λ.latticeVector n, (Λ.mem_lattice_iff _).2 ⟨n, rfl⟩⟩
  have hinj : Function.Injective ι := fun a b h =>
    Λ.latticeVector_injective (congrArg Subtype.val h)
  exact (hsum.comp_injective hinj).congr fun n => by
    rw [Function.comp_apply, ← Submodule.norm_coe]

private lemma summable_exp_theta (Λ : Crystallography.BravaisLattice) {t : ℝ} (ht : 0 < t) :
    Summable fun n : Fin 3 → ℤ => Real.exp (-π * ‖Λ.latticeVector n‖ ^ 2 * t) := by
  refine Summable.of_norm_bounded_eventually
    ((summable_norm_latticeVector_rpow Λ (r := -4) (by norm_num)).mul_left (2 / (π * t) ^ 2)) ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  have hr : 0 < ‖Λ.latticeVector n‖ :=
    lt_of_le_of_ne (norm_nonneg _) (norm_latticeVector_ne_zero Λ hn).symm
  set r := ‖Λ.latticeVector n‖
  have hy : 0 < π * r ^ 2 * t := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hy.le
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_neg hr.le,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show -π * r ^ 2 * t = -(π * r ^ 2 * t) by ring, Real.exp_neg]
  calc (Real.exp (π * r ^ 2 * t))⁻¹ ≤ ((π * r ^ 2 * t) ^ 2 / 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
    _ = 2 / (π * t) ^ 2 * (r ^ 4)⁻¹ := by
        field_simp

private noncomputable def thetaR (Λ : Crystallography.BravaisLattice) (t : ℝ) : ℝ :=
  ∑' n : Fin 3 → ℤ, Real.exp (-π * ‖Λ.latticeVector n‖ ^ 2 * t)

private noncomputable def theta (Λ : Crystallography.BravaisLattice) (t : ℝ) : ℂ :=
  (thetaR Λ t : ℂ)

private lemma continuousOn_theta (Λ : Crystallography.BravaisLattice) :
    ContinuousOn (theta Λ) (Set.Ioi 0) := by
  intro t₀ ht₀
  have ht₀' : 0 < t₀ := ht₀
  have h : ContinuousOn (thetaR Λ) (Set.Ioi (t₀ / 2)) := by
    refine continuousOn_tsum (u := fun n => Real.exp (-π * ‖Λ.latticeVector n‖ ^ 2 * (t₀ / 2)))
      (fun n => by fun_prop) (summable_exp_theta Λ (by positivity)) ?_
    intro n t ht
    have ht' : t₀ / 2 < t := ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.2
    have : 0 ≤ π * ‖Λ.latticeVector n‖ ^ 2 := by positivity
    nlinarith
  have hc : ContinuousAt (thetaR Λ) t₀ := h.continuousAt (Ioi_mem_nhds (by linarith))
  exact (Complex.continuous_ofReal.continuousAt.comp hc).continuousWithinAt

private lemma hasSum_theta_sub_one (Λ : Crystallography.BravaisLattice) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : Fin 3 → ℤ => if ‖Λ.latticeVector n‖ = 0 then 0 else
      Real.exp (-π * ‖Λ.latticeVector n‖ ^ 2 * t)) (thetaR Λ t - 1) := by
  have h := (summable_exp_theta Λ ht).hasSum
  convert h.sub (hasSum_ite_eq (0 : Fin 3 → ℤ) (1 : ℝ)) using 1
  · funext n
    by_cases hn : n = 0
    · subst hn
      simp
    · simp [hn, norm_latticeVector_ne_zero Λ hn]
  · rfl

private lemma theta_sub_one_isBigO (Λ : Crystallography.BravaisLattice) (r : ℝ) :
    (fun t => theta Λ t - 1) =O[atTop] (· ^ r) := by
  obtain ⟨c, hc, hcle⟩ := exists_sq_le_norm_latticeVector Λ
  have hexp : (fun t : ℝ => theta Λ t - 1) =O[atTop] (fun t => Real.exp (-(π * c) * t)) := by
    refine Asymptotics.IsBigO.of_bound (Real.exp (π * c) * (thetaR Λ 1 - 1)) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have h1 := hasSum_theta_sub_one Λ (by linarith : 0 < t)
    have h2 := (hasSum_theta_sub_one Λ one_pos).mul_left (Real.exp (-(π * c) * (t - 1)))
    have hle : thetaR Λ t - 1 ≤ Real.exp (-(π * c) * (t - 1)) * (thetaR Λ 1 - 1) := by
      refine hasSum_le (fun n => ?_) h1 h2
      by_cases hn : ‖Λ.latticeVector n‖ = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have hq := hcle n hn
        have hprod : 0 ≤ π * (‖Λ.latticeVector n‖ ^ 2 - c) * (t - 1) :=
          mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by linarith)
        nlinarith
    have hnn : 0 ≤ thetaR Λ t - 1 := h1.nonneg fun n => by
      by_cases hn : ‖Λ.latticeVector n‖ = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        positivity
    have hθ : theta Λ t - 1 = ((thetaR Λ t - 1 : ℝ) : ℂ) := by
      simp [theta]
    rw [hθ, Complex.norm_real, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc thetaR Λ t - 1 ≤ Real.exp (-(π * c) * (t - 1)) * (thetaR Λ 1 - 1) := hle
      _ = Real.exp (π * c) * (thetaR Λ 1 - 1) * Real.exp (-(π * c) * t) := by
        rw [show -(π * c) * (t - 1) = π * c + -(π * c) * t by ring, Real.exp_add]
        ring
  exact hexp.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity) r).isBigO

/-- The dual lattice, with basis matrix `(B⁻¹)ᵀ`. -/
private noncomputable def dualLat (Λ : Crystallography.BravaisLattice) :
    Crystallography.BravaisLattice where
  basisMatrix := (Λ.basisMatrix⁻¹)ᵀ
  det_ne_zero := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero Λ.det_ne_zero

/-- The linear automorphism `v ↦ B v` of Euclidean space. -/
private noncomputable def matEquiv (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.det ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 (B *ᵥ WithLp.ofLp v)
      invFun := fun v => WithLp.toLp 2 (B⁻¹ *ᵥ WithLp.ofLp v)
      map_add' := fun v w => by
        simp [Matrix.mulVec_add]
      map_smul' := fun c v => by
        simp [Matrix.mulVec_smul]
      left_inv := fun v => by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB)]
      right_inv := fun v => by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB)] }

private lemma matEquiv_apply (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    matEquiv B hB v = WithLp.toLp 2 (B *ᵥ WithLp.ofLp v) := rfl

private lemma det_matEquiv (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.det ≠ 0) :
    LinearMap.det ((matEquiv B hB : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = B.det := by
  have h : ((matEquiv B hB : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = Matrix.toEuclideanLin B := by
    ext v
    simp [matEquiv_apply, Matrix.toLpLin_apply]
  rw [h, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private lemma fourier_comp_matEquiv (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.det ≠ 0)
    (hdet : |B.det| = 1) (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (matEquiv B hB) f) ξ =
      𝓕 (⇑f) (WithLp.toLp 2 ((B⁻¹)ᵀ *ᵥ WithLp.ofLp ξ)) := by
  set η : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((B⁻¹)ᵀ *ᵥ WithLp.ofLp ξ) with hη
  have hmap : Measure.map (matEquiv B hB) volume =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
    have h := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (f := ((matEquiv B hB : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
      (by rw [det_matEquiv]; exact hB)
    rw [det_matEquiv, abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul] at h
    exact h
  have key : ∀ v : EuclideanSpace ℝ (Fin 3), inner ℝ v ξ = inner ℝ (matEquiv B hB v) η := by
    intro v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [matEquiv_apply, hη, WithLp.ofLp_toLp, star_trivial]
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB), Matrix.vecMul_one]
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  calc ∫ v, 𝐞 (-inner ℝ v ξ) •
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (matEquiv B hB) f) v
      = ∫ v, (fun w => 𝐞 (-inner ℝ w η) • f w) (matEquiv B hB v) := by
        congr 1
        ext v
        simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, key]
    _ = ∫ w, 𝐞 (-inner ℝ w η) • f w ∂(Measure.map (matEquiv B hB) volume) := by
        have h := integral_map_equiv (μ := volume) (matEquiv B hB).toHomeomorph.toMeasurableEquiv
          (fun w => 𝐞 (-inner ℝ w η) • f w)
        simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at h
        exact h.symm
    _ = ∫ w, 𝐞 (-inner ℝ w η) • f w := by rw [hmap]

private lemma exists_schwartz_gaussian (b : ℝ) (hb : 0 < b) :
    ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
      ∀ v, f v = Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) := by
  obtain ⟨g, hg⟩ := MathlibExt.Analysis.Distribution.GaussianSchwartzWanted.gaussian_mem_schwartz
    (E := EuclideanSpace ℝ (Fin 3))
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) (Real.sqrt b)
      (by positivity)).toContinuousLinearEquiv
  refine ⟨SchwartzMap.postcompCLM Complex.ofRealCLM
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g), fun v => ?_⟩
  simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, hg, Complex.ofRealCLM_apply, e]
  rw [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.smulOfNeZero_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hb.le, Complex.ofReal_exp]
  push_cast
  ring_nf

private lemma theta_one_div (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) {x : ℝ} (hx : 0 < x) :
    theta Λ (1 / x) = ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) * theta (dualLat Λ) x := by
  obtain ⟨f, hf⟩ := exists_schwartz_gaussian (π / x) (by positivity)
  set g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (matEquiv Λ.basisMatrix Λ.det_ne_zero) f
  have key := SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace g 0
  have hL : ∀ n : Fin 3 → ℤ, g (0 + WithLp.toLp 2 (fun i => (n i : ℝ))) =
      ((Real.exp (-π * ‖Λ.latticeVector n‖ ^ 2 * (1 / x)) : ℝ) : ℂ) := by
    intro n
    rw [zero_add]
    simp only [g, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, hf]
    rw [show matEquiv Λ.basisMatrix Λ.det_ne_zero (WithLp.toLp 2 fun i => (n i : ℝ)) =
      Λ.latticeVector n from rfl, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hfour : ∀ w : EuclideanSpace ℝ (Fin 3), 𝓕 (⇑f) w =
      ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ((Real.exp (-π * ‖w‖ ^ 2 * x) : ℝ) : ℂ) := by
    intro w
    have hfun : (⇑f : EuclideanSpace ℝ (Fin 3) → ℂ) =
        fun v => Complex.exp (-((π / x : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2) := funext hf
    have hre : 0 < (((π / x : ℝ) : ℂ)).re := by
      rw [Complex.ofReal_re]
      positivity
    rw [hfun, fourier_gaussian_innerProductSpace hre w, finrank_euclideanSpace_fin]
    have h1 : (π : ℂ) / ((π / x : ℝ) : ℂ) = (x : ℂ) := by
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
      push_cast
      field_simp
    have h2 : ((3 : ℕ) : ℂ) / 2 = ((3 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, h2, ← Complex.ofReal_cpow hx.le, Complex.ofReal_exp]
    congr 2
    have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  have hR : ∀ m : Fin 3 → ℤ, 𝓕 g (WithLp.toLp 2 (fun i => (m i : ℝ))) *
      (𝐞 (inner ℝ (WithLp.toLp 2 (fun i => (m i : ℝ)) : EuclideanSpace ℝ (Fin 3)) 0) : ℂ) =
      ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        ((Real.exp (-π * ‖(dualLat Λ).latticeVector m‖ ^ 2 * x) : ℝ) : ℂ) := by
    intro m
    rw [inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
      fourier_comp_matEquiv _ _ hvol, hfour]
    rfl
  rw [tsum_congr hL, tsum_congr hR, tsum_mul_left] at key
  simp only [theta, thetaR, Complex.ofReal_tsum]
  exact key

/-- The theta functions of `Λ` and of its dual lattice form a functional-equation pair of
weight `3 / 2`. -/
private noncomputable def thetaFEPair (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) : WeakFEPair ℂ where
  f := theta Λ
  g := theta (dualLat Λ)
  k := 3 / 2
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (continuousOn_theta Λ).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_theta _).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    rw [theta_one_div Λ hvol hx, one_mul, smul_eq_mul]
  hf_top := theta_sub_one_isBigO Λ
  hg_top := theta_sub_one_isBigO _

private lemma thetaFEPair_Λ (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) (w : ℂ) :
    (thetaFEPair Λ hvol).Λ w = (thetaFEPair Λ hvol).Λ₀ w - 1 / w - 1 / (3 / 2 - w) := by
  simp only [WeakFEPair.Λ, smul_eq_mul]
  simp only [thetaFEPair]
  push_cast
  ring

/-- The continuation of the Epstein zeta function. -/
private noncomputable def contF (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((π : ℂ) ^ (s / 2) * (((thetaFEPair Λ hvol).Λ₀ (s / 2) - 1 / (3 / 2 - s / 2)) *
    (Complex.Gamma (s / 2))⁻¹ - (Complex.Gamma (s / 2 + 1))⁻¹))

/-- Nonzero integer vectors correspond to nonzero lattice vectors. -/
private noncomputable def latEquiv (Λ : Crystallography.BravaisLattice) :
    {n : Fin 3 → ℤ // n ≠ 0} ≃ {p : EuclideanSpace ℝ (Fin 3) // p ∈ Λ.lattice ∧ p ≠ 0} :=
  Equiv.ofBijective (fun n => ⟨Λ.latticeVector n.1, (Λ.mem_lattice_iff _).2 ⟨n.1, rfl⟩,
      fun h => n.2 (Λ.latticeVector_injective (h.trans (map_zero _).symm))⟩)
    ⟨fun a b h => Subtype.ext (Λ.latticeVector_injective (congrArg Subtype.val h)), fun p => by
      obtain ⟨n, hn⟩ := (Λ.mem_lattice_iff _).1 p.2.1
      exact ⟨⟨n, fun h0 => p.2.2 (by rw [← hn, h0, map_zero])⟩, Subtype.ext hn⟩⟩

private lemma coe_latEquiv (Λ : Crystallography.BravaisLattice) (n : {n : Fin 3 → ℤ // n ≠ 0}) :
    (latEquiv Λ n : EuclideanSpace ℝ (Fin 3)) = Λ.latticeVector n.1 := rfl

private lemma contF_eq_series (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) (s : ℂ) (hs : 3 < s.re) :
    contF Λ hvol s = epsteinZetaSeries Λ s := by
  set P := thetaFEPair Λ hvol
  have hs0 : 0 < s.re := by linarith
  have hsne : s ≠ 0 := fun h => by simp [h] at hs0
  have hw0 : s / 2 ≠ 0 := div_ne_zero hsne two_ne_zero
  have hw : P.k < (s / 2).re := by
    simp only [P, thetaFEPair, Complex.div_ofNat_re]
    linarith
  have hM : mellin (fun x => theta Λ x - 1) (s / 2) = P.Λ (s / 2) := (P.hasMellin hw).2
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasSum (fun n : Fin 3 → ℤ =>
      if ‖Λ.latticeVector n‖ = 0 then 0 else
        (fun _ => (1 : ℂ)) n * Real.exp (-π * ‖Λ.latticeVector n‖ ^ 2 * t)) (theta Λ t - 1) := by
    intro t ht
    have h := Complex.hasSum_ofReal.2 (hasSum_theta_sub_one Λ (t := t) ht)
    convert h using 1
    · funext n
      by_cases hn : ‖Λ.latticeVector n‖ = 0 <;> simp [hn]
    · simp [theta]
  have hsum : Summable fun n : Fin 3 → ℤ =>
      ‖(fun _ => (1 : ℂ)) n‖ / |‖Λ.latticeVector n‖| ^ s.re := by
    refine (summable_norm_latticeVector_rpow Λ (r := -s.re) (by linarith)).congr fun n => ?_
    rw [norm_one, abs_norm, Real.rpow_neg (norm_nonneg _), one_div]
  have hS := hasSum_mellin_pi_mul_sq hs0 hF hsum
  rw [hM] at hS
  have hΓ : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.div_ofNat_re]; linarith)
  have hπ : (π : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    simp [Real.pi_ne_zero]
  have hcontF : contF Λ hvol s = (π : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹ *
      ((1 / 2 : ℂ) * P.Λ (s / 2)) := by
    rw [contF, thetaFEPair_Λ, Complex.Gamma_add_one _ hw0]
    field_simp
    ring
  have hS2 := (hS.mul_left ((1 / 2 : ℂ))).mul_left ((π : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹)
  rw [← hcontF] at hS2
  set h : (Fin 3 → ℤ) → ℂ := fun n => (1 / 2 : ℂ) * (1 / (‖Λ.latticeVector n‖ : ℂ) ^ s) with hh
  have hS3 : HasSum h (contF Λ hvol s) := by
    convert hS2 using 1
    funext n
    simp only [hh, Complex.Gammaℝ_def, abs_norm, mul_one]
    rw [neg_div, Complex.cpow_neg]
    field_simp
  have hsupp : Function.support h ⊆ {n | n ≠ 0} := by
    intro n hn
    by_contra h0
    apply hn
    simp only [Set.mem_ofPred_eq, not_not] at h0
    simp [hh, h0, Complex.zero_cpow hsne]
  have hS4 : HasSum (h ∘ Subtype.val : {n : Fin 3 → ℤ // n ≠ 0} → ℂ) (contF Λ hvol s) :=
    (hasSum_subtype_iff_of_support_subset hsupp).2 hS3
  have hterm : ∀ n : {n : Fin 3 → ℤ // n ≠ 0},
      (fun p : {p : EuclideanSpace ℝ (Fin 3) // p ∈ Λ.lattice ∧ p ≠ 0} =>
        (1 / 2 : ℂ) * epsteinTerm ↑p s) (latEquiv Λ n) = (h ∘ Subtype.val) n := by
    intro n
    have hr : ((‖Λ.latticeVector n.1‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_latticeVector_ne_zero Λ n.2)
    simp only [Function.comp_apply, hh, coe_latEquiv, epsteinTerm]
    rw [Complex.cpow_def_of_ne_zero hr, one_div (Complex.exp _), ← Complex.exp_neg]
    ring_nf
  have hS5 : HasSum (fun p : {p : EuclideanSpace ℝ (Fin 3) // p ∈ Λ.lattice ∧ p ≠ 0} =>
      (1 / 2 : ℂ) * epsteinTerm ↑p s) (contF Λ hvol s) := by
    rw [← (latEquiv Λ).hasSum_iff]
    exact hS4.congr_fun fun n => hterm n
  rw [epsteinZetaSeries, ← tsum_mul_left]
  exact hS5.tsum_eq.symm

private lemma differentiableAt_contF (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) {s : ℂ} (hs : s ≠ 3) :
    DifferentiableAt ℂ (contF Λ hvol) s := by
  have h3 : (3 / 2 : ℂ) - s / 2 ≠ 0 := by
    intro h
    apply hs
    linear_combination -2 * h
  have hpi : DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) ^ (s / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
  have hΛ₀ : DifferentiableAt ℂ (fun s : ℂ => (thetaFEPair Λ hvol).Λ₀ (s / 2)) s := by
    have := (thetaFEPair Λ hvol).differentiable_Λ₀.comp (differentiable_id.div_const (2 : ℂ))
    exact this s
  have hdiv : DifferentiableAt ℂ (fun s : ℂ => 1 / (3 / 2 - s / 2)) s :=
    (differentiableAt_const _).div ((differentiableAt_const _).sub
      (differentiableAt_id.div_const 2)) h3
  have hG : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s / 2))⁻¹) s := by
    have := Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const (2 : ℂ))
    exact this s
  have hG1 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s / 2 + 1))⁻¹) s := by
    have := Complex.differentiable_one_div_Gamma.comp
      ((differentiable_id.div_const (2 : ℂ)).add_const (1 : ℂ))
    exact this s
  unfold contF
  exact (differentiableAt_const _).mul (hpi.mul (((hΛ₀.sub hdiv).mul hG).sub hG1))

private lemma analyticOnNhd_contF (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) : AnalyticOnNhd ℂ (contF Λ hvol) {3}ᶜ := by
  intro s hs
  refine DifferentiableOn.analyticAt (s := {3}ᶜ) (fun w hw => ?_)
    (isOpen_compl_singleton.mem_nhds hs)
  exact (differentiableAt_contF Λ hvol hw).differentiableWithinAt

/-- The residue part of the continuation near `s = 3`. -/
private noncomputable def contG (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) (s : ℂ) : ℂ :=
  (s - 3) * ((1 / 2 : ℂ) * ((π : ℂ) ^ (s / 2) * ((thetaFEPair Λ hvol).Λ₀ (s / 2) *
    (Complex.Gamma (s / 2))⁻¹ - (Complex.Gamma (s / 2 + 1))⁻¹))) +
    (π : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹

private lemma differentiable_contG (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) : Differentiable ℂ (contG Λ hvol) := by
  intro s
  have hpi : DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) ^ (s / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
  have hΛ₀ : DifferentiableAt ℂ (fun s : ℂ => (thetaFEPair Λ hvol).Λ₀ (s / 2)) s := by
    have := (thetaFEPair Λ hvol).differentiable_Λ₀.comp (differentiable_id.div_const (2 : ℂ))
    exact this s
  have hG : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s / 2))⁻¹) s := by
    have := Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const (2 : ℂ))
    exact this s
  have hG1 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s / 2 + 1))⁻¹) s := by
    have := Complex.differentiable_one_div_Gamma.comp
      ((differentiable_id.div_const (2 : ℂ)).add_const (1 : ℂ))
    exact this s
  unfold contG
  exact ((differentiableAt_id.sub_const 3).mul ((differentiableAt_const _).mul
    (hpi.mul ((hΛ₀.mul hG).sub hG1)))).add (hpi.mul hG)

private lemma contF_eq_contG (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) :
    ∀ᶠ z in nhdsWithin (3 : ℂ) {3}ᶜ, contF Λ hvol z = (z - 3) ^ (-1 : ℤ) • contG Λ hvol z := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz3 : z - 3 ≠ 0 := sub_ne_zero.2 hz
  have h1 : (1 : ℂ) / (3 / 2 - z / 2) = -2 * (z - 3)⁻¹ := by
    rw [show (3 / 2 : ℂ) - z / 2 = -((z - 3) / 2) by ring, one_div, inv_neg, inv_div,
      div_eq_mul_inv]
    ring
  rw [zpow_neg_one, smul_eq_mul, contF, contG, h1]
  field_simp
  ring

private lemma meromorphicAt_contF_three (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) : MeromorphicAt (contF Λ hvol) 3 := by
  have hG : MeromorphicAt (contG Λ hvol) 3 :=
    ((differentiable_contG Λ hvol).analyticAt 3).meromorphicAt
  have hm : MeromorphicAt (fun z : ℂ => (z - 3) ^ (-1 : ℤ) • contG Λ hvol z) 3 := by
    fun_prop
  exact hm.congr (Filter.EventuallyEq.symm (contF_eq_contG Λ hvol))

private lemma meromorphicOn_contF (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) : MeromorphicOn (contF Λ hvol) Set.univ := by
  intro z _
  by_cases hz : z = 3
  · subst hz
    exact meromorphicAt_contF_three Λ hvol
  · exact (analyticOnNhd_contF Λ hvol z hz).meromorphicAt

private lemma meromorphicOrderAt_contF (Λ : Crystallography.BravaisLattice)
    (hvol : |Λ.basisMatrix.det| = 1) : meromorphicOrderAt (contF Λ hvol) 3 = -1 := by
  have hπ : (π : ℂ) ^ ((3 : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    simp [Real.pi_ne_zero]
  have hΓ : Complex.Gamma ((3 : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hG3 : contG Λ hvol 3 ≠ 0 := by
    simp only [contG, sub_self, zero_mul, zero_add]
    exact mul_ne_zero hπ (inv_ne_zero hΓ)
  have key := (meromorphicOrderAt_eq_int_iff (n := -1) (meromorphicAt_contF_three Λ hvol)).2
    ⟨contG Λ hvol, (differentiable_contG Λ hvol).analyticAt 3, hG3, contF_eq_contG Λ hvol⟩
  exact_mod_cast key

end Helpers

/-- **Meromorphic continuation of the three-dimensional Epstein zeta function.** Let `Λ` be a
three-dimensional Bravais lattice of covolume one, so `|det B| = 1` for its basis matrix `B`.
With `|p|` the Euclidean norm and `|p| ^ (-s) = exp (-s * log |p|)` for `p ≠ 0`, the Epstein zeta
series `Z Λ s = (1 / 2) * ∑' p ∈ Λ ∖ {0}, |p| ^ (-s)` converges absolutely for `3 < s.re`. It
extends to a meromorphic function `F` on all of `ℂ`: `F` agrees with the series for `3 < s.re`,
is holomorphic on `{3}ᶜ`, and has a simple pole at `s = 3` (order `-1`). The continuation is
unique off the pole: any two such continuations agree on `{3}ᶜ`. In particular the value at
`s = 1` is the value `F 1` of the continuation.

Source: Xavier Blanc and Mathieu Lewin, *The crystallization conjecture: a review*, EMS Surv.
Math. Sci. **2** (2015), 255–306, §2.5, equations (26), (29), and (32)–(34),
https://doi.org/10.4171/EMSS/13. -/
public theorem epsteinZeta_threeDim_meromorphicContinuation
    (Λ : Crystallography.BravaisLattice) (hvol : |Λ.basisMatrix.det| = 1) :
    (∀ s : ℂ, 3 < s.re →
      Summable (fun p : {p : EuclideanSpace ℝ (Fin 3) // p ∈ Λ.lattice ∧ p ≠ 0} =>
        (1 / 2 : ℂ) * epsteinTerm ↑p s)) ∧
    ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      (∀ s : ℂ, 3 < s.re → F s = epsteinZetaSeries Λ s) ∧
      AnalyticOnNhd ℂ F {3}ᶜ ∧ meromorphicOrderAt F 3 = -1 ∧
      ∀ G : ℂ → ℂ, MeromorphicOn G Set.univ →
        (∀ s : ℂ, 3 < s.re → G s = epsteinZetaSeries Λ s) →
        AnalyticOnNhd ℂ G {3}ᶜ → Set.EqOn G F {3}ᶜ
    := by
  refine ⟨summable_epsteinTerm Λ, ?_⟩
  suffices h : ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      (∀ s : ℂ, 3 < s.re → F s = epsteinZetaSeries Λ s) ∧
      AnalyticOnNhd ℂ F {3}ᶜ ∧ meromorphicOrderAt F 3 = -1 by
    obtain ⟨F, hFm, hF, hFa, horder⟩ := h
    refine ⟨F, hFm, hF, hFa, horder, ?_⟩
    intro G _ hG hGa
    exact continuation_unique Λ F G hF hG hFa hGa
  exact ⟨contF Λ hvol, meromorphicOn_contF Λ hvol, contF_eq_series Λ hvol,
    analyticOnNhd_contF Λ hvol, meromorphicOrderAt_contF Λ hvol⟩

end MathlibExt.Geometry.EpsteinZetaThreeDimWanted
