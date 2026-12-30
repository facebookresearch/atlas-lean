/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorff
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Crouzeix constant and the Crouzeix–Palencia bound

For a complex square matrix `A` of positive size, let `W(A)` be its numerical range. The Crouzeix
constant `crouzeixConstant` is the infimum of the constants `C` such that
`‖p(A)‖ ≤ C * max_{W(A)} |p|` for all such `A` and all complex polynomials `p`, in the Euclidean
operator norm. This file defines it and proves `CrouzeixPalencia2017UpperBound_holds`: the constant
is at most `1 + √2`.

## Outline of the proof

The bound is proved for a bounded operator `T` on a complex Hilbert space and a compact convex set
`W` which contains its numerical range (`isPolySpectral_of_numericalRange_subset`).

* **Curves.** `W` is surrounded by closed convex curves `σ` of class `C¹`, arbitrarily close to it
  and parametrised by the angle of their outward normal (`NormalCurve`, `exists_normalCurve`).
* **Cauchy's formula.** The Cauchy integral over `σ` of a polynomial `f`, at `T`, is `f(T)`
  (`NormalCurve.cauchy_eval`). Let `g` be the Cauchy transform of `conj f` over `σ`.
* **Positivity.** `f(T) + g(T)⋆` is the integral of `f` against a positive operator-valued kernel
  of total mass `2`, so its norm is at most `2 * max_σ |f|` (`norm_aeval_add_star_cauchy_le`).
* **The transform is bounded.** `|g| ≤ max_σ |f|` inside `σ`
  (`NormalCurve.Inside.norm_cauchy_conj_le`). At a point `z` instead of `T`, the kernel gives an arc
  of `σ` the mass `1 / π` times the angle under which the arc is seen from `z`. When `z` is close to
  `σ(θ₀)`, the curve minus a short arc around `σ(θ₀)` is seen under an angle less than `π`, and this
  gives the bound near `σ`; the maximum principle gives it everywhere inside.
* **Conclusion.** Let `C` be the best constant for the region bounded by `σ`; it is finite by
  Cauchy's formula. With `a = f(T)` and `b = g(T)`, the identity
  `(a⋆ a)² = a⋆ a (a + b⋆)⋆ a - a⋆ (a b a)` and the bound `C` for `a b a = (f g f)(T)`, taken over
  curves parallel to `σ`, give `C² ≤ 2 * C + 1`, so `C ≤ 1 + √2` (`norm_pow_four_le`,
  `isPolySpectral_region`).

This is the argument of Crouzeix and Palencia, with the last step in the short form of T. Ransford
and F. L. Schwenninger, *Remarks on the Crouzeix–Palencia proof*, SIAM J. Matrix Anal. Appl. 39
(2018), 342–345 (not read; unverified).
-/

open scoped ENNReal Matrix.Norms.L2Operator NNReal

namespace MathlibExt.Analysis.CrouzeixConstantWanted

@[expose] public noncomputable section

/-- Complex square matrices of natural dimension `n`. -/
abbrev ComplexSquareMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The source-oriented numerical range `W(A) = {v† A v | ‖v‖ = 1}`.

The canonical continuous-linear-map numerical range uses `inner (A v) v`.
Applying it to the adjoint gives the source's `inner v (A v)` orientation. -/
def matrixNumericalRange {n : ℕ} (A : ComplexSquareMatrix n) : Set ℂ :=
  MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted.numericalRange
    (ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) A))

/-- `M` is the attained maximum of `|p|` on the numerical range of `A`. -/
def IsNumericalRangePolynomialMaximum {n : ℕ}
    (A : ComplexSquareMatrix n) (p : Polynomial ℂ) (M : ℝ≥0) : Prop :=
  (∀ z ∈ matrixNumericalRange A, ‖p.eval z‖ ≤ (M : ℝ)) ∧
    ∃ z ∈ matrixNumericalRange A, ‖p.eval z‖ = (M : ℝ)

/-- A finite nonnegative constant satisfying Crouzeix's inequality in every
positive finite dimension. The matrix norm is the Euclidean operator norm. -/
def IsCrouzeixBound (C : ℝ≥0∞) : Prop :=
  C ≠ ⊤ ∧
    ∀ (n : ℕ), 0 < n →
      ∀ (A : ComplexSquareMatrix n) (p : Polynomial ℂ),
        ∃ M : ℝ≥0,
          IsNumericalRangePolynomialMaximum A p M ∧
            ENNReal.ofReal ‖Polynomial.aeval A p‖ ≤ C * (M : ℝ≥0∞)

/-- The Crouzeix constant, totalized as the infimum of all finite admissible
constants. It is `⊤` if there is no finite admissible constant. -/
def crouzeixConstant : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | IsCrouzeixBound C}

/-- The peer-reviewed historical upper bound of Crouzeix and Palencia (2017). -/
def CrouzeixPalencia2017UpperBound : Prop :=
  crouzeixConstant ≤ ENNReal.ofReal (1 + Real.sqrt 2)

end

open Complex MeasureTheory Set Filter Topology
open Polynomial (aeval)
open scoped Real ComplexConjugate Polynomial

/-! ### Convex curves parametrised by the normal angle -/

/-- A closed convex curve `σ` in the plane, parametrised by the angle `θ` of its outward normal
`e^{iθ}`: the derivative of `σ` is `i e^{iθ} r(θ)`, where `r > 0` is the radius of curvature. -/
private structure NormalCurve where
  /-- The point `σ(θ)` of the curve with outward normal `e^{iθ}`. -/
  pt : ℝ → ℂ
  /-- The radius of curvature `r(θ)` at `σ(θ)`. -/
  rad : ℝ → ℝ
  continuous_rad : Continuous rad
  rad_pos : ∀ θ, 0 < rad θ
  hasDerivAt_pt : ∀ θ : ℝ, HasDerivAt pt (I * exp (θ * I) * rad θ) θ
  periodic_pt : Function.Periodic pt (2 * π)
  periodic_rad : Function.Periodic rad (2 * π)

private theorem exp_neg_mul_exp (θ : ℝ) : exp (-(θ * I)) * exp (θ * I) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private theorem norm_exp_neg_mul_I (θ : ℝ) : ‖exp (-(θ * I))‖ = 1 := by
  simpa using Complex.norm_exp_ofReal_mul_I (-θ)

private theorem periodic_exp_mul_I : Function.Periodic (fun θ : ℝ => exp (θ * I)) (2 * π) :=
  fun θ => by simpa using Complex.exp_mul_I_periodic (θ : ℂ)

private theorem periodic_exp_neg_mul_I :
    Function.Periodic (fun θ : ℝ => exp (-(θ * I))) (2 * π) := fun θ => by
  simp only [Complex.exp_neg, periodic_exp_mul_I θ]

private theorem hasDerivAt_exp_mul_I (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => exp (θ * I)) (exp (θ * I) * I) θ := by
  have h : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) I θ := by
    simpa using (hasDerivAt_id θ).ofReal_comp.mul_const I
  exact h.cexp

private theorem NormalCurve.continuous_pt (γ : NormalCurve) : Continuous γ.pt :=
  continuous_iff_continuousAt.2 fun θ => (γ.hasDerivAt_pt θ).continuousAt

section Gap

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]

namespace NormalCurve

/-- The element `e^{-iθ} (σ(θ) - a)` of a Banach algebra: the position of `σ(θ)` seen from `a`,
rotated so that the outward normal of the curve points to `1`. -/
private noncomputable def gap (γ : NormalCurve) (a : B) (θ : ℝ) : B :=
  exp (-(θ * I)) • (algebraMap ℂ B (γ.pt θ) - a)

variable (γ : NormalCurve) (a : B) (θ : ℝ)

private theorem hasDerivAt_gap :
    HasDerivAt (γ.gap a) (-(I • γ.gap a θ) + (I * γ.rad θ) • (1 : B)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => exp (-(θ * I))) (exp (-(θ * I)) * -I) θ := by
    have h : HasDerivAt (fun θ : ℝ => -((θ : ℂ) * I)) (-I) θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const I).fun_neg
    exact h.cexp
  have h2 : HasDerivAt (fun θ : ℝ => algebraMap ℂ B (γ.pt θ) - a)
      ((I * exp (θ * I) * γ.rad θ) • (1 : B)) θ := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      ((γ.hasDerivAt_pt θ).smul_const (1 : B)).sub_const a
  refine (h1.smul h2).congr_deriv ?_
  rw [smul_smul, gap, smul_smul, add_comm, ← neg_smul]
  congr 2
  · ring
  · linear_combination (I * γ.rad θ) * exp_neg_mul_exp θ

private theorem continuous_gap : Continuous (γ.gap a) :=
  continuous_iff_continuousAt.2 fun θ => (γ.hasDerivAt_gap a θ).continuousAt

private theorem periodic_gap : Function.Periodic (γ.gap a) (2 * π) := fun θ => by
  simp only [gap, γ.periodic_pt θ, periodic_exp_neg_mul_I θ]

private theorem map_gap (ψ : B →ₐ[ℂ] A) : ψ (γ.gap a θ) = γ.gap (ψ a) θ := by
  simp [gap]

end NormalCurve

end Gap

/-! ### The open cone spanned by the unit ball around `1` -/

section Cone

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]
  {N : B}

/-- `N = s (1 - x)` for some `s > 0` and `‖x‖ < 1`. In a Banach algebra this makes `N` invertible.
Unlike invertibility, it is the same condition in a closed subalgebra containing `N` as in the whole
algebra, and it passes to the segment from `1` to `N`. -/
private def InCone (N : B) : Prop := ∃ s : ℝ, 0 < s ∧ ‖algebraMap ℂ B s - N‖ < s

private theorem InCone.isUnit [CompleteSpace B] (h : InCone N) : IsUnit N := by
  obtain ⟨s, hs, h⟩ := h
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 : ‖(s : ℂ)⁻¹ • (algebraMap ℂ B s - N)‖ < 1 := by
    rwa [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hs.le, inv_mul_lt_one₀ hs]
  have h2 : N = Units.mk0 (s : ℂ) hs' • (1 - (s : ℂ)⁻¹ • (algebraMap ℂ B s - N)) := by
    rw [Units.smul_mk0, smul_sub, smul_inv_smul₀ hs', ← Algebra.algebraMap_eq_smul_one,
      sub_sub_cancel]
  rw [h2]
  exact (isUnit_one_sub_of_norm_lt_one h1).smul _

/-- The cone contains the segment from `1` to each of its points. -/
private theorem InCone.segment (h : InCone N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    InCone (1 + (t : ℂ) • (N - 1)) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨t * s + (1 - t), by nlinarith [ht.1, ht.2, mul_nonneg ht.1 hs.le], ?_⟩
  have h1 : algebraMap ℂ B ((t * s + (1 - t) : ℝ) : ℂ) - (1 + (t : ℂ) • (N - 1))
      = (t : ℂ) • (algebraMap ℂ B s - N) := by
    simp only [Algebra.algebraMap_eq_smul_one]
    push_cast
    module
  rw [h1, norm_smul, norm_real, Real.norm_of_nonneg ht.1]
  rcases ht.1.eq_or_lt with rfl | h0
  · simp
  · nlinarith [mul_lt_mul_of_pos_left h h0, ht.2]

private theorem norm_algebraMap_add_sub_lt (h1 : ‖(1 : B)‖ ≤ 1) {s t : ℝ} (ht : 0 ≤ t)
    (h : ‖algebraMap ℂ B s - N‖ < s) : ‖algebraMap ℂ B ((s + t : ℝ) : ℂ) - N‖ < s + t := by
  rw [ofReal_add, map_add, add_sub_right_comm]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h ?_)
  rw [norm_algebraMap, norm_real, Real.norm_of_nonneg ht]
  exact mul_le_of_le_one_right ht h1

private theorem InCone.prodMk {N' : A} (h : InCone N) (h' : InCone N') (h1 : ‖(1 : B)‖ ≤ 1)
    (h1' : ‖(1 : A)‖ ≤ 1) : InCone (N, N') := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨s', hs', h'⟩ := h'
  refine ⟨s + s', by positivity, max_lt (norm_algebraMap_add_sub_lt h1 hs'.le h) ?_⟩
  rw [add_comm]
  exact norm_algebraMap_add_sub_lt h1' hs.le h'

/-- A continuous function with positive real part on a compact space lies in the cone. -/
private theorem inCone_continuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {N : C(K, ℂ)} (h : ∀ z, 0 < (N z).re) : InCone N := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨1, one_pos, (ContinuousMap.norm_lt_iff _ one_pos).2 fun x => hK.elim x⟩
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_re.comp N.continuous).continuousOn
  have hm : 0 < (N z₀).re := h z₀
  refine ⟨‖N‖ ^ 2 / (N z₀).re + 1, by positivity,
    (ContinuousMap.norm_lt_iff _ (by positivity)).2 fun z => ?_⟩
  have h1 : (N z₀).re ≤ (N z).re := hz₀ (mem_univ z)
  have h2 : ‖N z‖ ^ 2 ≤ ‖N‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (N.norm_coe_le_norm z) 2
  have h3 : ‖N‖ ^ 2 / (N z₀).re * (N z₀).re = ‖N‖ ^ 2 := div_mul_cancel₀ _ hm.ne'
  have h4 : 0 ≤ ‖N‖ ^ 2 / (N z₀).re := by positivity
  generalize ‖N‖ ^ 2 / (N z₀).re = s at h3 h4
  change ‖((s + 1 : ℝ) : ℂ) - N z‖ < s + 1
  rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), ← normSq_eq_norm_sq, normSq_sub, normSq_ofReal,
    re_ofReal_mul, conj_re, normSq_eq_norm_sq]
  nlinarith

private theorem inCone_of_re_pos {w : ℂ} (hw : 0 < w.re) : InCone w := by
  obtain ⟨s, hs, h⟩ := inCone_continuousMap (K := Unit) (N := .const _ w) fun _ => hw
  exact ⟨s, hs, (ContinuousMap.norm_lt_iff _ hs).1 h ()⟩

/-- A coercive operator on an inner product space lies in the cone. -/
private theorem inCone_of_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : E →L[ℂ] E} {δ : ℝ} (hδ : 0 < δ) (h : ∀ x, δ * ‖x‖ ^ 2 ≤ (inner ℂ x (N x)).re) :
    InCone N := by
  have h1 : (‖N‖ ^ 2 / δ + 1) * δ = ‖N‖ ^ 2 + δ := by
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]
  have hs : 0 < ‖N‖ ^ 2 / δ + 1 := by positivity
  generalize ‖N‖ ^ 2 / δ + 1 = s at h1 hs
  refine ⟨s, hs, (ContinuousLinearMap.opNorm_le_bound _
    (Real.sqrt_nonneg (s ^ 2 - 2 * (s * δ) + ‖N‖ ^ 2)) fun x => ?_).trans_lt
      ((Real.sqrt_lt' hs).2 (by nlinarith [sq_nonneg ‖N‖]))⟩
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul' _ (sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have h2 : (algebraMap ℂ (E →L[ℂ] E) s - N) x = (s : ℂ) • x - N x := by
    simp [Algebra.algebraMap_eq_smul_one]
  have h3 : RCLike.re ((s : ℂ) * inner ℂ x (N x)) = s * (inner ℂ x (N x)).re := re_ofReal_mul _ _
  have h4 : ‖N x‖ ^ 2 ≤ ‖N‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (N.le_opNorm x) 2
  rw [h2, @norm_sub_sq ℂ, inner_smul_left, conj_ofReal, h3, norm_smul, norm_real,
    Real.norm_of_nonneg hs.le]
  nlinarith [mul_le_mul_of_nonneg_left (h x) hs.le]

end Cone

/-! ### Cauchy's formula over a convex curve -/

section Cauchy

private theorem two_pi_ne_zero' : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

namespace NormalCurve

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] (γ : NormalCurve) {a : B}

/-- The Cauchy transform `(2πi)⁻¹ ∫ φ (σ - a)⁻¹ dσ` over the curve of a function `φ` of the normal
angle, at an element `a` of a Banach algebra. -/
private noncomputable def cauchy (φ : ℝ → ℂ) (a : B) : B :=
  (2 * π : ℂ)⁻¹ • ∫ θ in 0..2 * π, (φ θ * γ.rad θ) • Ring.inverse (γ.gap a θ)

private theorem continuous_inverse_gap (ha : ∀ θ, InCone (γ.gap a θ)) :
    Continuous fun θ => Ring.inverse (γ.gap a θ) := by
  refine continuous_iff_continuousAt.2 fun θ => ?_
  refine ContinuousAt.comp (g := Ring.inverse) ?_ (γ.continuous_gap a).continuousAt
  obtain ⟨u, hu⟩ := (ha θ).isUnit
  rw [← hu]
  exact NormedRing.inverse_continuousAt u

private theorem map_cauchy (ψ : B →ₐ[ℂ] A) (hψ : Continuous ψ) (ha : ∀ θ, InCone (γ.gap a θ))
    {φ : ℝ → ℂ} (hφ : Continuous φ) : ψ (γ.cauchy φ a) = γ.cauchy φ (ψ a) := by
  have hr := γ.continuous_rad
  have hc := γ.continuous_inverse_gap ha
  have h := (⟨ψ.toLinearMap, hψ⟩ : B →L[ℂ] A).intervalIntegral_comp_comm (μ := volume)
    (a := 0) (b := 2 * π) (f := fun θ => (φ θ * γ.rad θ) • Ring.inverse (γ.gap a θ))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [cauchy, map_smul, cauchy]
  refine congrArg _ (h.symm.trans (intervalIntegral.integral_congr fun θ _ => ?_))
  change ψ ((φ θ * γ.rad θ) • Ring.inverse (γ.gap a θ)) = _
  rw [map_smul, (ha θ).isUnit.map_ringInverse, map_gap]

end NormalCurve

variable {S : Type*} [NormedCommRing S] [NormedAlgebra ℂ S] [CompleteSpace S]

private theorem hasDerivAt_inverse {f : ℝ → S} {f' : S} {t : ℝ} (hf : HasDerivAt f f' t)
    (hu : IsUnit (f t)) :
    HasDerivAt (fun t => Ring.inverse (f t)) (-(Ring.inverse (f t) ^ 2 * f')) t := by
  obtain ⟨u, hu⟩ := hu
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h1
  refine (h1.comp_hasDerivAt t hf).congr_deriv ?_
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, ← hu, Ring.inverse_unit]
  ring

/-- The logarithmic derivative of a closed curve of units which contracts linearly to `1` through
units has integral zero. -/
private theorem integral_deriv_mul_inverse_eq_zero {N N' : ℝ → S} {T : ℝ} (hT : 0 ≤ T)
    (hN : ∀ θ, HasDerivAt N (N' θ) θ) (hN' : Continuous N') (hper : N T = N 0)
    (hu : ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + (t : ℂ) • (N θ - 1))) :
    ∫ θ in 0..T, N' θ * Ring.inverse (N θ) = 0 := by
  have hNc : Continuous N := continuous_iff_continuousAt.2 fun θ => (hN θ).continuousAt
  -- `F θ t` is a derivative both in `t` and in `θ`
  let F : ℝ → ℝ → S := fun θ t => N' θ * Ring.inverse (1 + (t : ℂ) • (N θ - 1)) ^ 2
  have hFc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 T ×ˢ Icc 0 1) := by
    rintro ⟨θ, t⟩ ⟨-, ht⟩
    have h1 : ContinuousAt
        (fun p : ℝ × ℝ => Ring.inverse (1 + (p.2 : ℂ) • (N p.1 - 1))) (θ, t) := by
      refine ContinuousAt.comp (g := Ring.inverse)
        (f := fun p : ℝ × ℝ => 1 + (p.2 : ℂ) • (N p.1 - 1)) ?_ (by fun_prop)
      obtain ⟨u, hu⟩ := hu θ t ht
      change ContinuousAt Ring.inverse (1 + (t : ℂ) • (N θ - 1))
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact ((hN'.comp continuous_fst).continuousAt.mul (h1.pow 2)).continuousWithinAt
  have hinv : ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, Ring.inverse (1 + algebraMap ℂ S t * (N θ - 1))
      * (1 + algebraMap ℂ S t * (N θ - 1)) = 1 := fun θ t ht => by
    simpa only [Algebra.smul_def] using Ring.inverse_mul_cancel _ (hu θ t ht)
  have h1 : ∀ θ ∈ Icc 0 T, ∫ t in (0 : ℝ)..1, F θ t = N' θ * Ring.inverse (N θ) := by
    intro θ hθ
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun t : ℝ => N' θ * ((t : ℂ) • Ring.inverse (1 + (t : ℂ) • (N θ - 1)))) (F θ t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      refine ((hid.smul (hasDerivAt_inverse ((hid.smul_const (N θ - 1)).const_add (1 : S))
        (hu θ t ht))).const_mul (N' θ)).congr_deriv ?_
      simp only [F, Algebra.smul_def, map_one, one_mul]
      linear_combination
        (-(N' θ) * Ring.inverse (1 + algebraMap ℂ S t * (N θ - 1))) * hinv θ t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hFc.comp (by fun_prop : Continuous fun t : ℝ => (θ, t)).continuousOn
        fun t ht => ⟨hθ, ht⟩).intervalIntegrable_of_Icc zero_le_one)]
    simp
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ θ in 0..T, F θ t = 0 := by
    intro t ht
    have hd : ∀ θ ∈ uIcc 0 T, HasDerivAt
        (fun θ : ℝ => (N θ - 1) * Ring.inverse (1 + (t : ℂ) • (N θ - 1))) (F θ t) θ := by
      intro θ _
      refine (((hN θ).sub_const 1).mul (hasDerivAt_inverse
        ((((hN θ).sub_const 1).fun_const_smul (t : ℂ)).const_add (1 : S))
        (hu θ t ht))).congr_deriv ?_
      simp only [F, Algebra.smul_def]
      linear_combination
        (-(N' θ) * Ring.inverse (1 + algebraMap ℂ S t * (N θ - 1))) * hinv θ t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hFc.comp (by fun_prop : Continuous fun θ : ℝ => (θ, t)).continuousOn
        fun θ hθ => ⟨hθ, ht⟩).intervalIntegrable_of_Icc hT), hper, sub_self]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact (hFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  calc ∫ θ in 0..T, N' θ * Ring.inverse (N θ)
      = ∫ θ in 0..T, ∫ t in (0 : ℝ)..1, F θ t :=
        intervalIntegral.integral_congr fun θ hθ => (h1 θ (by rwa [uIcc_of_le hT] at hθ)).symm
    _ = ∫ t in (0 : ℝ)..1, ∫ θ in 0..T, F θ t := by
        simp only [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le zero_le_one]
        exact integral_integral_swap hint
    _ = ∫ t in (0 : ℝ)..1, (0 : S) :=
        intervalIntegral.integral_congr fun t ht => h2 t (by rwa [uIcc_of_le zero_le_one] at ht)
    _ = 0 := by simp

namespace NormalCurve

variable (γ : NormalCurve)

/-- **Cauchy's formula** for the constant polynomial `1`. -/
private theorem integral_rad_smul_inverse_gap {a : S} (ha : ∀ θ, InCone (γ.gap a θ)) :
    ∫ θ in 0..2 * π, (γ.rad θ : ℂ) • Ring.inverse (γ.gap a θ) = (2 * π : ℂ) • 1 := by
  have hc := γ.continuous_inverse_gap ha
  have hr := γ.continuous_rad
  have hgap := γ.continuous_gap a
  have h0 := integral_deriv_mul_inverse_eq_zero (N := γ.gap a)
    (N' := fun θ => -(I • γ.gap a θ) + (I * γ.rad θ) • (1 : S)) (T := 2 * π) (by positivity)
    (γ.hasDerivAt_gap a) (by fun_prop) (by simpa using γ.periodic_gap a 0)
    fun θ t ht => ((ha θ).segment ht).isUnit
  have h1 : ∀ θ, (-(I • γ.gap a θ) + (I * γ.rad θ) • (1 : S)) * Ring.inverse (γ.gap a θ)
      = I • ((γ.rad θ : ℂ) • Ring.inverse (γ.gap a θ)) - I • (1 : S) := by
    intro θ
    simp only [Algebra.smul_def, map_mul]
    linear_combination (-(algebraMap ℂ S I)) * Ring.mul_inverse_cancel _ (ha θ).isUnit
  have hint : IntervalIntegrable (fun θ => I • ((γ.rad θ : ℂ) • Ring.inverse (γ.gap a θ)))
      volume 0 (2 * π) := (by fun_prop : Continuous _).intervalIntegrable _ _
  simp only [h1] at h0
  rw [intervalIntegral.integral_sub hint (by simp), intervalIntegral.integral_smul,
    intervalIntegral.integral_const, sub_zero, sub_eq_zero, smul_comm] at h0
  rw [smul_right_injective S I_ne_zero h0, ← Complex.coe_smul]
  simp

private theorem integral_pt_pow (n : ℕ) :
    ∫ θ in 0..2 * π, γ.pt θ ^ n * (exp (θ * I) * γ.rad θ) = 0 := by
  have hr := γ.continuous_rad
  have hp := γ.continuous_pt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (f := fun θ => γ.pt θ ^ (n + 1))
    (f' := fun θ => ((n + 1 : ℕ) * I) * (γ.pt θ ^ n * (exp (θ * I) * γ.rad θ)))
    (fun θ _ => ((γ.hasDerivAt_pt θ).fun_pow (n + 1)).congr_deriv (by
      simp only [Nat.add_sub_cancel]; ring))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have h2 : γ.pt (2 * π) = γ.pt 0 := by simpa using γ.periodic_pt 0
  rw [intervalIntegral.integral_const_mul, h2, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by exact_mod_cast n.succ_ne_zero) I_ne_zero)

/-- **Cauchy's formula** for a polynomial of an element of a commutative Banach algebra. -/
private theorem cauchy_eval_comm {a : S} (ha : ∀ θ, InCone (γ.gap a θ)) (f : ℂ[X]) :
    γ.cauchy (fun θ => f.eval (γ.pt θ)) a = aeval a f := by
  have hc := γ.continuous_inverse_gap ha
  have hr := γ.continuous_rad
  have hp := γ.continuous_pt
  have hpow : ∀ n : ℕ, ∫ θ in 0..2 * π, (γ.pt θ ^ n * γ.rad θ) • Ring.inverse (γ.gap a θ)
      = (2 * π : ℂ) • a ^ n := by
    intro n
    induction n with
    | zero => simpa using γ.integral_rad_smul_inverse_gap ha
    | succ n ih =>
      have h1 : ∀ θ, (γ.pt θ ^ (n + 1) * γ.rad θ) • Ring.inverse (γ.gap a θ)
          = (γ.pt θ ^ n * (exp (θ * I) * γ.rad θ)) • (1 : S)
            + a * ((γ.pt θ ^ n * γ.rad θ) • Ring.inverse (γ.gap a θ)) := by
        intro θ
        have h2 := Ring.mul_inverse_cancel _ (ha θ).isUnit
        have h3 := congrArg (algebraMap ℂ S) (exp_neg_mul_exp θ)
        nth_rw 1 [gap] at h2
        simp only [Algebra.smul_def, map_mul, map_pow, map_one] at h2 h3 ⊢
        linear_combination (algebraMap ℂ S (γ.pt θ) ^ n * algebraMap ℂ S (γ.rad θ)) *
          (algebraMap ℂ S (exp (θ * I)) * h2 -
            (algebraMap ℂ S (γ.pt θ) - a) * Ring.inverse (γ.gap a θ) * h3)
      have h4 := (ContinuousLinearMap.mul ℂ S a).intervalIntegral_comp_comm (μ := volume)
        (a := 0) (b := 2 * π) (f := fun θ => (γ.pt θ ^ n * γ.rad θ) • Ring.inverse (γ.gap a θ))
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      simp only [ContinuousLinearMap.mul_apply'] at h4
      simp only [h1]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_smul_const,
        γ.integral_pt_pow, zero_smul, zero_add, h4, ih, pow_succ', mul_smul_comm]
  rw [cauchy, inv_smul_eq_iff₀ two_pi_ne_zero']
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul, add_smul, map_add, smul_add]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), hp, hq]
  | monomial n c =>
    simp only [Polynomial.eval_monomial, mul_assoc, mul_smul c, Polynomial.aeval_monomial]
    rw [intervalIntegral.integral_smul, hpow, smul_comm, Algebra.smul_def c]

end NormalCurve

/-- The closed subalgebra generated by one element is a commutative Banach algebra. -/
private noncomputable abbrev elementalNormedCommRing {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (a : B) : NormedCommRing (Algebra.elemental ℂ a) :=
  { (inferInstance : NormedRing (Algebra.elemental ℂ a)) with
    mul_comm := fun x y => Std.Commutative.comm x y }

/-- The generator of `Algebra.elemental ℂ a`. -/
private abbrev gen {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (a : B) : Algebra.elemental ℂ a :=
  ⟨a, Algebra.elemental.self_mem ℂ a⟩

private theorem InCone.gen {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {γ : NormalCurve} {a : B}
    {θ : ℝ} (ha : InCone (γ.gap a θ)) : InCone (γ.gap (gen a) θ) := by
  obtain ⟨s, hs, h⟩ := ha
  exact ⟨s, hs, h⟩

/-- **Cauchy's formula** for a polynomial of an element of a Banach algebra. -/
private theorem NormalCurve.cauchy_eval {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (γ : NormalCurve) {a : B} (ha : ∀ θ, InCone (γ.gap a θ)) (f : ℂ[X]) :
    γ.cauchy (fun θ => f.eval (γ.pt θ)) a = aeval a f := by
  let := elementalNormedCommRing a
  have h1 := γ.cauchy_eval_comm (a := gen a) (fun θ => (ha θ).gen) f
  have h2 := γ.map_cauchy (Algebra.elemental ℂ a).val continuous_subtype_val
    (fun θ => (ha θ).gen) (f.continuous.comp γ.continuous_pt)
  exact h2.symm.trans ((congrArg _ h1).trans (Polynomial.aeval_algHom_apply _ _ f).symm)

end Cauchy

/-! ### The region bounded by a convex curve -/

namespace NormalCurve

variable (γ : NormalCurve) {z : ℂ}

/-- The closed convex region bounded by the curve. -/
private def region : Set ℂ := {z | ∀ θ, 0 ≤ (γ.gap z θ).re}

/-- `z` lies strictly inside the curve. -/
private def Inside (z : ℂ) : Prop := ∀ θ, 0 < (γ.gap z θ).re

private theorem gap_apply (z : ℂ) (θ : ℝ) : γ.gap z θ = exp (-(θ * I)) * (γ.pt θ - z) := by
  simp [gap]

private theorem re_gap_sub_le (z w : ℂ) (θ : ℝ) :
    (γ.gap z θ).re - ‖w - z‖ ≤ (γ.gap w θ).re := by
  have h : γ.gap z θ - γ.gap w θ = exp (-(θ * I)) * (w - z) := by rw [gap_apply, gap_apply]; ring
  have h1 := re_le_norm (γ.gap z θ - γ.gap w θ)
  rw [sub_re, h, norm_mul, norm_exp_neg_mul_I, one_mul] at h1
  linarith

/-- Every point of the curve other than `σ(θ₀)` lies strictly on the inner side of the tangent at
`σ(θ₀)`. -/
private theorem re_gap_pt_pos {θ₀ θ : ℝ} (h : θ ∈ Ioo θ₀ (θ₀ + 2 * π)) :
    0 < (γ.gap (γ.pt θ) θ₀).re := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => (γ.gap (γ.pt t) θ₀).re)
      (γ.rad t * Real.sin (t - θ₀)) t := by
    intro t
    simp only [gap_apply]
    refine (reCLM.hasFDerivAt.comp_hasDerivAt t
      (((γ.hasDerivAt_pt t).const_sub (γ.pt θ₀)).const_mul (exp (-(θ₀ * I))))).congr_deriv ?_
    have h3 : exp (-(θ₀ * I)) * -(I * exp (t * I) * γ.rad t)
        = (γ.rad t : ℂ) * -(I * exp ((t - θ₀ : ℝ) * I)) := by
      rw [show ((t - θ₀ : ℝ) : ℂ) * I = -(θ₀ * I) + t * I by push_cast; ring, Complex.exp_add]
      ring
    rw [h3, reCLM_apply, re_ofReal_mul, neg_re, I_mul_re, exp_ofReal_mul_I_im, neg_neg]
  have hc : Continuous fun t => (γ.gap (γ.pt t) θ₀).re :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have h0 : (γ.gap (γ.pt θ₀) θ₀).re = 0 := by simp [gap_apply]
  rcases le_or_gt θ (θ₀ + π) with hθ | hθ
  · have hm : StrictMonoOn (fun t => (γ.gap (γ.pt t) θ₀).re) (Icc θ₀ (θ₀ + π)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      exact mul_pos (γ.rad_pos t)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
    simpa only [h0] using hm (left_mem_Icc.2 (by linarith [Real.pi_pos])) ⟨h.1.le, hθ⟩ h.1
  · have hm : StrictAntiOn (fun t => (γ.gap (γ.pt t) θ₀).re) (Icc (θ₀ + π) (θ₀ + 2 * π)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      have h1 := Real.sin_pos_of_pos_of_lt_pi (x := t - θ₀ - π) (by linarith [ht.1])
        (by linarith [ht.2])
      rw [Real.sin_sub_pi] at h1
      rw [(hd t).deriv]
      exact mul_neg_of_pos_of_neg (γ.rad_pos t) (by linarith)
    have h1 := hm ⟨hθ.le, h.2.le⟩ (right_mem_Icc.2 (by linarith [Real.pi_pos])) h.2
    simpa only [γ.periodic_pt θ₀, h0] using h1

private theorem pt_mem_region (θ : ℝ) : γ.pt θ ∈ γ.region := fun θ₀ => by
  obtain ⟨θ', h, he⟩ := γ.periodic_pt.exists_mem_Ico (by positivity) θ θ₀
  rw [he]
  rcases h.1.eq_or_lt with rfl | h1
  · simp [gap_apply]
  · exact (γ.re_gap_pt_pos ⟨h1, h.2⟩).le

/-- A point of the region on a tangent of the curve is the point of tangency. -/
private theorem eq_pt_of_re_gap_eq_zero {θ₀ : ℝ} (hz : z ∈ γ.region)
    (h0 : (γ.gap z θ₀).re = 0) : z = γ.pt θ₀ := by
  have hd : HasDerivAt (fun θ => (γ.gap z θ).re) (γ.gap z θ₀).im θ₀ := by
    refine (reCLM.hasFDerivAt.comp_hasDerivAt θ₀ (γ.hasDerivAt_gap z θ₀)).congr_deriv ?_
    simp
  have hmin : IsLocalMin (fun θ => (γ.gap z θ).re) θ₀ :=
    Eventually.of_forall fun θ => by simpa only [h0] using hz θ
  have h1 : γ.gap z θ₀ = 0 := Complex.ext h0 (hmin.hasDerivAt_eq_zero hd)
  rw [gap_apply, mul_eq_zero, sub_eq_zero] at h1
  exact (h1.resolve_left (exp_ne_zero _)).symm

private theorem isClosed_region : IsClosed γ.region := by
  simp only [region, ofPred_forall, gap_apply]
  exact isClosed_iInter fun θ => isClosed_le continuous_const (by fun_prop)

private theorem isCompact_region : IsCompact γ.region := by
  refine Metric.isCompact_of_isClosed_isBounded γ.isClosed_region ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
    γ.continuous_pt.continuousOn
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  refine le_trans ?_ (hC (arg w) ⟨(neg_pi_lt_arg w).le, arg_le_pi w⟩)
  have h1 := hw (arg w)
  have h2 : exp (-(arg w * I)) * w = ‖w‖ := by
    nth_rw 2 [← norm_mul_exp_arg_mul_I w]
    rw [mul_left_comm, exp_neg_mul_exp, mul_one]
  rw [gap_apply, mul_sub, h2, sub_re, ofReal_re, sub_nonneg] at h1
  refine h1.trans ((re_le_norm _).trans_eq ?_)
  rw [norm_mul, norm_exp_neg_mul_I, one_mul]

variable {γ}

private theorem Inside.gap_ne_zero (hz : γ.Inside z) (θ : ℝ) : γ.gap z θ ≠ 0 := fun h => by
  simpa [h] using hz θ

private theorem Inside.continuous_inv_gap (hz : γ.Inside z) : Continuous fun θ => (γ.gap z θ)⁻¹ :=
  (γ.continuous_gap z).inv₀ hz.gap_ne_zero

private theorem Inside.exists_le_re_gap (hz : γ.Inside z) :
    ∃ m > 0, ∀ θ, m ≤ (γ.gap z θ).re := by
  obtain ⟨θm, -, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + 2 * π)).exists_isMinOn
    (nonempty_Icc.2 (by linarith [Real.pi_pos]))
    (continuous_re.comp (γ.continuous_gap z)).continuousOn
  refine ⟨_, hz θm, fun θ => ?_⟩
  obtain ⟨θ', h, he⟩ := (γ.periodic_gap z).exists_mem_Ico (by positivity) θ 0
  rw [he]
  exact hm (Ico_subset_Icc_self h)

private theorem isOpen_inside (γ : NormalCurve) : IsOpen {z | γ.Inside z} := by
  refine Metric.isOpen_iff.2 fun z hz => ?_
  obtain ⟨m, hm, h⟩ := Inside.exists_le_re_gap hz
  refine ⟨m, hm, fun w hw θ => ?_⟩
  rw [mem_ball_iff_norm] at hw
  linarith [h θ, γ.re_gap_sub_le z w θ]

/-! ### The double-layer kernel -/

private theorem cauchy_apply (γ : NormalCurve) (φ : ℝ → ℂ) (z : ℂ) : γ.cauchy φ z
    = (2 * π : ℂ)⁻¹ * ∫ θ in 0..2 * π, φ θ * γ.rad θ * (γ.gap z θ)⁻¹ := by
  simp [cauchy]

private theorem Inside.cauchy_eval (hz : γ.Inside z) (f : ℂ[X]) :
    γ.cauchy (fun θ => f.eval (γ.pt θ)) z = f.eval z := by
  rw [γ.cauchy_eval fun θ => inCone_of_re_pos (hz θ), Polynomial.coe_aeval_eq_eval]

variable (γ) in
/-- The derivative in `θ` of the argument of `σ(θ) - z`: the density of the angle under which the
curve is seen from `z`. -/
private noncomputable def kernel (z : ℂ) (θ : ℝ) : ℝ := γ.rad θ * ((γ.gap z θ)⁻¹).re

private theorem Inside.kernel_pos (hz : γ.Inside z) (θ : ℝ) : 0 < γ.kernel z θ := by
  rw [kernel, inv_re]
  exact mul_pos (γ.rad_pos θ) (div_pos (hz θ) (normSq_pos.2 (hz.gap_ne_zero θ)))

private theorem Inside.continuous_kernel (hz : γ.Inside z) : Continuous (γ.kernel z) :=
  γ.continuous_rad.mul (continuous_re.comp hz.continuous_inv_gap)

private theorem periodic_kernel : Function.Periodic (γ.kernel z) (2 * π) := fun θ => by
  rw [kernel, kernel, γ.periodic_rad θ, γ.periodic_gap z θ]

/-- The Cauchy transform of `conj f` plus the conjugate of `f` is the integral of `conj f` against
the positive kernel. -/
private theorem Inside.pi_mul_cauchy_conj_add (hz : γ.Inside z) (f : ℂ[X]) :
    (π : ℂ) * (γ.cauchy (fun θ => conj (f.eval (γ.pt θ))) z + conj (f.eval z))
      = ∫ θ in 0..2 * π, conj (f.eval (γ.pt θ)) * γ.kernel z θ := by
  have hc := hz.continuous_inv_gap
  have hr := γ.continuous_rad
  have hf : Continuous fun θ => f.eval (γ.pt θ) := f.continuous.comp γ.continuous_pt
  have hf' : Continuous fun θ => conj (f.eval (γ.pt θ)) := continuous_conj.comp hf
  have hc' : Continuous fun θ => conj ((γ.gap z θ)⁻¹) := continuous_conj.comp hc
  have h1 := conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    (a := 0) (b := 2 * π) (f := fun θ => f.eval (γ.pt θ) * γ.rad θ * (γ.gap z θ)⁻¹)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have h2 : conj ((2 * π : ℂ)⁻¹) = (2 * π : ℂ)⁻¹ := by
    rw [show (2 * π : ℂ)⁻¹ = ((2 * π)⁻¹ : ℝ) by push_cast; rfl, conj_ofReal]
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply] at h1
  rw [← hz.cauchy_eval f, cauchy_apply, cauchy_apply, map_mul, h2, ← h1, ← mul_add,
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by simp only [map_mul]; fun_prop : Continuous _).intervalIntegrable _ _), ← mul_assoc,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h3 := Complex.add_conj ((γ.gap z θ)⁻¹)
  have h4 : (π : ℂ) * (2 * π : ℂ)⁻¹ = 1 / 2 := by
    have : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp
  simp only [map_mul, conj_ofReal, kernel, ofReal_mul, ofReal_ofNat, h4] at h3 ⊢
  linear_combination conj (f.eval (γ.pt θ)) * γ.rad θ / 2 * h3

private theorem Inside.integral_kernel (hz : γ.Inside z) :
    ∫ θ in 0..2 * π, γ.kernel z θ = 2 * π := by
  have h := hz.pi_mul_cauchy_conj_add 1
  have h1 := hz.cauchy_eval 1
  simp only [Polynomial.eval_one, map_one, one_mul] at h h1
  rw [h1, intervalIntegral.integral_ofReal] at h
  exact_mod_cast (by linear_combination -h : ((∫ θ in 0..2 * π, γ.kernel z θ : ℝ) : ℂ) = 2 * π)

/-- An arc of the curve strictly on one side of a line through `z` is seen from `z` under an angle
less than `π`. -/
private theorem Inside.integral_kernel_lt_pi (hz : γ.Inside z) {θ₁ θ₂ : ℝ} {c : ℂ}
    (hc : ∀ θ ∈ uIcc θ₁ θ₂, 0 < (c * (z - γ.pt θ)).re) :
    ∫ θ in θ₁..θ₂, γ.kernel z θ < π := by
  have hcont := hz.continuous_inv_gap
  have hr := γ.continuous_rad
  have hd : ∀ θ ∈ uIcc θ₁ θ₂, HasDerivAt (fun θ => log (c * (z - γ.pt θ)))
      (I * (γ.rad θ * (γ.gap z θ)⁻¹)) θ := by
    intro θ hθ
    refine ((((γ.hasDerivAt_pt θ).const_sub z).const_mul c).clog_real
      (Or.inl (hc θ hθ))).congr_deriv ?_
    have h2 : c ≠ 0 := by rintro rfl; simpa using hc θ hθ
    have h3 : z - γ.pt θ ≠ 0 := by intro h; simpa [h] using hc θ hθ
    have h4 : (γ.pt θ - z)⁻¹ * (γ.pt θ - z) = 1 :=
      inv_mul_cancel₀ (by rwa [← neg_sub, neg_ne_zero])
    rw [gap_apply, div_eq_iff (mul_ne_zero h2 h3), mul_inv, ← Complex.exp_neg, neg_neg]
    linear_combination (I * γ.rad θ * exp (θ * I) * c) * h4
  have hcI : Continuous fun θ => I * (γ.rad θ * (γ.gap z θ)⁻¹) := by fun_prop
  have h1 := imCLM.intervalIntegral_comp_comm (μ := volume) (hcI.intervalIntegrable θ₁ θ₂)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcI.intervalIntegrable _ _)] at h1
  simp only [imCLM_apply, I_mul_im, re_ofReal_mul, sub_im, log_im] at h1
  have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (hc θ₁ left_mem_uIcc)))
  have h3 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (hc θ₂ right_mem_uIcc)))
  simp only [kernel]
  linarith [h2.1, h3.2]

/-! ### The Cauchy transform of the conjugate of a polynomial -/

/-- Inside the curve and near one of its points, the Cauchy transform of `conj f` is at most the
maximum of `|f|` on the curve, up to an arbitrarily small error: the kernel has mass at most `π` far
from this point, out of a total mass of `2π`. -/
private theorem exists_norm_cauchy_conj_le (γ : NormalCurve) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ θ, ‖f.eval (γ.pt θ)‖ ≤ M) {η : ℝ} (hη : 0 < η) (θ₀ : ℝ) :
    ∃ ρ > 0, ∀ z, γ.Inside z → ‖z - γ.pt θ₀‖ < ρ →
      ‖γ.cauchy (fun θ => conj (f.eval (γ.pt θ))) z‖ ≤ M + 3 * η := by
  have hπ := Real.pi_pos
  have hf : Continuous fun θ => f.eval (γ.pt θ) := f.continuous.comp γ.continuous_pt
  have hf' : Continuous fun θ => conj (f.eval (γ.pt θ)) := continuous_conj.comp hf
  set c := conj (f.eval (γ.pt θ₀)) with hc
  -- the short arc `|θ - θ₀| ≤ a`, on which `f` is almost constant
  obtain ⟨a₁, ha₁, hfa⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := θ₀)) η hη
  obtain ⟨a, ha0, haa, haπ⟩ : ∃ a, 0 < a ∧ a < a₁ ∧ a < π :=
    ⟨min a₁ π / 2, by positivity, by linarith [min_le_left a₁ π, lt_min ha₁ hπ],
      by linarith [min_le_right a₁ π, lt_min ha₁ hπ]⟩
  -- the long arc is at a positive distance from the tangent at `σ(θ₀)`
  have hcg : Continuous fun θ => (γ.gap (γ.pt θ) θ₀).re := by
    have := γ.continuous_pt
    simp only [gap_apply]; fun_prop
  obtain ⟨θm, hθm, hmin⟩ := (isCompact_Icc (a := θ₀ + a) (b := θ₀ - a + 2 * π)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) hcg.continuousOn
  have hm : 0 < (γ.gap (γ.pt θm) θ₀).re :=
    γ.re_gap_pt_pos ⟨by linarith [hθm.1], by linarith [hθm.2]⟩
  obtain ⟨ρ, hρ, hfz⟩ := Metric.continuousAt_iff.1 (f.continuous.continuousAt (x := γ.pt θ₀)) η hη
  refine ⟨min (γ.gap (γ.pt θm) θ₀).re ρ, lt_min hm hρ, fun z hz hzρ => ?_⟩
  have hk := hz.continuous_kernel
  have hk0 := fun θ => (hz.kernel_pos θ).le
  have hB : ∫ θ in θ₀ + a..θ₀ - a + 2 * π, γ.kernel z θ < π := by
    refine hz.integral_kernel_lt_pi (c := exp (-(θ₀ * I))) fun θ hθ => ?_
    rw [uIcc_of_le (by linarith)] at hθ
    have h1 : (γ.gap (γ.pt θm) θ₀).re ≤ (γ.gap (γ.pt θ) θ₀).re := hmin hθ
    have h2 : exp (-(θ₀ * I)) * (z - γ.pt θ)
        = γ.gap (γ.pt θ) θ₀ - exp (-(θ₀ * I)) * (γ.pt θ₀ - z) := by rw [gap_apply]; ring
    have h3 : (exp (-(θ₀ * I)) * (γ.pt θ₀ - z)).re ≤ ‖z - γ.pt θ₀‖ := by
      refine (re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_exp_neg_mul_I, one_mul, norm_sub_rev]
    rw [h2, sub_re]
    linarith [hzρ.trans_le (min_le_left _ _)]
  have hB0 : 0 ≤ ∫ θ in θ₀ + a..θ₀ - a + 2 * π, γ.kernel z θ :=
    intervalIntegral.integral_nonneg (by linarith) fun θ _ => hk0 θ
  -- the two arcs make up the whole curve
  have hAB : (∫ θ in θ₀ - a..θ₀ + a, γ.kernel z θ)
      + ∫ θ in θ₀ + a..θ₀ - a + 2 * π, γ.kernel z θ = 2 * π := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable _ _)
      (hk.intervalIntegrable _ _), periodic_kernel.intervalIntegral_add_eq _ 0, zero_add,
      hz.integral_kernel]
  have hFk : Continuous fun θ => conj (f.eval (γ.pt θ)) * γ.kernel z θ := by fun_prop
  have hper : Function.Periodic (fun θ => conj (f.eval (γ.pt θ)) * γ.kernel z θ) (2 * π) :=
    fun θ => by simp only [γ.periodic_pt θ, periodic_kernel (γ := γ) (z := z) θ]
  have hsum := hz.pi_mul_cauchy_conj_add f
  rw [← zero_add (2 * π), hper.intervalIntegral_add_eq 0 (θ₀ - a),
    ← intervalIntegral.integral_add_adjacent_intervals (b := θ₀ + a)
      (hFk.intervalIntegrable _ _) (hFk.intervalIntegrable _ _)] at hsum
  -- the integral over the short arc
  have hsplit : ∫ θ in θ₀ - a..θ₀ + a, conj (f.eval (γ.pt θ)) * γ.kernel z θ
      = (∫ θ in θ₀ - a..θ₀ + a, (conj (f.eval (γ.pt θ)) - c) * γ.kernel z θ)
        + c * (∫ θ in θ₀ - a..θ₀ + a, γ.kernel z θ : ℝ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  have hin : ‖∫ θ in θ₀ - a..θ₀ + a, (conj (f.eval (γ.pt θ)) - c) * γ.kernel z θ‖
      ≤ η * ∫ θ in θ₀ - a..θ₀ + a, γ.kernel z θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun θ hθ => ?_) ((hk.const_mul η).intervalIntegrable _ _)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (hk0 θ), hc, ← map_sub, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_right ?_ (hk0 θ)
    rw [← dist_eq_norm]
    exact (hfa (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2])).le
  -- the integral over the long arc
  have hout : ‖∫ θ in θ₀ + a..θ₀ - a + 2 * π, conj (f.eval (γ.pt θ)) * γ.kernel z θ‖
      ≤ M * ∫ θ in θ₀ + a..θ₀ - a + 2 * π, γ.kernel z θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun θ _ => ?_) ((hk.const_mul M).intervalIntegrable _ _)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (hk0 θ), RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hM θ) (hk0 θ)
  rw [hsplit] at hsum
  generalize (∫ θ in θ₀ - a..θ₀ + a, γ.kernel z θ) = A at hAB hsum hin
  generalize (∫ θ in θ₀ + a..θ₀ - a + 2 * π, γ.kernel z θ) = B at hB hB0 hAB hout
  obtain rfl : A = 2 * π - B := by linarith
  have hc1 : ‖c * ((π - B : ℝ) : ℂ)‖ ≤ M * (π - B) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith), hc, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hM θ₀) (by linarith)
  have hc2 : ‖(π : ℂ) * (c - conj (f.eval z))‖ ≤ π * η := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hπ.le, hc, ← map_sub, RCLike.norm_conj,
      norm_sub_rev, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      (hfz (by rw [dist_eq_norm]; exact hzρ.trans_le (min_le_right _ _))).le hπ.le
  refine le_of_mul_le_mul_left ?_ hπ
  calc π * ‖γ.cauchy (fun θ => conj (f.eval (γ.pt θ))) z‖
      = ‖(π : ℂ) * γ.cauchy (fun θ => conj (f.eval (γ.pt θ))) z‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hπ.le]
    _ = ‖(∫ θ in θ₀ - a..θ₀ + a, (conj (f.eval (γ.pt θ)) - c) * γ.kernel z θ)
          + (∫ θ in θ₀ + a..θ₀ - a + 2 * π, conj (f.eval (γ.pt θ)) * γ.kernel z θ)
          + c * ((π - B : ℝ) : ℂ) + (π : ℂ) * (c - conj (f.eval z))‖ := by
        congr 1
        push_cast at hsum ⊢
        linear_combination hsum
    _ ≤ η * (2 * π - B) + M * B + M * (π - B) + π * η :=
        norm_add₄_le.trans (add_le_add (add_le_add (add_le_add hin hout) hc1) hc2)
    _ ≤ π * (M + 3 * η) := by nlinarith

private theorem differentiableOn_cauchy (γ : NormalCurve) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    DifferentiableOn ℂ (γ.cauchy φ) {z | γ.Inside z} := by
  intro z₀ hz₀
  have hr := γ.continuous_rad
  obtain ⟨m, hm, h⟩ := Inside.exists_le_re_gap hz₀
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    (by fun_prop : Continuous fun θ => φ θ * γ.rad θ).continuousOn
  have hball : ∀ z ∈ Metric.ball z₀ (m / 2), ∀ θ, m / 2 ≤ (γ.gap z θ).re := fun z hz θ => by
    rw [mem_ball_iff_norm] at hz
    linarith [h θ, γ.re_gap_sub_le z₀ z θ]
  have hins : ∀ z ∈ Metric.ball z₀ (m / 2), γ.Inside z := fun z hz θ =>
    (half_pos hm).trans_le (hball z hz θ)
  have hc₀ := Inside.continuous_inv_gap hz₀
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π) (x₀ := z₀) (s := Metric.ball z₀ (m / 2))
    (F := fun z θ => φ θ * γ.rad θ * (γ.gap z θ)⁻¹)
    (F' := fun z θ => φ θ * γ.rad θ * (exp (-(θ * I)) * (γ.gap z θ)⁻¹ ^ 2))
    (bound := fun _ => C * (m / 2)⁻¹ ^ 2)
    (Metric.ball_mem_nhds _ (half_pos hm)) ?_ ?_ ?_ ?_ (by simp) ?_).2
  · refine DifferentiableAt.differentiableWithinAt ?_
    rw [funext (γ.cauchy_apply φ)]
    exact (key.const_mul _).differentiableAt
  · filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hm)] with z hz
    have := (hins z hz).continuous_inv_gap
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  · refine Eventually.of_forall fun θ hθ z hz => ?_
    have h1 : m / 2 ≤ ‖γ.gap z θ‖ := (hball z hz θ).trans (re_le_norm _)
    have h2 := hC θ (uIoc_subset_uIcc hθ)
    rw [norm_mul (φ θ * _), norm_mul (exp _), norm_exp_neg_mul_I, one_mul, norm_pow, norm_inv]
    exact mul_le_mul h2 (pow_le_pow_left₀ (by positivity) (inv_anti₀ (half_pos hm) h1) 2)
      (by positivity) ((norm_nonneg _).trans h2)
  · refine Eventually.of_forall fun θ _ z hz => HasDerivAt.const_mul _ ?_
    have h1 : HasDerivAt (fun z => γ.gap z θ) (-exp (-(θ * I))) z := by
      simp only [gap_apply]
      simpa using ((hasDerivAt_id z).const_sub (γ.pt θ)).const_mul (exp (-(θ * I)))
    refine (h1.fun_inv ((hins z hz).gap_ne_zero θ)).congr_deriv ?_
    rw [neg_neg, inv_pow, div_eq_mul_inv]

/-- **The Cauchy transform of `conj f` is bounded by `|f|`.** If a polynomial `f` has modulus at
most `M` on a convex curve, then so has the Cauchy transform of `conj f` inside the curve. -/
private theorem Inside.norm_cauchy_conj_le (hz : γ.Inside z) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ θ, ‖f.eval (γ.pt θ)‖ ≤ M) :
    ‖γ.cauchy (fun θ => conj (f.eval (γ.pt θ))) z‖ ≤ M := by
  set g : ℂ → ℂ := γ.cauchy fun θ => conj (f.eval (γ.pt θ)) with hg
  have hgd : DifferentiableOn ℂ g {z | γ.Inside z} := γ.differentiableOn_cauchy
    (continuous_conj.comp (f.continuous.comp γ.continuous_pt))
  refine le_of_forall_pos_le_add fun η hη => ?_
  by_contra! hlt
  -- the maximum principle on the open set where `|g| > M + η`, whose closure is inside the curve
  set U : Set ℂ := {z | γ.Inside z} ∩ {w | M + η < ‖g w‖} with hU
  have hUo : IsOpen U := hgd.continuousOn.norm.isOpen_inter_preimage γ.isOpen_inside isOpen_Ioi
  have hUr : U ⊆ γ.region := fun v hv θ => (hv.1 θ).le
  have hsub : closure U ⊆ {z | γ.Inside z} := by
    intro w hw θ₀
    have hwr := γ.isClosed_region.closure_subset_iff.2 hUr hw
    refine (hwr θ₀).lt_of_ne fun h0 => ?_
    obtain ⟨ρ, hρ, h⟩ := γ.exists_norm_cauchy_conj_le f hM (div_pos hη three_pos) θ₀
    obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.1 hw ρ hρ
    rw [γ.eq_pt_of_re_gap_eq_zero hwr h0.symm, dist_comm, dist_eq_norm] at hd
    have h1 := h v hv.1 hd
    have h2 : M + η < ‖g v‖ := hv.2
    rw [← hg] at h1
    linarith
  refine absurd hlt (not_lt.2 (norm_le_of_forall_mem_frontier_norm_le
    (γ.isCompact_region.isBounded.subset hUr) (hgd.mono hsub).diffContOnCl (fun w hw => ?_)
    (subset_closure ⟨hz, hlt⟩)))
  rw [hUo.frontier_eq] at hw
  by_contra! h
  exact hw.2 ⟨hsub hw.1, h⟩

end NormalCurve

/-! ### The polynomial calculus and its closure -/

section Joint

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- `K` is a `C`-spectral set for `b`, as far as polynomials are concerned. -/
private def IsPolySpectral (K : Set ℂ) (b : B) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (p : ℂ[X]) (M : ℝ), (∀ z ∈ K, ‖p.eval z‖ ≤ M) → ‖aeval b p‖ ≤ C * M

private theorem NormalCurve.map_aeval_mul_cauchy_mul_aeval (γ : NormalCurve) (ψ : B →ₐ[ℂ] A)
    (hψ : Continuous ψ) {b : B} (hb : ∀ θ, InCone (γ.gap b θ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (f : ℂ[X]) : ψ (aeval b f * γ.cauchy φ b * aeval b f)
      = aeval (ψ b) f * γ.cauchy φ (ψ b) * aeval (ψ b) f := by
  rw [map_mul, map_mul, γ.map_cauchy ψ hψ hb hφ, Polynomial.aeval_algHom_apply]

/-- A spectral bound for polynomials extends to the products `f g f` of polynomials `f` and Cauchy
transforms `g` over a curve surrounding `K`: both sides are limits of polynomials in the element
`(z, b)` of `C(K, ℂ) × B`. -/
private theorem IsPolySpectral.norm_aeval_mul_cauchy_mul_aeval_le {K : Set ℂ} {b : B} {C : ℝ}
    (hC : IsPolySpectral K b C) (hK : IsCompact K) (h1 : ‖(1 : B)‖ ≤ 1) {γ : NormalCurve}
    (hb : ∀ θ, InCone (γ.gap b θ)) (hKγ : ∀ z ∈ K, γ.Inside z) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ K, ‖f.eval z * γ.cauchy φ z * f.eval z‖ ≤ M) :
    ‖aeval b f * γ.cauchy φ b * aeval b f‖ ≤ C * M := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let b' : C(K, ℂ) × B := (⟨Subtype.val, continuous_subtype_val⟩, b)
  let S := Algebra.elemental ℂ b'
  -- the bound extends from the polynomials in `b'` to the closed algebra `S` which they generate
  have hS : ∀ s : S, ‖(s : C(K, ℂ) × B).2‖ ≤ C * ‖(s : C(K, ℂ) × B).1‖ := by
    rintro ⟨s, hs⟩
    refine closure_minimal (s := (Algebra.adjoin ℂ {b'} : Set (C(K, ℂ) × B)))
      (t := {s | ‖s.2‖ ≤ C * ‖s.1‖}) ?_ (isClosed_le (by fun_prop) (by fun_prop)) hs
    intro s hs
    rw [SetLike.mem_coe, Algebra.adjoin_singleton_eq_range_aeval] at hs
    obtain ⟨p, rfl⟩ := hs
    have e1 : (aeval b' p).1 = aeval b'.1 p :=
      (Polynomial.aeval_algHom_apply (AlgHom.fst ℂ C(K, ℂ) B) b' p).symm
    have e2 : (aeval b' p).2 = aeval b p :=
      (Polynomial.aeval_algHom_apply (AlgHom.snd ℂ C(K, ℂ) B) b' p).symm
    change ‖(aeval b' p).2‖ ≤ C * ‖(aeval b' p).1‖
    rw [e1, e2]
    refine hC.2 p _ fun z hz => ?_
    have := (aeval b'.1 p).norm_coe_le_norm ⟨z, hz⟩
    rwa [Polynomial.aeval_continuousMap_apply] at this
  -- so it applies to `f g f`, where `g` is the Cauchy transform at the generator of `S`
  have hc : ∀ θ, InCone (γ.gap (gen b') θ) := by
    refine fun θ => InCone.gen ?_
    have e : γ.gap b' θ = (γ.gap b'.1 θ, γ.gap b θ) :=
      Prod.ext (γ.map_gap b' θ (AlgHom.fst ℂ C(K, ℂ) B)) (γ.map_gap b' θ (AlgHom.snd ℂ C(K, ℂ) B))
    rw [e]
    refine (inCone_continuousMap fun z => ?_).prodMk (hb θ) ?_ h1
    · change 0 < (exp (-(θ * I)) * (γ.pt θ - z)).re
      rw [← γ.gap_apply]
      exact hKγ z z.2 θ
    · exact (ContinuousMap.norm_le _ zero_le_one).2 fun z => by simp
  have h2 := γ.map_aeval_mul_cauchy_mul_aeval ((AlgHom.snd ℂ C(K, ℂ) B).comp S.val)
    (continuous_snd.comp continuous_subtype_val) hc hφ f
  refine (congrArg norm h2).symm.trans_le ((hS (aeval (gen b') f * γ.cauchy φ (gen b')
    * aeval (gen b') f)).trans (mul_le_mul_of_nonneg_left ?_ hC.1))
  refine (ContinuousMap.norm_le _ hM0).2 fun z => ?_
  let ψ : S →ₐ[ℂ] ℂ := ((Pi.evalAlgHom ℂ (fun _ : K => ℂ) z).comp
    (ContinuousMap.coeFnAlgHom ℂ)).comp ((AlgHom.fst ℂ C(K, ℂ) B).comp S.val)
  have h3 := γ.map_aeval_mul_cauchy_mul_aeval ψ ((ContinuousEvalConst.continuous_eval_const z).comp
    (continuous_fst.comp continuous_subtype_val)) hc hφ f
  have hψ : ψ (gen b') = z := rfl
  rw [hψ, Polynomial.coe_aeval_eq_eval] at h3
  exact (congrArg norm h3).trans_le (hM z z.2)

end Joint

/-! ### Operators strictly inside a curve -/

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem re_inner_inverse_nonneg {N : E →L[ℂ] E} (hN : IsUnit N)
    (h : ∀ x, 0 ≤ (inner ℂ x (N x)).re) (x : E) : 0 ≤ (inner ℂ x (Ring.inverse N x)).re := by
  have h1 : N (Ring.inverse N x) = x := by
    simpa using congrArg (fun A : E →L[ℂ] E => A x) (Ring.mul_inverse_cancel N hN)
  have h2 := h (Ring.inverse N x)
  rw [h1] at h2
  rwa [← inner_conj_symm, conj_re]

/-- The arithmetic form of the Cauchy–Schwarz inequality for the Hermitian part of an accretive
operator. -/
private theorem norm_inner_add_inner_le {R : E →L[ℂ] E} (h : ∀ x, 0 ≤ (inner ℂ x (R x)).re)
    (x y : E) :
    ‖inner ℂ y (R x) + inner ℂ (R y) x‖ ≤ (inner ℂ x (R x)).re + (inner ℂ y (R y)).re := by
  set c := inner ℂ y (R x) + inner ℂ (R y) x with hc
  rcases eq_or_ne c 0 with h0 | h0
  · rw [h0, norm_zero]
    exact add_nonneg (h x) (h y)
  have hn : (‖c‖ : ℂ) ≠ 0 := by simpa using h0
  obtain ⟨ω, hω, hωc⟩ : ∃ ω : ℂ, conj ω * ω = 1 ∧ conj ω * c = ‖c‖ := by
    refine ⟨c / ‖c‖, ?_, ?_⟩ <;> rw [map_div₀, conj_ofReal] <;> field_simp <;>
      rw [mul_comm, Complex.mul_conj, normSq_eq_norm_sq] <;> push_cast <;> ring
  have h1 := h (x - ω • y)
  have e1 : (ω * inner ℂ x (R y)).re = (conj ω * inner ℂ (R y) x).re := by
    rw [← conj_re (ω * _), map_mul, inner_conj_symm]
  have e2 : ω * (conj ω * inner ℂ y (R y)) = inner ℂ y (R y) := by
    rw [← mul_assoc, mul_comm ω, hω, one_mul]
  have h2 : (inner ℂ (x - ω • y) (R (x - ω • y))).re
      = (inner ℂ x (R x)).re + (inner ℂ y (R y)).re - (conj ω * c).re := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, sub_re, hc, mul_add, mul_sub, add_re, e1, e2]
    ring
  rw [h2, hωc, ofReal_re] at h1
  linarith

variable [CompleteSpace E] {γ : NormalCurve} {T : E →L[ℂ] E} {δ : ℝ}

private theorem inner_cauchy_apply (hT : ∀ θ, InCone (γ.gap T θ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (x y : E) : inner ℂ y (γ.cauchy φ T x) = (2 * π : ℂ)⁻¹ *
      ∫ θ in 0..2 * π, φ θ * γ.rad θ * inner ℂ y (Ring.inverse (γ.gap T θ) x) := by
  have hc := γ.continuous_inverse_gap hT
  have hr := γ.continuous_rad
  have h := ((innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ E x)).intervalIntegral_comp_comm
    (μ := volume) (a := 0) (b := 2 * π)
    (f := fun θ => (φ θ * γ.rad θ) • Ring.inverse (γ.gap T θ))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [NormalCurve.cauchy, smul_apply, inner_smul_right]
  refine congrArg _ (h.symm.trans (intervalIntegral.integral_congr fun θ _ => ?_))
  simp

/-- **Positivity of the operator-valued double-layer kernel.** Let `T` be strictly inside the curve
and let `g` be the Cauchy transform of `conj f`. If `|f| ≤ M` on the curve, then
`‖f(T) + g(T)⋆‖ ≤ 2 * M`, since `f(T) + g(T)⋆` is the integral of `f` against a positive kernel of
total mass `2`. -/
private theorem norm_aeval_add_star_cauchy_le (hδ : 0 < δ)
    (hT : ∀ θ x, δ * ‖x‖ ^ 2 ≤ (inner ℂ x (γ.gap T θ x)).re) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ θ, ‖f.eval (γ.pt θ)‖ ≤ M) :
    ‖aeval T f + star (γ.cauchy (fun θ => conj (f.eval (γ.pt θ))) T)‖ ≤ 2 * M := by
  have hacc : ∀ θ, InCone (γ.gap T θ) := fun θ => inCone_of_coercive hδ (hT θ)
  have hpos : ∀ θ x, 0 ≤ (inner ℂ x (Ring.inverse (γ.gap T θ) x)).re := fun θ =>
    re_inner_inverse_nonneg (hacc θ).isUnit fun x => le_trans (by positivity) (hT θ x)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hR := γ.continuous_inverse_gap hacc
  have hr := γ.continuous_rad
  have hf : Continuous fun θ => f.eval (γ.pt θ) := f.continuous.comp γ.continuous_pt
  have hf' : Continuous fun θ => conj (f.eval (γ.pt θ)) := continuous_conj.comp hf
  have h2π : conj ((2 * π : ℂ)⁻¹) = (2 * π : ℂ)⁻¹ := by
    rw [show (2 * π : ℂ)⁻¹ = ((2 * π)⁻¹ : ℝ) by push_cast; rfl, conj_ofReal]
  -- the mass of the kernel
  have hdiag : ∀ x : E, ∫ θ in 0..2 * π,
      γ.rad θ * (inner ℂ x (Ring.inverse (γ.gap T θ) x)).re = 2 * π * ‖x‖ ^ 2 := by
    intro x
    have h1 := inner_cauchy_apply hacc (φ := fun θ => (1 : ℂ[X]).eval (γ.pt θ))
      (by simpa using continuous_const) x x
    rw [γ.cauchy_eval hacc, eq_inv_mul_iff_mul_eq₀ two_pi_ne_zero'] at h1
    simp only [Polynomial.eval_one, map_one, one_mul, one_apply_eq_self] at h1
    have h2 := reCLM.intervalIntegral_comp_comm (μ := volume) (a := 0) (b := 2 * π)
      (f := fun θ => γ.rad θ * inner ℂ x (Ring.inverse (γ.gap T θ) x))
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [← h1, inner_self_eq_norm_sq_to_K] at h2
    simpa [← ofReal_pow, ← ofReal_mul] using h2
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
  have key : ∀ y : E, ‖y‖ = 1 → ‖inner ℂ y
      ((aeval T f + star (γ.cauchy (fun θ => conj (f.eval (γ.pt θ))) T)) x)‖ ≤ 2 * M := by
    intro y hy
    have h1 := inner_cauchy_apply hacc hf x y
    have h2 : inner ℂ y (star (γ.cauchy (fun θ => conj (f.eval (γ.pt θ))) T) x)
        = (2 * π : ℂ)⁻¹ * ∫ θ in 0..2 * π,
          f.eval (γ.pt θ) * γ.rad θ * inner ℂ (Ring.inverse (γ.gap T θ) y) x := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ← inner_conj_symm, inner_cauchy_apply hacc hf', map_mul, h2π]
      refine congrArg _ ((conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)).symm.trans ?_)
      exact intervalIntegral.integral_congr fun θ _ => by simp
    have h3 : ∫ θ in 0..2 * π, M * (γ.rad θ * (inner ℂ x (Ring.inverse (γ.gap T θ) x)).re
        + γ.rad θ * (inner ℂ y (Ring.inverse (γ.gap T θ) y)).re) = 2 * π * (2 * M) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _), hdiag, hdiag, hx, hy]
      ring
    rw [add_apply, inner_add_right, ← γ.cauchy_eval hacc, h1, h2, ← mul_add,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), norm_mul,
      show ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ by simp, inv_mul_le_iff₀ (by positivity), ← h3]
    refine intervalIntegral.norm_integral_le_of_norm_le (by positivity)
      (Eventually.of_forall fun θ _ => ?_) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    have h4 := (γ.rad_pos θ).le
    rw [← mul_add, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg h4, ← mul_add, mul_assoc]
    exact mul_le_mul (hM θ) (mul_le_mul_of_nonneg_left (norm_inner_add_inner_le (hpos θ) x y) h4)
      (by positivity) hM0
  generalize (aeval T f + star (γ.cauchy (fun θ => conj (f.eval (γ.pt θ))) T)) x = v at key
  rcases eq_or_ne v 0 with rfl | h0
  · rw [norm_zero]
    positivity
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h1 := key ((‖v‖⁻¹ : ℂ) • v) (by simp [norm_smul, hn])
  rwa [inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_conj, norm_inv,
    norm_real, norm_norm, norm_pow, RCLike.norm_ofReal, abs_norm, sq, inv_mul_cancel_left₀ hn] at h1

end Operator

/-! ### The bound over the region of a convex curve -/

/-- The `C⋆`-algebraic step: `(a⋆ a)² = a⋆ a (a + b⋆)⋆ a - a⋆ (a b a)`. -/
private theorem norm_pow_four_le {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] {a b : A}
    {m k : ℝ} (h1 : ‖a + star b‖ ≤ m) (h2 : ‖a * b * a‖ ≤ k) :
    ‖a‖ ^ 4 ≤ m * ‖a‖ ^ 3 + k * ‖a‖ := by
  have h3 : ‖star (star a * a) * (star a * a)‖ = ‖a‖ ^ 4 := by
    rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self]; ring
  have h4 : star (star a * a) * (star a * a)
      = star a * a * star (a + star b) * a - star a * (a * b * a) := by
    simp only [star_mul, star_star, star_add]
    noncomm_ring
  rw [← h3, h4]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖star a * a * star (a + star b) * a‖
        ≤ ‖star a‖ * ‖a‖ * ‖star (a + star b)‖ * ‖a‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul₃_le ..) (norm_nonneg _))
      _ = ‖a + star b‖ * ‖a‖ ^ 3 := by rw [norm_star, norm_star]; ring
      _ ≤ _ := by gcongr
  · calc ‖star a * (a * b * a)‖ ≤ ‖star a‖ * ‖a * b * a‖ := norm_mul_le _ _
      _ = ‖a * b * a‖ * ‖a‖ := by rw [norm_star, mul_comm]
      _ ≤ _ := by gcongr

/-- Let `s` be the positive solution `1 + √2` of `s² = 2 s + 1`. If `s < c` and `x⁴ ≤ 2 x³ + c x`,
then `x` is at most the midpoint of `s` and `c`. -/
private theorem le_of_pow_four_le {s c x : ℝ} (hs : 2 ≤ s) (hs2 : s ^ 2 = 2 * s + 1) (hc : s < c)
    (hx : x ^ 4 ≤ 2 * x ^ 3 + c * x) : x ≤ (s + c) / 2 := by
  by_contra! h
  obtain ⟨v, rfl⟩ : ∃ v, c = s + 2 * v := ⟨(c - s) / 2, by ring⟩
  obtain ⟨u, rfl⟩ : ∃ u, x = s + v + u := ⟨x - s - v, by ring⟩
  have hv : 0 < v := by linarith
  have hu : 0 < u := by linarith
  have h1 : (s + v + u) ^ 4 - (2 * (s + v + u) ^ 3 + (s + 2 * v) * (s + v + u)) = (s + v + u) *
      ((2 * s + 1) * v + (2 * s + 3) * u + (3 * s - 2) * (v + u) ^ 2 + (v + u) ^ 3) := by
    linear_combination (s + v + u) * (3 * (v + u) + s) * hs2
  have h2 : 0 < 3 * s - 2 := by linarith
  have h3 : 0 < (s + v + u) *
      ((2 * s + 1) * v + (2 * s + 3) * u + (3 * s - 2) * (v + u) ^ 2 + (v + u) ^ 3) := by positivity
  linarith

namespace NormalCurve

/-- The parallel curve at distance `ε`. -/
private noncomputable def shift (γ : NormalCurve) {ε : ℝ} (hε : 0 ≤ ε) : NormalCurve where
  pt θ := γ.pt θ + ε * exp (θ * I)
  rad θ := γ.rad θ + ε
  continuous_rad := γ.continuous_rad.add continuous_const
  rad_pos θ := add_pos_of_pos_of_nonneg (γ.rad_pos θ) hε
  hasDerivAt_pt θ := by
    refine ((γ.hasDerivAt_pt θ).add ((hasDerivAt_exp_mul_I θ).const_mul (ε : ℂ))).congr_deriv ?_
    push_cast
    ring
  periodic_pt θ := by simp only [γ.periodic_pt θ, periodic_exp_mul_I θ]
  periodic_rad θ := by simp only [γ.periodic_rad θ]

private theorem gap_shift {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (γ : NormalCurve) {ε : ℝ}
    (hε : 0 ≤ ε) (a : B) (θ : ℝ) : (γ.shift hε).gap a θ = γ.gap a θ + (ε : ℂ) • 1 := by
  have h : exp (-(θ * I)) * (ε * exp (θ * I)) = ε := by
    rw [mul_left_comm, exp_neg_mul_exp, mul_one]
  simp only [gap, shift, map_add, add_sub_right_comm, smul_add, Algebra.algebraMap_eq_smul_one,
    smul_smul]
  rw [h]

end NormalCurve

section Bound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {γ : NormalCurve} {T : E →L[ℂ] E} {δ : ℝ}

/-- An operator strictly inside the curve has the region of the curve as a spectral set, by
Cauchy's formula. -/
private theorem exists_isPolySpectral (hacc : ∀ θ, InCone (γ.gap T θ)) :
    ∃ C, IsPolySpectral γ.region T C := by
  have hc := γ.continuous_inverse_gap hacc
  have hr := γ.continuous_rad
  refine ⟨(2 * π)⁻¹ * ∫ θ in 0..2 * π, γ.rad θ * ‖Ring.inverse (γ.gap T θ)‖,
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity)
      fun θ _ => mul_nonneg (γ.rad_pos θ).le (norm_nonneg _)), fun p M hp => ?_⟩
  rw [← γ.cauchy_eval hacc, NormalCurve.cauchy, norm_smul,
    show ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ by simp, mul_assoc, ← intervalIntegral.integral_mul_const]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le (by positivity)
    (Eventually.of_forall fun θ _ => ?_) ((by fun_prop : Continuous _).intervalIntegrable _ _))
    (by positivity)
  rw [norm_smul, norm_mul, norm_real, Real.norm_of_nonneg (γ.rad_pos θ).le, mul_assoc, mul_comm _ M]
  exact mul_le_mul_of_nonneg_right (hp _ (γ.pt_mem_region θ))
    (mul_nonneg (γ.rad_pos θ).le (norm_nonneg _))

variable (hδ : 0 < δ) (hT : ∀ θ x, δ * ‖x‖ ^ 2 ≤ (inner ℂ x (γ.gap T θ x)).re)

include hδ hT

/-- The main estimate for a polynomial `p`, over the parallel curve at distance `ε`. -/
private theorem norm_aeval_pow_four_le_shift {C : ℝ} (hC : IsPolySpectral γ.region T C) (p : ℂ[X])
    (hp : ∀ z ∈ γ.region, ‖p.eval z‖ ≤ 1) {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ θ, ‖p.eval ((γ.shift hε.le).pt θ)‖ ≤ M) :
    ‖aeval T p‖ ^ 4 ≤ M * (2 * ‖aeval T p‖ ^ 3 + C * ‖aeval T p‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hT' : ∀ θ x, δ * ‖x‖ ^ 2 ≤ (inner ℂ x ((γ.shift hε.le).gap T θ x)).re := fun θ x => by
    rw [γ.gap_shift hε.le, add_apply, inner_add_right, add_re, smul_apply, one_apply_eq_self,
      inner_smul_right, inner_self_eq_norm_sq_to_K, re_ofReal_mul]
    have h1 : 0 ≤ ε * (((‖x‖ : ℝ) : ℂ) ^ 2).re := by
      rw [← ofReal_pow, ofReal_re]; positivity
    exact (hT θ x).trans (le_add_of_nonneg_right h1)
  have hins : ∀ z ∈ γ.region, (γ.shift hε.le).Inside z := fun z hz θ => by
    rw [γ.gap_shift]
    simpa using add_pos_of_nonneg_of_pos (hz θ) hε
  have h1 := norm_aeval_add_star_cauchy_le hδ hT' p hM
  have h2 := hC.norm_aeval_mul_cauchy_mul_aeval_le γ.isCompact_region
    ContinuousLinearMap.norm_id_le (fun θ => inCone_of_coercive hδ (hT' θ)) hins
    (continuous_conj.comp (p.continuous.comp (γ.shift hε.le).continuous_pt)) p hM0 fun z hz => by
      rw [norm_mul, norm_mul]
      calc _ ≤ 1 * M * 1 := by gcongr <;>
            first | exact hp z hz | exact (hins z hz).norm_cauchy_conj_le p hM
        _ = M := by ring
  exact (norm_pow_four_le h1 h2).trans_eq (by ring)

/-- The main estimate for a polynomial `p`, in the limit of the parallel curves. -/
private theorem norm_aeval_pow_four_le {C : ℝ} (hC : IsPolySpectral γ.region T C) (p : ℂ[X])
    (hp : ∀ z ∈ γ.region, ‖p.eval z‖ ≤ 1) :
    ‖aeval T p‖ ^ 4 ≤ 2 * ‖aeval T p‖ ^ 3 + C * ‖aeval T p‖ := by
  rw [← one_mul (2 * _ + _)]
  refine le_mul_of_forall_lt₀ fun M hM b hb => ?_
  have hop : IsOpen {z : ℂ | ‖p.eval z‖ < M} := isOpen_lt p.continuous.norm continuous_const
  obtain ⟨ε, hε, hsub⟩ := γ.isCompact_region.exists_cthickening_subset_open hop
    fun z hz => (hp z hz).trans_lt hM
  refine (norm_aeval_pow_four_le_shift hδ hT hC p hp hε fun θ => (hsub
    (Metric.mem_cthickening_of_dist_le _ (γ.pt θ) _ _ (γ.pt_mem_region θ) ?_)).le).trans
      (mul_le_mul_of_nonneg_left hb.le (zero_le_one.trans hM.le))
  rw [dist_eq_norm, NormalCurve.shift]
  simp [abs_of_pos hε]

/-- **The Crouzeix–Palencia bound over a smooth convex region.** If `T` is strictly inside a convex
curve, then the region bounded by the curve is a `(1 + √2)`-spectral set for `T`. -/
private theorem isPolySpectral_region : IsPolySpectral γ.region T (1 + √2) := by
  let D : Set ℝ := {C | IsPolySpectral γ.region T C}
  have hD : D.Nonempty := exists_isPolySpectral fun θ => inCone_of_coercive hδ (hT θ)
  have hDb : BddBelow D := ⟨0, fun C hC => hC.1⟩
  have hreg : ∀ {p : ℂ[X]} {M : ℝ}, (∀ z ∈ γ.region, ‖p.eval z‖ ≤ M) → 0 ≤ M := fun h =>
    (norm_nonneg _).trans (h _ (γ.pt_mem_region 0))
  -- the best constant
  have hmem : sInf D ∈ D := by
    refine ⟨le_csInf hD fun C hC => hC.1, fun p M hp => ?_⟩
    rcases (hreg hp).eq_or_lt with rfl | hM
    · obtain ⟨C, hC⟩ := hD
      simpa using hC.2 p 0 hp
    · rw [← div_le_iff₀ hM]
      exact le_csInf hD fun C hC => (div_le_iff₀ hM).2 (hC.2 p M hp)
  have hle : sInf D ≤ 1 + √2 := by
    by_contra! hlt
    have hs : (1 + √2) ^ 2 = 2 * (1 + √2) + 1 := by nlinarith [Real.sq_sqrt (zero_le_two (α := ℝ))]
    have hs' : 2 ≤ 1 + √2 := by linarith [Real.one_le_sqrt.2 (one_le_two (α := ℝ))]
    have hD' : (1 + √2 + sInf D) / 2 ∈ D := by
      refine ⟨by linarith, fun p M hp => ?_⟩
      rcases (hreg hp).eq_or_lt with rfl | hM
      · simpa using hmem.2 p 0 hp
      have h1 := norm_aeval_pow_four_le hδ hT hmem (Polynomial.C (M⁻¹ : ℂ) * p) fun z hz => by
        rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv, norm_real,
          Real.norm_of_nonneg hM.le, inv_mul_le_one₀ hM]
        exact hp z hz
      have h2 := le_of_pow_four_le hs' hs hlt h1
      rwa [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, norm_smul, norm_inv, norm_real,
        Real.norm_of_nonneg hM.le, inv_mul_le_iff₀ hM, mul_comm] at h2
    linarith [csInf_le hDb hD']
  exact ⟨by positivity, fun p M hp =>
    (hmem.2 p M hp).trans (mul_le_mul_of_nonneg_right hle (hreg hp))⟩

end Bound

/-! ### Smooth approximation of a compact convex set from outside -/

section Mean

variable {f : ℝ → ℝ} {δ : ℝ}

/-- The mean of `f` over the interval of radius `δ` around `θ`. -/
private noncomputable def mean (f : ℝ → ℝ) (δ θ : ℝ) : ℝ := (2 * δ)⁻¹ * ∫ t in θ - δ..θ + δ, f t

private theorem hasDerivAt_mean (hf : Continuous f) (δ θ : ℝ) :
    HasDerivAt (mean f δ) ((2 * δ)⁻¹ * (f (θ + δ) - f (θ - δ))) θ := by
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  refine ((((hd (θ + δ)).comp_add_const θ δ).sub ((hd (θ - δ)).comp_sub_const θ δ)).const_mul
    (2 * δ)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [mean, Pi.sub_apply]
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]

private theorem continuous_mean (hf : Continuous f) (δ : ℝ) : Continuous (mean f δ) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_mean hf δ θ).continuousAt

private theorem periodic_mean {T : ℝ} (hf : Function.Periodic f T) (δ : ℝ) :
    Function.Periodic (mean f δ) T := fun θ => by
  have h := intervalIntegral.integral_comp_add_right (a := θ - δ) (b := θ + δ) f T
  simp only [hf _] at h
  rw [mean, mean, h, sub_add_eq_add_sub, add_right_comm]

private theorem abs_mean_sub_le (hf : Continuous f) (hδ : 0 < δ) {θ c e : ℝ}
    (h : ∀ t, |t - θ| ≤ δ → |f t - c| ≤ e) : |mean f δ θ - c| ≤ e := by
  have h1 : mean f δ θ - c = (2 * δ)⁻¹ * ∫ t in θ - δ..θ + δ, (f t - c) := by
    rw [mean, intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (by simp),
      intervalIntegral.integral_const, mul_sub, smul_eq_mul]
    field_simp
    ring
  have h2 : ‖∫ t in θ - δ..θ + δ, (f t - c)‖ ≤ e * |θ + δ - (θ - δ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      exact h t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [show θ + δ - (θ - δ) = 2 * δ by ring, abs_of_pos (by positivity : 0 < 2 * δ),
    Real.norm_eq_abs] at h2
  rwa [h1, abs_mul, abs_of_pos (by positivity : 0 < (2 * δ)⁻¹), inv_mul_le_iff₀ (by positivity),
    mul_comm (2 * δ)]

end Mean

section Support

variable {W : Set ℂ} {w₀ : ℂ} {h : ℝ → ℝ}

/-- `h` is the support function of `W` seen from `w₀`: `h(θ)` is the maximum of
`Re (e^{-iθ} (w - w₀))` over `w ∈ W`. -/
private def IsSupport (W : Set ℂ) (w₀ : ℂ) (h : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, (∀ w ∈ W, (exp (-(θ * I)) * (w - w₀)).re ≤ h θ) ∧
    ∃ w ∈ W, h θ = (exp (-(θ * I)) * (w - w₀)).re

private theorem exists_isSupport (hW : IsCompact W) (hw₀ : w₀ ∈ W) : ∃ h, IsSupport W w₀ h := by
  have hc : ∀ θ : ℝ, ContinuousOn (fun w => (exp (-(θ * I)) * (w - w₀)).re) W := fun θ =>
    (by fun_prop : Continuous _).continuousOn
  choose m hm hmax using fun θ => hW.exists_isMaxOn ⟨w₀, hw₀⟩ (hc θ)
  exact ⟨fun θ => (exp (-(θ * I)) * (m θ - w₀)).re, fun θ =>
    ⟨fun w hw => hmax θ hw, m θ, hm θ, rfl⟩⟩

private theorem IsSupport.periodic (hh : IsSupport W w₀ h) : Function.Periodic h (2 * π) := by
  intro θ
  have he : exp (-(((θ + 2 * π : ℝ) : ℂ) * I)) = exp (-(θ * I)) := periodic_exp_neg_mul_I θ
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw, e⟩ := (hh (θ + 2 * π)).2
    rw [e, he]
    exact (hh θ).1 w hw
  · obtain ⟨w, hw, e⟩ := (hh θ).2
    rw [e, ← he]
    exact (hh _).1 w hw

private theorem IsSupport.sub_le (hh : IsSupport W w₀ h) {L : ℝ} (hL : ∀ w ∈ W, ‖w - w₀‖ ≤ L)
    (θ θ' : ℝ) : h θ - h θ' ≤ |θ - θ'| * L := by
  obtain ⟨w, hw, he⟩ := (hh θ).2
  have h1 : exp (-(θ * I)) - exp (-(θ' * I))
      = exp (-(θ' * I)) * (exp (I * ((θ' - θ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  have h2 : ‖exp (-(θ * I)) - exp (-(θ' * I))‖ ≤ |θ - θ'| := by
    rw [h1, norm_mul, norm_exp_neg_mul_I, one_mul, abs_sub_comm, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  calc h θ - h θ' ≤ (exp (-(θ * I)) * (w - w₀)).re - (exp (-(θ' * I)) * (w - w₀)).re := by
        rw [he]; exact sub_le_sub_left ((hh θ').1 w hw) _
    _ ≤ ‖(exp (-(θ * I)) - exp (-(θ' * I))) * (w - w₀)‖ := by
        rw [← sub_re, ← sub_mul]; exact re_le_norm _
    _ ≤ |θ - θ'| * L := by
        rw [norm_mul]; exact mul_le_mul h2 (hL w hw) (norm_nonneg _) (abs_nonneg _)

/-- The second difference of a support function: a discrete form of `h'' ≥ -h`. -/
private theorem IsSupport.neg_le_second_difference (hh : IsSupport W w₀ h) (hw₀ : w₀ ∈ W)
    (θ s : ℝ) : -(s ^ 2 * h θ) ≤ h (θ + s) - 2 * h θ + h (θ - s) := by
  have h0 : 0 ≤ h θ := by simpa using (hh θ).1 w₀ hw₀
  obtain ⟨w, hw, he⟩ := (hh θ).2
  have h1 : (exp (-(((θ + s : ℝ) : ℂ) * I)) * (w - w₀)).re
      + (exp (-(((θ - s : ℝ) : ℂ) * I)) * (w - w₀)).re = 2 * Real.cos s * h θ := by
    have h2 : exp (-(((θ + s : ℝ) : ℂ) * I)) + exp (-(((θ - s : ℝ) : ℂ) * I))
        = ((2 * Real.cos s : ℝ) : ℂ) * exp (-(θ * I)) := by
      rw [ofReal_mul, ofReal_ofNat, ofReal_cos, Complex.two_cos, add_mul, ← Complex.exp_add,
        ← Complex.exp_add, add_comm]
      congr 2 <;> (push_cast; ring)
    rw [he, ← add_re, ← add_mul, h2, mul_assoc, re_ofReal_mul]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := s), (hh (θ + s)).1 w hw, (hh (θ - s)).1 w hw]

end Support

/-- If `u` is `C²` with period `2π` and `u + u'' > 0`, then there is a convex curve whose tangent
with outward normal `e^{iθ}` is the line `Re (e^{-iθ} (z - w₀)) = u(θ)`, for every `θ`. -/
private theorem exists_normalCurve_re_gap_eq (w₀ : ℂ) {u u' u'' : ℝ → ℝ}
    (hu : ∀ θ, HasDerivAt u (u' θ) θ) (hu' : ∀ θ, HasDerivAt u' (u'' θ) θ) (hc : Continuous u'')
    (hp : Function.Periodic u (2 * π)) (hp' : Function.Periodic u' (2 * π))
    (hp'' : Function.Periodic u'' (2 * π)) (hpos : ∀ θ, 0 < u θ + u'' θ) :
    ∃ γ : NormalCurve, ∀ z θ, (γ.gap z θ).re = u θ - (exp (-(θ * I)) * (z - w₀)).re := by
  let γ : NormalCurve :=
    { pt θ := w₀ + exp (θ * I) * (u θ + u' θ * I)
      rad θ := u θ + u'' θ
      continuous_rad := (continuous_iff_continuousAt.2 fun θ => (hu θ).continuousAt).add hc
      rad_pos := hpos
      hasDerivAt_pt θ := by
        refine (((hasDerivAt_exp_mul_I θ).fun_mul ((hu θ).ofReal_comp.fun_add
          ((hu' θ).ofReal_comp.mul_const I))).const_add w₀).congr_deriv ?_
        push_cast
        linear_combination (exp (θ * I) * u' θ) * I_mul_I
      periodic_pt θ := by simp only [hp θ, hp' θ, periodic_exp_mul_I θ]
      periodic_rad θ := by simp only [hp θ, hp'' θ] }
  refine ⟨γ, fun z θ => ?_⟩
  have h : γ.gap z θ = u θ + u' θ * I - exp (-(θ * I)) * (z - w₀) := by
    rw [γ.gap_apply]
    linear_combination (u θ + u' θ * I) * exp_neg_mul_exp θ
  rw [h, sub_re, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- A compact convex set can be surrounded by a convex curve whose region is arbitrarily close to
it. The support function of the curve is obtained from that of the set by taking means twice and
adding a constant. -/
private theorem exists_normalCurve {W : Set ℂ} (hW : IsCompact W) (hWc : Convex ℝ W)
    (hne : W.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : NormalCurve, (∀ θ, ∀ w ∈ W, ε ≤ (γ.gap w θ).re) ∧
      γ.region ⊆ Metric.cthickening (3 * ε) W := by
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨h, hh⟩ := exists_isSupport hW hw₀
  obtain ⟨L, hL⟩ := hW.exists_bound_of_continuousOn
    (by fun_prop : Continuous fun w : ℂ => w - w₀).continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL w₀ hw₀)
  have hlip : ∀ x y, |h x - h y| ≤ |x - y| * L := fun x y => by
    have h1 := hh.sub_le hL y x
    rw [abs_sub_comm] at h1
    exact abs_le.2 ⟨by linarith, hh.sub_le hL x y⟩
  have hcont : Continuous h := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL0, mul_comm]
    exact hlip x y).continuous
  obtain ⟨δ, hδ, hδL⟩ : ∃ δ, 0 < δ ∧ 2 * δ * L ≤ ε := by
    refine ⟨ε / (2 * (L + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hcont₁ := continuous_mean hcont δ
  have hper₁ := periodic_mean hh.periodic δ
  have hmean : ∀ θ, |mean (mean h δ) δ θ - h θ| ≤ ε := fun θ =>
    abs_mean_sub_le hcont₁ hδ fun t ht => abs_mean_sub_le hcont hδ fun s hs =>
      (hlip s θ).trans ((mul_le_mul_of_nonneg_right ((abs_sub_le s t θ).trans (by linarith))
        hL0).trans hδL)
  -- the second derivative of the second mean
  let u'' : ℝ → ℝ := fun θ => (2 * δ)⁻¹ * ((2 * δ)⁻¹ * (h (θ + δ + δ) - h (θ + δ - δ))
    - (2 * δ)⁻¹ * (h (θ - δ + δ) - h (θ - δ - δ)))
  have hu'' : ∀ θ, -h θ ≤ u'' θ := fun θ => by
    have h1 : u'' θ = ((2 * δ) ^ 2)⁻¹ * (h (θ + 2 * δ) - 2 * h θ + h (θ - 2 * δ)) := by
      simp only [u'']
      rw [show θ + δ + δ = θ + 2 * δ by ring, show θ + δ - δ = θ by ring,
        show θ - δ + δ = θ by ring, show θ - δ - δ = θ - 2 * δ by ring]
      ring
    have h2 := hh.neg_le_second_difference hw₀ θ (2 * δ)
    rw [h1]
    calc -h θ = ((2 * δ) ^ 2)⁻¹ * -((2 * δ) ^ 2 * h θ) := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨γ, hgap⟩ := exists_normalCurve_re_gap_eq w₀ (u := fun θ => mean (mean h δ) δ θ + 2 * ε)
    (u' := fun θ => (2 * δ)⁻¹ * (mean h δ (θ + δ) - mean h δ (θ - δ))) (u'' := u'')
    (fun θ => (hasDerivAt_mean hcont₁ δ θ).add_const _)
    (fun θ => (((hasDerivAt_mean hcont δ (θ + δ)).comp_add_const θ δ).fun_sub
      ((hasDerivAt_mean hcont δ (θ - δ)).comp_sub_const θ δ)).const_mul _) (by fun_prop)
    (fun θ => by simp only [periodic_mean hper₁ δ θ])
    (fun θ => by simp only [add_right_comm θ, add_sub_right_comm θ, hper₁ _])
    (fun θ => by simp only [u'', add_right_comm θ, add_sub_right_comm θ, add_right_comm _ (2 * π),
      add_sub_right_comm _ (2 * π), hh.periodic _])
    (fun θ => by linarith [(abs_le.1 (hmean θ)).1, hu'' θ])
  refine ⟨γ, fun θ w hw => ?_, fun z hz => ?_⟩
  · rw [hgap]
    linarith [(hh θ).1 w hw, (abs_le.1 (hmean θ)).1]
  · -- compare with the point `v` of `W` nearest to `z`, in the direction of `z - v`
    obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨w₀, hw₀⟩
      hW.isClosed.isComplete hWc z
    refine Metric.mem_cthickening_of_dist_le z v _ W hv ?_
    rw [dist_eq_norm]
    rcases (norm_nonneg (z - v)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    obtain ⟨w, hw, he⟩ := (hh (arg (z - v))).2
    have h1 : exp (-(arg (z - v) * I)) * (z - v) = ‖z - v‖ := by
      nth_rw 2 [← norm_mul_exp_arg_mul_I (z - v)]
      rw [mul_left_comm, exp_neg_mul_exp, mul_one]
    have h2 : (exp (-(arg (z - v) * I)) * (w - v)).re ≤ 0 := by
      have h3 : conj (z - v) = ‖z - v‖ * exp (-(arg (z - v) * I)) := by
        nth_rw 1 [← norm_mul_exp_arg_mul_I (z - v)]
        rw [map_mul, conj_ofReal, ← Complex.exp_conj]
        simp
      have h4 := (norm_eq_iInf_iff_real_inner_le_zero hWc hv).1 hmin w hw
      rw [Complex.inner, h3, mul_comm, mul_assoc, re_ofReal_mul] at h4
      exact nonpos_of_mul_nonpos_right h4 h0
    have h5 := hz (arg (z - v))
    have h6 : exp (-(arg (z - v) * I)) * (z - w₀) = ‖z - v‖
        + exp (-(arg (z - v) * I)) * (w - w₀) - exp (-(arg (z - v) * I)) * (w - v) := by
      rw [← h1]; ring
    rw [hgap, h6, sub_re, add_re, ofReal_re, ← he] at h5
    linarith [(abs_le.1 (hmean (arg (z - v)))).2]

/-! ### The numerical range is a `(1 + √2)`-spectral set -/

/-- **The Crouzeix–Palencia theorem** for a bounded operator `T` on a complex Hilbert space. A
nonempty compact convex set which contains the numerical range of `T` is a `(1 + √2)`-spectral set
for `T`. -/
private theorem isPolySpectral_of_numericalRange_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} {W : Set ℂ} (hW : IsCompact W)
    (hWc : Convex ℝ W) (hne : W.Nonempty) (hT : ∀ x : E, ‖x‖ = 1 → inner ℂ x (T x) ∈ W) :
    IsPolySpectral W T (1 + √2) := by
  have hs : 0 < 1 + √2 := by positivity
  refine ⟨hs.le, fun p M hp => le_of_forall_pos_le_add fun e he => ?_⟩
  have hop : IsOpen {z : ℂ | ‖p.eval z‖ < M + e / (1 + √2)} :=
    isOpen_lt p.continuous.norm continuous_const
  obtain ⟨d, hd, hsub⟩ := hW.exists_cthickening_subset_open hop
    fun z hz => (hp z hz).trans_lt (lt_add_of_pos_right M (div_pos he hs))
  obtain ⟨γ, hγ, hreg⟩ := exists_normalCurve hW hWc hne (div_pos hd three_pos)
  rw [mul_div_cancel₀ d (three_ne_zero (α := ℝ))] at hreg
  refine ((isPolySpectral_region (γ := γ) (div_pos hd three_pos) fun θ x => ?_).2 p
    (M + e / (1 + √2)) fun z hz => (hsub (hreg hz)).le).trans_eq
      (by rw [mul_add, mul_div_cancel₀ e hs.ne'])
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : (‖x‖ : ℂ) ≠ 0 := by simpa using hx
  have h2 := hγ θ _ (hT ((‖x‖⁻¹ : ℂ) • x) (by simp [norm_smul, hx]))
  have h3 : inner ℂ x (γ.gap T θ x)
      = ((‖x‖ ^ 2 : ℝ) : ℂ) * γ.gap (inner ℂ ((‖x‖⁻¹ : ℂ) • x) (T ((‖x‖⁻¹ : ℂ) • x))) θ := by
    rw [γ.gap_apply, NormalCurve.gap, map_smul, inner_smul_left, inner_smul_right, map_inv₀,
      conj_ofReal, smul_apply, inner_smul_right, sub_apply, inner_sub_right,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    push_cast
    field_simp
    rfl
  rw [h3, re_ofReal_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-! ### Matrices -/

private theorem inner_mem_matrixNumericalRange {n : ℕ} (A : ComplexSquareMatrix n)
    {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) A x) ∈ matrixNumericalRange A :=
  ⟨x, hx, ContinuousLinearMap.adjoint_inner_left _ _ _⟩

private theorem isCompact_matrixNumericalRange {n : ℕ} (A : ComplexSquareMatrix n) :
    IsCompact (matrixNumericalRange A) := by
  have h : matrixNumericalRange A = (fun x => inner ℂ
      (ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) A) x) x) ''
        Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    ext c
    simp only [mem_image, mem_sphere_zero_iff_norm]
    rfl
  rw [h]
  exact (isCompact_sphere _ _).image (by fun_prop)

private theorem isCrouzeixBound_one_add_sqrt_two :
    IsCrouzeixBound (ENNReal.ofReal (1 + √2)) := by
  refine ⟨ENNReal.ofReal_ne_top, fun n hn A p => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hx⟩ := exists_norm_eq (EuclideanSpace ℂ (Fin n)) zero_le_one
  have hne : (matrixNumericalRange A).Nonempty := ⟨_, inner_mem_matrixNumericalRange A hx⟩
  have hW := isCompact_matrixNumericalRange A
  obtain ⟨z, hz, hmax⟩ := hW.exists_isMaxOn hne p.continuous.norm.continuousOn
  refine ⟨‖p.eval z‖₊, ⟨fun w hw => hmax hw, z, hz, rfl⟩, ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := (isPolySpectral_of_numericalRange_subset (T := Matrix.toEuclideanCLM (𝕜 := ℂ) A) hW
    (InnerProductSpace.ToeplitzHausdorffWanted.toeplitz_hausdorff_general _) hne
    fun x hx => inner_mem_matrixNumericalRange A hx).2 p ‖p.eval z‖ fun w hw => hmax hw
  have h1 : aeval (Matrix.toEuclideanCLM (𝕜 := ℂ) A) p
      = Matrix.toEuclideanCLM (𝕜 := ℂ) (aeval A p) :=
    Polynomial.aeval_algHom_apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A p
  rwa [h1, Matrix.l2_opNorm_toEuclideanCLM] at h

/--
The statement that the Crouzeix constant is at most `1 + √2`: `crouzeixConstant ≤ 1 + √2`, where
`crouzeixConstant` is the infimum in `[0, ∞]` of the finite constants `C` such that for every
`n > 0`, every complex `n × n` matrix `A` and every complex polynomial `p`, `|p|` attains a maximum
`M` on the numerical range `W(A) = {v† A v | ‖v‖ = 1}` with `‖p(A)‖ ≤ C * M`, where `‖·‖` is the
Euclidean operator norm.

Crouzeix and Palencia (2017, abstract) write: "It is shown that the numerical range of a linear
operator on a Hilbert space is a (complete) (1+√2)-spectral set."

Source: M. Crouzeix and C. Palencia, The numerical range is a (1+√2)-spectral set, SIAM J. Matrix
Anal. Appl. 38 (2017), no. 2, 649–655, doi:10.1137/17M1116672.
-/
public theorem CrouzeixPalencia2017UpperBound_holds : CrouzeixPalencia2017UpperBound :=
  sInf_le isCrouzeixBound_one_add_sqrt_two

end MathlibExt.Analysis.CrouzeixConstantWanted
