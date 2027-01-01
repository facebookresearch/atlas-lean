/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.UniformSPPLinearStability
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Order.Bounds.Basic

/-! # Linear stability of a uniform self-propelled particle density

This module proves `uniform_spp_linear_stability`, the linear stability of a constant
self-propelled particle density among tethered obstacles (Aceves-Sanchez, Degond, Keaveny,
Manhart, Merino-Aceituno and Peurichard, Bull. Math. Biol. 82 (2020) 129, Proposition 1(i–ii)
and Corollary 2).

For `ρ₀ + ε Re (a e^{ikx + βt})`, convolution with an even real integrable kernel multiplies
the constant term by its Fourier transform at zero and the perturbation by its real transform
at `k`. The normalized Gaussian of variance `2δ` thus leaves `ρ₀` unchanged and multiplies the
perturbation by `e^{-δk²}`. The one-dimensional quadratic correction vanishes, and the model
is polynomial in `ε`. Its first variation gives the linearized equation and the dispersion
relation. The stability criteria use the sign of the growth rate. Continuity and the
Riemann–Lebesgue lemma give attainment for the noisy weight; noiseless attainment is assumed
where needed. The zero-noise limits use the derivative of `ε ↦ e^{-εk²}` at `0`.
-/

@[expose] public section

namespace WantedExt.Biology.UniformSPPLinearStabilityWanted

open MeasureTheory Filter Laplacian
open StrongTetherObstacleDensityWanted
open Domains.Biology.PatternFormation.UniformSPPLinearStability
open scoped FourierTransform Convolution Topology

/-- **Solutions of the linearized SPP–obstacle system.** `linearizedResidual` of `u`, with `v` the
obstacle variation of `u` for the chosen closure, vanishes at every `(x, t)`. -/
def SolvesLinearized (secondOrder noiseless : Bool)
    (ρ₀ ζ c₁ η γ μ δ : ℝ) (φ : Space 1 → ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t, linearizedResidual ρ₀ ζ c₁ μ φ u
    (obstacleVariation secondOrder noiseless ρ₀ η γ δ φ u) x t = 0

/-- **Linear stability of the constant state.** Every plane wave `planeWave 1 k α` with `k ∈ K`, `k
≠ 0`, that solves the linearized system has `Re α < 0`. -/
def LinearlyStable (K : Set ℝ) (secondOrder noiseless : Bool)
    (ρ₀ ζ c₁ η γ μ δ : ℝ) (φ : Space 1 → ℝ) : Prop :=
  ∀ k ∈ K, k ≠ 0 → ∀ α : ℂ,
    SolvesLinearized secondOrder noiseless ρ₀ ζ c₁ η γ μ δ φ (planeWave 1 k α) →
      α.re < 0

/-! ### Plane waves -/

private lemma pw_hasDerivAt_x (b : ℂ) (k : ℝ) (β : ℂ) (y s : ℝ) :
    HasDerivAt (fun y => planeWave b k β y s) (planeWave (Complex.I * k * b) k β y s) y := by
  have h1 : HasDerivAt (fun y : ℝ => ((k * y : ℝ) : ℂ)) (k : ℂ) y := by
    simpa using ((hasDerivAt_id y).const_mul k).ofReal_comp
  have h2 := ((h1.const_mul Complex.I).add_const (β * s)).cexp.const_mul b
  unfold planeWave
  convert h2 using 1
  ring

private lemma pw_hasDerivAt_t (b : ℂ) (k : ℝ) (β : ℂ) (y s : ℝ) :
    HasDerivAt (fun s => planeWave b k β y s) (planeWave (β * b) k β y s) s := by
  have h1 : HasDerivAt (fun s : ℝ => β * (s : ℂ)) β s := by
    simpa using (hasDerivAt_id s).ofReal_comp.const_mul β
  have h2 := (h1.const_add (Complex.I * ((k * y : ℝ) : ℂ))).cexp.const_mul b
  unfold planeWave
  convert h2 using 1
  ring

private lemma re_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {y : ℝ} (h : HasDerivAt f f' y) :
    HasDerivAt (fun y => (f y).re) f'.re y := by
  simpa using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h

private lemma aw_hasDerivAt_x (c₀ ε : ℝ) (b : ℂ) (k : ℝ) (β : ℂ) (y s : ℝ) :
    HasDerivAt (fun y => c₀ + ε * (planeWave b k β y s).re)
      (ε * (planeWave (Complex.I * k * b) k β y s).re) y :=
  ((re_hasDerivAt (pw_hasDerivAt_x b k β y s)).const_mul ε).const_add c₀

private lemma rw_hasDerivAt_x (ε : ℝ) (b : ℂ) (k : ℝ) (β : ℂ) (y s : ℝ) :
    HasDerivAt (fun y => ε * (planeWave b k β y s).re)
      (ε * (planeWave (Complex.I * k * b) k β y s).re) y :=
  (re_hasDerivAt (pw_hasDerivAt_x b k β y s)).const_mul ε

private lemma aw_deriv_x (c₀ ε : ℝ) (b : ℂ) (k : ℝ) (β : ℂ) (s : ℝ) :
    deriv (fun y => c₀ + ε * (planeWave b k β y s).re) =
      fun y => ε * (planeWave (Complex.I * k * b) k β y s).re :=
  funext fun y => (aw_hasDerivAt_x c₀ ε b k β y s).deriv

private lemma rw_deriv_x (ε : ℝ) (b : ℂ) (k : ℝ) (β : ℂ) (s : ℝ) :
    deriv (fun y => ε * (planeWave b k β y s).re) =
      fun y => ε * (planeWave (Complex.I * k * b) k β y s).re :=
  funext fun y => (rw_hasDerivAt_x ε b k β y s).deriv

private lemma aw_deriv_t (c₀ ε : ℝ) (b : ℂ) (k : ℝ) (β : ℂ) (y : ℝ) :
    deriv (fun s => c₀ + ε * (planeWave b k β y s).re) =
      fun s => ε * (planeWave (β * b) k β y s).re :=
  funext fun s => (((re_hasDerivAt (pw_hasDerivAt_t b k β y s)).const_mul ε).const_add c₀).deriv

private lemma rw_deriv_t (ε : ℝ) (b : ℂ) (k : ℝ) (β : ℂ) (y : ℝ) :
    deriv (fun s => ε * (planeWave b k β y s).re) =
      fun s => ε * (planeWave (β * b) k β y s).re :=
  funext fun s => ((re_hasDerivAt (pw_hasDerivAt_t b k β y s)).const_mul ε).deriv

private lemma pw_deriv_x (b : ℂ) (k : ℝ) (β : ℂ) (s : ℝ) :
    deriv (fun y => planeWave b k β y s) = fun y => planeWave (Complex.I * k * b) k β y s :=
  funext fun y => (pw_hasDerivAt_x b k β y s).deriv

private lemma pw_deriv_t (b : ℂ) (k : ℝ) (β : ℂ) (y : ℝ) :
    deriv (fun s => planeWave b k β y s) = fun s => planeWave (β * b) k β y s :=
  funext fun s => (pw_hasDerivAt_t b k β y s).deriv

private lemma pw_im (b : ℂ) (k : ℝ) (β : ℂ) (y s : ℝ) :
    (planeWave b k β y s).im = (planeWave (-Complex.I * b) k β y s).re := by
  simp [planeWave, mul_assoc]

private lemma pw_contDiff (c₀ ε : ℝ) (b : ℂ) (k : ℝ) (β : ℂ) (s : ℝ) :
    ContDiff ℝ 2 (fun y => c₀ + ε * (planeWave b k β y s).re) := by
  have hl : ContDiff ℝ 2 (fun y : ℝ => ((k * y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  have h : ContDiff ℝ 2 (fun y : ℝ => planeWave b k β y s) :=
    contDiff_const.mul ((contDiff_const.mul hl).add contDiff_const).cexp
  exact contDiff_const.add (contDiff_const.mul (Complex.reCLM.contDiff.comp h))

/-! ### One-dimensional calculus on `Space 1` -/

private lemma single_zero (x : ℝ) : (EuclideanSpace.single 0 x : Space 1) 0 = x := by
  simp

private lemma laplacian_comp_zero (G : ℝ → ℝ) (hG : ContDiff ℝ 2 G) (x : Space 1) :
    Δ (fun z : Space 1 => G (z 0)) x = deriv (deriv G) (x 0) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 1) ℝ)]
  have hcomp : (fun z : Space 1 => G (z 0)) =
      G ∘ (EuclideanSpace.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ) := rfl
  rw [hcomp]
  simp only [Fin.sum_univ_one]
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hG _ le_rfl]
  have h2 : deriv (deriv G) = iteratedDeriv 2 G := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, iteratedDeriv_eq_iteratedFDeriv]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> simp

private lemma laplacian_wave (c₀ ε : ℝ) (b : ℂ) (k : ℝ) (β : ℂ) (s : ℝ) (x : Space 1) :
    Δ (fun z : Space 1 => c₀ + ε * (planeWave b k β (z 0) s).re) x =
      ε * (planeWave (Complex.I * k * (Complex.I * k * b)) k β (x 0) s).re := by
  rw [laplacian_comp_zero (fun y => c₀ + ε * (planeWave b k β y s).re) (pw_contDiff c₀ ε b k β s),
    aw_deriv_x, rw_deriv_x]

private lemma quadraticCorrection_one (r : Space 1 → ℝ → ℝ) (x : Space 1) (t : ℝ) :
    quadraticCorrection r x t = 0 := by
  unfold quadraticCorrection
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp [bilinearIteratedFDerivTwo_eq_iteratedFDeriv]

/-! ### Integrals on `Space 1` -/

private noncomputable def singleEquiv : ℝ ≃ᵐ Space 1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma singleEquiv_apply (x : ℝ) : singleEquiv x = EuclideanSpace.single 0 x := by
  ext i
  fin_cases i
  simp [singleEquiv]

private lemma singleEquiv_mp : MeasurePreserving singleEquiv :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma integral_space1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space 1 → E) : ∫ z, F z = ∫ x : ℝ, F (EuclideanSpace.single 0 x) := by
  rw [← singleEquiv_mp.integral_comp']
  simp [singleEquiv_apply]

private lemma integrable_space1 {E : Type*} [NormedAddCommGroup E] {F : Space 1 → E} :
    Integrable F ↔ Integrable (fun x : ℝ => F (EuclideanSpace.single 0 x)) := by
  rw [← singleEquiv_mp.integrable_comp_emb singleEquiv.measurableEmbedding]
  simp [Function.comp_def, singleEquiv_apply]

/-! ### Fourier transforms of the kernels -/

private lemma kernelFourier_eq (φ : Space 1 → ℝ) (k : ℝ) :
    kernelFourier φ k = ∫ x : ℝ, Complex.exp (-Complex.I * (k * x : ℝ)) *
      (φ (EuclideanSpace.single 0 x) : ℂ) := by
  rw [kernelFourier, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext v
  rw [smul_eq_mul, show -2 * Real.pi * v * (k / (2 * Real.pi)) = -(k * v) by
    field_simp]
  push_cast
  ring_nf

private lemma kernelFourier_im (φ : Space 1 → ℝ) (hφeven : ∀ x, φ (-x) = φ x) (k : ℝ) :
    (kernelFourier φ k).im = 0 := by
  rw [← Complex.conj_eq_iff_im, kernelFourier_eq, ← integral_conj]
  conv_lhs => rw [← integral_neg_eq_self]
  congr 1
  funext x
  have hs : (EuclideanSpace.single 0 (-x) : Space 1) = -EuclideanSpace.single 0 x := by
    ext i
    fin_cases i
    simp
  rw [hs, hφeven, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 2
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private lemma kernelFourier_real (φ : Space 1 → ℝ) (hφeven : ∀ x, φ (-x) = φ x) (k : ℝ) :
    kernelFourier φ k = ((kernelFourier φ k).re : ℂ) :=
  Complex.ext (by simp) (by simp [kernelFourier_im φ hφeven k])

private lemma conv_wave (ψ : Space 1 → ℝ)
    (hψ : Integrable (fun x : ℝ => ψ (EuclideanSpace.single 0 x)))
    (c₀ ε : ℝ) (a : ℂ) (k : ℝ) (β : ℂ) (s : ℝ) (x : Space 1) :
    (ψ ⋆ fun z : Space 1 => c₀ + ε * (planeWave a k β (z 0) s).re) x =
      c₀ * (∫ z : ℝ, ψ (EuclideanSpace.single 0 z)) + ε * (planeWave
        ((∫ z : ℝ, Complex.exp (-Complex.I * (k * z : ℝ)) *
          (ψ (EuclideanSpace.single 0 z) : ℂ)) * a) k β (x 0) s).re := by
  set g : ℝ → ℂ := fun z => Complex.exp (-Complex.I * (k * z : ℝ)) *
    (ψ (EuclideanSpace.single 0 z) : ℂ) with hg
  have hgi : Integrable g := by
    refine hψ.ofReal.bdd_mul (c := 1) ?_ ?_
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact ae_of_all _ fun z => by simp [Complex.norm_exp]
  set Z : ℂ := a * Complex.exp (Complex.I * (k * x 0 : ℝ) + β * s) with hZ
  have key : ∀ y : ℝ, ψ (EuclideanSpace.single 0 y) *
      (c₀ + ε * (planeWave a k β ((x - EuclideanSpace.single 0 y : Space 1) 0) s).re) =
      c₀ * ψ (EuclideanSpace.single 0 y) + ε * (g y * Z).re := by
    intro y
    have he : Complex.I * ((k * (x 0 - y) : ℝ) : ℂ) + β * s =
        -Complex.I * ((k * y : ℝ) : ℂ) + (Complex.I * ((k * x 0 : ℝ) : ℂ) + β * s) := by
      push_cast
      ring
    simp only [planeWave, PiLp.sub_apply, single_zero, he, Complex.exp_add, hg, hZ]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre : ∫ y : ℝ, (g y * Z).re = (∫ y : ℝ, g y * Z).re := integral_re (hgi.mul_const Z)
  rw [convolution_lsmul, integral_space1]
  simp only [smul_eq_mul, key]
  have hi2 : Integrable (fun y : ℝ => ε * (g y * Z).re) := (hgi.mul_const Z).re.const_mul ε
  rw [integral_add (hψ.const_mul c₀) hi2, integral_const_mul,
    integral_const_mul, hre, integral_mul_const]
  simp only [planeWave, hZ, mul_assoc]

private lemma conv_phi (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x) (c₀ ε : ℝ) (a : ℂ) (k : ℝ) (β : ℂ) (s : ℝ) (x : Space 1) :
    (φ ⋆ fun z : Space 1 => c₀ + ε * (planeWave a k β (z 0) s).re) x =
      c₀ * (∫ z : ℝ, φ (EuclideanSpace.single 0 z)) +
        ε * (planeWave (((kernelFourier φ k).re : ℂ) * a) k β (x 0) s).re := by
  rw [conv_wave φ hφ, ← kernelFourier_eq, ← kernelFourier_real φ hφeven]

private lemma conv_phi0 (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x) (a : ℂ) (k : ℝ) (β : ℂ) (s : ℝ) (x : Space 1) :
    (φ ⋆ fun z : Space 1 => (planeWave a k β (z 0) s).re) x =
      (planeWave (((kernelFourier φ k).re : ℂ) * a) k β (x 0) s).re := by
  simpa using conv_phi φ hφ hφeven 0 1 a k β s x

private lemma maxwellian_single (v x : ℝ) :
    maxwellian 1 v (EuclideanSpace.single 0 x) =
      ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x := by
  simp [maxwellian]

private lemma maxwellian_integrable (v : ℝ) :
    Integrable (fun x : ℝ => maxwellian 1 v (EuclideanSpace.single 0 x)) := by
  simp only [maxwellian_single]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 _

private lemma maxwellian_fourier (δ : ℝ) (hδ : 0 < δ) (k : ℝ) :
    ∫ z : ℝ, Complex.exp (-Complex.I * (k * z : ℝ)) *
      (maxwellian 1 (2 * δ) (EuclideanSpace.single 0 z) : ℂ) =
      (Real.exp (-δ * k ^ 2) : ℂ) := by
  simp only [maxwellian_single]
  have hv : (2 * δ).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero]
    linarith
  have h := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := (2 * δ).toNNReal) (-k)
  rw [charFun_apply_real, ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv] at h
  have hv' : (((2 * δ).toNNReal : ℝ) : ℂ) = 2 * δ := by
    rw [Real.coe_toNNReal _ (by linarith)]
    push_cast
    ring
  rw [hv'] at h
  convert h using 1
  · congr 1
    funext z
    rw [Complex.real_smul]
    push_cast
    ring_nf
  · push_cast
    ring_nf

private lemma conv_maxwellian (δ : ℝ) (hδ : 0 < δ) (c₀ ε : ℝ) (a : ℂ) (k : ℝ) (β : ℂ) (s : ℝ)
    (x : Space 1) :
    (maxwellian 1 (2 * δ) ⋆ fun z : Space 1 => c₀ + ε * (planeWave a k β (z 0) s).re) x =
      c₀ * (∫ z : ℝ, maxwellian 1 (2 * δ) (EuclideanSpace.single 0 z)) +
        ε * (planeWave ((Real.exp (-δ * k ^ 2) : ℂ) * a) k β (x 0) s).re := by
  rw [conv_wave _ (maxwellian_integrable _), maxwellian_fourier δ hδ]

/-! ### The obstacle closure along a plane wave -/

/-- The multiplier of the obstacle variation, as in the statement. -/
private noncomputable def obsCoeff (order noiseless : Bool) (η γ δ : ℝ) (φ : Space 1 → ℝ)
    (k : ℝ) (β : ℂ) : ℂ :=
  (if noiseless then (-γ / η * k ^ 2 * (kernelFourier φ k).re : ℝ)
    else (-γ / (η * δ) * (1 - Real.exp (-δ * k ^ 2)) * (kernelFourier φ k).re : ℝ)) +
    (if order then (γ ^ 2 / η * k ^ 2 * (kernelFourier φ k).re : ℝ) * β else 0)

private lemma closure_wave (order noiseless : Bool) (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x) (ρ₀ η γ δ : ℝ) (hδ : 0 < δ) (k : ℝ) (β : ℂ) :
    ∃ A : ℝ, ∀ (ε : ℝ) (a : ℂ),
      obstacleClosure order noiseless η γ δ φ (fun y s => ρ₀ + ε * (planeWave a k β y s).re) =
        fun z s => A + ε * (planeWave (obsCoeff order noiseless η γ δ φ k β * a) k β
          (z 0) s).re := by
  cases noiseless
  · refine ⟨1 - γ / (δ * η) * (ρ₀ * (∫ z : ℝ, φ (EuclideanSpace.single 0 z)) -
      ρ₀ * (∫ z : ℝ, φ (EuclideanSpace.single 0 z)) *
        (∫ z : ℝ, maxwellian 1 (2 * δ) (EuclideanSpace.single 0 z))), fun ε a => ?_⟩
    funext z s
    cases order <;>
    · simp only [obstacleClosure, noisyApproximation, smoothedDensity, conv_phi φ hφ hφeven,
        conv_maxwellian δ hδ, laplacian_wave, rw_deriv_t, quadraticCorrection_one, obsCoeff,
        Bool.false_eq_true, ↓reduceIte]
      simp only [planeWave, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
        Complex.zero_im]
      ring
  · refine ⟨1, fun ε a => ?_⟩
    funext z s
    cases order <;>
    · simp only [obstacleClosure, noiselessApproximation, smoothedDensity, conv_phi φ hφ hφeven,
        laplacian_wave, rw_deriv_t, quadraticCorrection_one, obsCoeff,
        Bool.false_eq_true, ↓reduceIte]
      simp only [planeWave, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
        Complex.zero_im]
      ring

/-! ### First variations along a plane wave -/

private lemma deriv_affine (A c : ℝ) : deriv (fun ε : ℝ => ((A + ε * c : ℝ) : ℂ)) 0 = c := by
  have h : HasDerivAt (fun ε : ℝ => A + ε * c) (1 * c) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add A
  rw [one_mul] at h
  exact h.ofReal_comp.deriv

private lemma deriv_quadratic (L Q : ℝ) :
    deriv (fun ε : ℝ => ((ε * L + ε ^ 2 * Q : ℝ) : ℂ)) 0 = L := by
  have h : HasDerivAt (fun ε : ℝ => ε * L + ε ^ 2 * Q)
      (1 * L + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * Q) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const L).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const Q)
  rw [show 1 * L + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * Q = L by norm_num] at h
  exact h.ofReal_comp.deriv

private lemma spp_wave (order noiseless : Bool) (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x) (ρ₀ ζ c₁ η γ μ δ : ℝ) (hδ : 0 < δ) (k : ℝ) (β a : ℂ)
    (x t : ℝ) :
    deriv (fun ε => ((sppResidual ζ c₁ μ φ
        (obstacleClosure order noiseless η γ δ φ (fun y s => ρ₀ + ε * (planeWave a k β y s).re))
        (fun y s => ρ₀ + ε * (planeWave a k β y s).re) x t : ℝ) : ℂ)) 0 =
      (((planeWave (β * a) k β x t).re + c₁ * (planeWave (Complex.I * k * a) k β x t).re -
        ζ⁻¹ * (μ * ρ₀ * (planeWave (Complex.I * k * (Complex.I * k * a)) k β x t).re +
          ρ₀ * (planeWave (Complex.I * k * (Complex.I * k * (((kernelFourier φ k).re : ℂ) *
            (obsCoeff order noiseless η γ δ φ k β * a)))) k β x t).re) : ℝ) : ℂ) := by
  obtain ⟨A, hA⟩ := closure_wave order noiseless φ hφ hφeven ρ₀ η γ δ hδ k β
  set C := obsCoeff order noiseless η γ δ φ k β
  have hF : ∀ ε : ℝ, sppResidual ζ c₁ μ φ
      (obstacleClosure order noiseless η γ δ φ (fun y s => ρ₀ + ε * (planeWave a k β y s).re))
      (fun y s => ρ₀ + ε * (planeWave a k β y s).re) x t =
      ε * ((planeWave (β * a) k β x t).re + c₁ * (planeWave (Complex.I * k * a) k β x t).re -
        ζ⁻¹ * (μ * ρ₀ * (planeWave (Complex.I * k * (Complex.I * k * a)) k β x t).re +
          ρ₀ * (planeWave (Complex.I * k * (Complex.I * k *
            (((kernelFourier φ k).re : ℂ) * (C * a)))) k β x t).re)) +
      ε ^ 2 * (-ζ⁻¹ * (μ * ((planeWave (Complex.I * k * a) k β x t).re *
          (planeWave (Complex.I * k * a) k β x t).re +
          (planeWave a k β x t).re * (planeWave (Complex.I * k * (Complex.I * k * a)) k β x t).re) +
        ((planeWave (Complex.I * k * a) k β x t).re *
          (planeWave (Complex.I * k * (((kernelFourier φ k).re : ℂ) * (C * a))) k β x t).re +
          (planeWave a k β x t).re *
            (planeWave (Complex.I * k * (Complex.I * k *
              (((kernelFourier φ k).re : ℂ) * (C * a)))) k β x t).re))) := by
    intro ε
    rw [hA ε a]
    simp only [sppResidual, smoothedDensity, conv_phi φ hφ hφeven, single_zero, aw_deriv_x,
      aw_deriv_t]
    have hD : HasDerivAt (fun y => μ * (ρ₀ + ε * (planeWave a k β y t).re) *
        (ε * (planeWave (Complex.I * k * a) k β y t).re) + (ρ₀ + ε * (planeWave a k β y t).re) *
          (ε * (planeWave (Complex.I * k * (((kernelFourier φ k).re : ℂ) * (C * a))) k β y t).re))
        _ x := (((aw_hasDerivAt_x ρ₀ ε a k β x t).const_mul μ).mul
      (rw_hasDerivAt_x ε (Complex.I * k * a) k β x t)).add
      ((aw_hasDerivAt_x ρ₀ ε a k β x t).mul
        (rw_hasDerivAt_x ε (Complex.I * k * (((kernelFourier φ k).re : ℂ) * (C * a))) k β x t))
    rw [hD.deriv]
    ring
  simp only [hF]
  exact deriv_quadratic _ _

private lemma obsVar_wave (order noiseless : Bool) (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x) (ρ₀ η γ δ : ℝ) (hδ : 0 < δ) (k : ℝ) (ρ β : ℂ) :
    obstacleVariation order noiseless ρ₀ η γ δ φ (planeWave ρ k β) =
      fun x t => planeWave (obsCoeff order noiseless η γ δ φ k β * ρ) k β x t := by
  obtain ⟨A, hA⟩ := closure_wave order noiseless φ hφ hφeven ρ₀ η γ δ hδ k β
  funext x t
  simp only [obstacleVariation, firstVariation, pw_im, hA, single_zero, deriv_affine]
  apply Complex.ext <;>
  simp only [planeWave, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im] <;>
  ring

private lemma cs_wave (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x) (b : ℂ) (k : ℝ) (β : ℂ) :
    complexSmoothed φ (fun x t => planeWave b k β x t) =
      fun x t => planeWave (((kernelFourier φ k).re : ℂ) * b) k β x t := by
  funext x t
  simp only [complexSmoothed, smoothedDensity, pw_im, conv_phi0 φ hφ hφeven, single_zero]
  apply Complex.ext <;>
  simp only [planeWave, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im] <;>
  ring

private lemma linRes_wave (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x) (ρ₀ ζ c₁ μ : ℝ) (k : ℝ) (ρ β C : ℂ) (x t : ℝ) :
    linearizedResidual ρ₀ ζ c₁ μ φ (planeWave ρ k β) (fun x t => planeWave (C * ρ) k β x t) x t =
      (β + c₁ * (Complex.I * k) + (ρ₀ / ζ : ℝ) * k ^ 2 * (μ + ((kernelFourier φ k).re : ℂ) * C)) *
          planeWave ρ k β x t := by
  simp only [linearizedResidual, cs_wave φ hφ hφeven, pw_deriv_x, pw_deriv_t]
  simp only [planeWave]
  linear_combination (-((ρ₀ / ζ : ℝ) : ℂ) * (k : ℂ) ^ 2 * ((μ : ℂ) +
    ((kernelFourier φ k).re : ℂ) * C) * ρ * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ) + β * t)) *
      Complex.I_sq

private lemma firstVar_wave (order noiseless : Bool) (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x) (ρ₀ ζ c₁ η γ μ δ : ℝ) (hδ : 0 < δ) (k : ℝ) (ρ β : ℂ)
    (x t : ℝ) :
    firstVariation (fun q => sppResidual ζ c₁ μ φ
        (obstacleClosure order noiseless η γ δ φ q) q) ρ₀ (planeWave ρ k β) x t =
      linearizedResidual ρ₀ ζ c₁ μ φ (planeWave ρ k β)
        (obstacleVariation order noiseless ρ₀ η γ δ φ (planeWave ρ k β)) x t := by
  rw [obsVar_wave order noiseless φ hφ hφeven ρ₀ η γ δ hδ k ρ β, linRes_wave φ hφ hφeven]
  simp only [firstVariation, pw_im]
  rw [spp_wave order noiseless φ hφ hφeven ρ₀ ζ c₁ η γ μ δ hδ k β ρ x t,
    spp_wave order noiseless φ hφ hφeven ρ₀ ζ c₁ η γ μ δ hδ k β (-Complex.I * ρ) x t]
  apply Complex.ext <;>
  simp only [planeWave, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im] <;>
  ring

private lemma memoryMultiplier_nonneg (order : Bool) (ρ₀ ζ η γ : ℝ) (hρ₀ : 0 < ρ₀) (hζ : 0 < ζ)
    (hη : 0 < η) (φhat : ℝ → ℝ) (k : ℝ) : 0 ≤ memoryMultiplier order ρ₀ ζ η γ φhat k := by
  cases order
  · simp [memoryMultiplier]
  · simp only [memoryMultiplier, ↓reduceIte]
    have : 0 ≤ ρ₀ * γ ^ 2 / (ζ * η) := by positivity
    positivity

private lemma solves_iff (order noiseless : Bool) (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x) (ρ₀ ζ c₁ η γ μ δ : ℝ) (hρ₀ : 0 < ρ₀) (hζ : 0 < ζ) (hη : 0 < η)
    (hδ : 0 < δ) (k : ℝ) (ρ β : ℂ) (hρ : ρ ≠ 0) :
    SolvesLinearized order noiseless ρ₀ ζ c₁ η γ μ δ φ (planeWave ρ k β) ↔
      β = modeGrowth ρ₀ ζ c₁ η γ μ
        (if noiseless then noiselessWeight (fun k => (kernelFourier φ k).re)
          else noisyWeight δ (fun k => (kernelFourier φ k).re))
        (memoryMultiplier order ρ₀ ζ η γ (fun k => (kernelFourier φ k).re)) k := by
  have hD := memoryMultiplier_nonneg order ρ₀ ζ η γ hρ₀ hζ hη (fun k => (kernelFourier φ k).re) k
  have hD1 : ((1 + memoryMultiplier order ρ₀ ζ η γ (fun k => (kernelFourier φ k).re) k : ℝ) : ℂ)
      ≠ 0 := by
    exact_mod_cast (by linarith : 1 + memoryMultiplier order ρ₀ ζ η γ
      (fun k => (kernelFourier φ k).re) k ≠ 0)
  have hΞ : β + c₁ * (Complex.I * k) + (ρ₀ / ζ : ℝ) * k ^ 2 *
      (μ + ((kernelFourier φ k).re : ℂ) * obsCoeff order noiseless η γ δ φ k β) =
      ((1 + memoryMultiplier order ρ₀ ζ η γ (fun k => (kernelFourier φ k).re) k : ℝ) : ℂ) *
        (β - modeGrowth ρ₀ ζ c₁ η γ μ
          (if noiseless then noiselessWeight (fun k => (kernelFourier φ k).re)
            else noisyWeight δ (fun k => (kernelFourier φ k).re))
          (memoryMultiplier order ρ₀ ζ η γ (fun k => (kernelFourier φ k).re)) k) := by
    rw [modeGrowth, mul_sub, mul_div_cancel₀ _ hD1]
    cases order <;> cases noiseless <;>
    · simp only [obsCoeff, memoryMultiplier, noisyWeight, noiselessWeight, Bool.false_eq_true,
        ↓reduceIte]
      push_cast
      ring
  unfold SolvesLinearized
  rw [obsVar_wave order noiseless φ hφ hφeven ρ₀ η γ δ hδ k ρ β]
  simp only [linRes_wave φ hφ hφeven, hΞ]
  have hp : planeWave ρ k β 0 0 ≠ 0 := by
    simp [planeWave, hρ]
  constructor
  · intro h
    have h0 := (mul_eq_zero.mp (h 0 0)).resolve_right hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hD1)
  · intro h x t
    rw [h, sub_self, mul_zero, zero_mul]

/-! ### The interaction weights -/

private lemma phihat_continuous (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x))) :
    Continuous (fun k => (kernelFourier φ k).re) := by
  have hc : Continuous (𝓕 (fun x : ℝ => (φ (EuclideanSpace.single 0 x) : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hφ.ofReal
  exact Complex.continuous_re.comp (hc.comp (continuous_id.div_const _))

private lemma phihat_tendsto (φ : Space 1 → ℝ) :
    Tendsto (fun k => (kernelFourier φ k).re) (cocompact ℝ) (𝓝 0) := by
  have h1 := Real.zero_at_infty_fourier (fun x : ℝ => (φ (EuclideanSpace.single 0 x) : ℂ))
  have h2 : Tendsto (fun k : ℝ => k / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    simp only [div_eq_mul_inv]
    exact Filter.tendsto_cocompact_mul_right₀ (by positivity)
  have h3 := (Complex.continuous_re.tendsto 0).comp (h1.comp h2)
  simpa [kernelFourier, Function.comp_def] using h3

private lemma noisyFactor_nonneg (ε : ℝ) (hε : 0 < ε) (k : ℝ) :
    0 ≤ (1 - Real.exp (-ε * k ^ 2)) / ε := by
  have : Real.exp (-ε * k ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg k])
  exact div_nonneg (by linarith) hε.le

private lemma noisyFactor_le (ε : ℝ) (hε : 0 < ε) (k : ℝ) :
    (1 - Real.exp (-ε * k ^ 2)) / ε ≤ k ^ 2 := by
  rw [div_le_iff₀ hε]
  have := Real.add_one_le_exp (-ε * k ^ 2)
  nlinarith

private lemma noisyWeight_le (ε : ℝ) (hε : 0 < ε) (φhat : ℝ → ℝ) (k : ℝ) :
    noisyWeight ε φhat k ≤ noiselessWeight φhat k := by
  rw [noisyWeight, noiselessWeight, mul_pow]
  exact mul_le_mul_of_nonneg_right (noisyFactor_le ε hε k) (sq_nonneg _)

private lemma noisyWeight_tendsto_cocompact (φ : Space 1 → ℝ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (noisyWeight ε (fun k => (kernelFourier φ k).re)) (cocompact ℝ) (𝓝 0) := by
  have h := ((phihat_tendsto φ).pow 2).const_mul (1 / ε)
  rw [show (1 / ε) * (0 : ℝ) ^ 2 = 0 by ring] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun k => ?_) (fun k => ?_)
  · exact mul_nonneg (noisyFactor_nonneg ε hε k) (sq_nonneg _)
  · have h1 : (1 - Real.exp (-ε * k ^ 2)) / ε ≤ 1 / ε :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-ε * k ^ 2)]) hε.le
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

private lemma exists_isGreatest (f : ℝ → ℝ) (hf : Continuous f)
    (hlim : Tendsto f (cocompact ℝ) (𝓝 0)) (K : Set ℝ) (hK : IsClosed K) (h0 : (0 : ℝ) ∈ K)
    (hf0 : f 0 = 0) : ∃ m, IsGreatest (f '' K) m := by
  by_cases h : ∃ k₀ ∈ K, 0 < f k₀
  · obtain ⟨k₀, hk₀, hpos⟩ := h
    have hc : ∀ᶠ x in cocompact ℝ ⊓ 𝓟 K, f x ≤ f k₀ :=
      ((hlim.eventually (gt_mem_nhds hpos)).filter_mono inf_le_left).mono fun x hx => hx.le
    obtain ⟨x, hxK, hmax⟩ := hf.continuousOn.exists_isMaxOn' hK hk₀ hc
    exact ⟨f x, ⟨x, hxK, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  · push Not at h
    exact ⟨f 0, ⟨0, h0, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; rw [hf0]; exact h y hy⟩

private lemma waveNumbers_closed (periodic : Bool) : IsClosed (waveNumbers periodic) := by
  cases periodic
  · simp [waveNumbers]
  · have h := ((isClosedMap_smul₀ (2 * Real.pi)).comp
      Int.isClosedEmbedding_coe_real.isClosedMap).isClosed_range
    simpa [waveNumbers, Function.comp_def, smul_eq_mul] using h

private lemma zero_mem_waveNumbers (periodic : Bool) : (0 : ℝ) ∈ waveNumbers periodic := by
  cases periodic
  · simp [waveNumbers]
  · exact ⟨0, by simp⟩

private lemma threshold (f : ℝ → ℝ) (K : Set ℝ) (hf0 : f 0 = 0) (c : ℝ) (hc : 0 < c) (m : ℝ)
    (hm : IsGreatest (f '' K) m) :
    ((∀ k ∈ K, k ≠ 0 → f k < c) ↔ m < c) ∧ (m = c → ∃ k ∈ K, k ≠ 0 ∧ f k = c) := by
  obtain ⟨⟨k₀, hk₀, rfl⟩, hub⟩ := hm
  refine ⟨⟨fun h => ?_, fun h k hk _ => lt_of_le_of_lt (hub ⟨k, hk, rfl⟩) h⟩,
    fun h => ⟨k₀, hk₀, ?_, h⟩⟩
  · by_cases hk : k₀ = 0
    · rw [hk, hf0]
      exact hc
    · exact h k₀ hk₀ hk
  · rintro rfl
    rw [hf0] at h
    linarith

/-! ### Growth rates and stability -/

private lemma modeGrowth_re_im (ρ₀ ζ c₁ η γ μ : ℝ) (W D : ℝ → ℝ) (k : ℝ) :
    (modeGrowth ρ₀ ζ c₁ η γ μ W D k).re = (ρ₀ / ζ * k ^ 2 * (γ / η * W k - μ)) / (1 + D k) ∧
      (modeGrowth ρ₀ ζ c₁ η γ μ W D k).im = -k * c₁ / (1 + D k) := by
  unfold modeGrowth
  rw [Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> ring

private lemma re_neg_iff (ρ₀ ζ c₁ η γ μ : ℝ) (hρ₀ : 0 < ρ₀) (hζ : 0 < ζ) (hη : 0 < η)
    (hγ : 0 < γ) (W D : ℝ → ℝ) (hD : ∀ k, 0 ≤ D k) (k : ℝ) (hk : k ≠ 0) :
    (modeGrowth ρ₀ ζ c₁ η γ μ W D k).re < 0 ↔ W k < μ * η / γ := by
  rw [(modeGrowth_re_im ρ₀ ζ c₁ η γ μ W D k).1, div_lt_iff₀ (by linarith [hD k]), zero_mul,
    lt_div_iff₀ hγ]
  have hpos : 0 < ρ₀ / ζ * k ^ 2 := by positivity
  have e : γ / η * W k - μ = (W k * γ - μ * η) / η := by
    field_simp
  rw [e]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have : 0 ≤ (W k * γ - μ * η) / η := div_nonneg (by linarith) hη.le
    nlinarith [mul_nonneg hpos.le this]
  · intro h
    exact mul_neg_of_pos_of_neg hpos (div_neg_of_neg_of_pos (by linarith) hη)

private lemma re_zero (ρ₀ ζ c₁ η γ μ : ℝ) (hη : 0 < η) (hγ : 0 < γ) (W D : ℝ → ℝ) (k : ℝ)
    (hW : W k = μ * η / γ) : (modeGrowth ρ₀ ζ c₁ η γ μ W D k).re = 0 := by
  rw [(modeGrowth_re_im ρ₀ ζ c₁ η γ μ W D k).1, hW,
    show γ / η * (μ * η / γ) - μ = 0 by field_simp; ring]
  simp

private lemma stable_iff (periodic order noiseless : Bool) (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x) (ρ₀ ζ c₁ η γ μ δ : ℝ) (hρ₀ : 0 < ρ₀) (hζ : 0 < ζ) (hη : 0 < η)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    LinearlyStable (waveNumbers periodic) order noiseless ρ₀ ζ c₁ η γ μ δ φ ↔
      ∀ k ∈ waveNumbers periodic, k ≠ 0 →
        (if noiseless then noiselessWeight (fun k => (kernelFourier φ k).re)
          else noisyWeight δ (fun k => (kernelFourier φ k).re)) k < μ * η / γ := by
  unfold LinearlyStable
  refine forall₂_congr fun k _ => imp_congr_right fun hk => ?_
  have key := fun α' => solves_iff order noiseless φ hφ hφeven ρ₀ ζ c₁ η γ μ δ hρ₀ hζ hη hδ k 1 α'
    one_ne_zero
  rw [← re_neg_iff ρ₀ ζ c₁ η γ μ hρ₀ hζ hη hγ
    (if noiseless then noiselessWeight (fun k => (kernelFourier φ k).re)
      else noisyWeight δ (fun k => (kernelFourier φ k).re))
    (memoryMultiplier order ρ₀ ζ η γ (fun k => (kernelFourier φ k).re))
    (memoryMultiplier_nonneg order ρ₀ ζ η γ hρ₀ hζ hη _) k hk]
  constructor
  · intro h
    exact h _ ((key _).mpr rfl)
  · intro h α' hs
    rw [(key α').mp hs]
    exact h

/-! ### Zero-noise limits -/

private lemma noisyFactor_tendsto (k : ℝ) :
    Tendsto (fun ε : ℝ => (1 - Real.exp (-ε * k ^ 2)) / ε) (𝓝[Set.Ioi 0] 0) (𝓝 (k ^ 2)) := by
  have h : HasDerivAt (fun ε : ℝ => 1 - Real.exp (-ε * k ^ 2))
      (-(Real.exp (-(0 : ℝ) * k ^ 2) * (-1 * k ^ 2))) 0 :=
    (((hasDerivAt_id (0 : ℝ)).neg.mul_const (k ^ 2)).exp).const_sub 1
  rw [show -(Real.exp (-(0 : ℝ) * k ^ 2) * (-1 * k ^ 2)) = k ^ 2 by simp] at h
  refine h.tendsto_slope_zero_right.congr fun ε => ?_
  simp only [smul_eq_mul, zero_add, neg_zero, zero_mul, Real.exp_zero, sub_self, sub_zero]
  ring

private lemma noisyWeight_tendsto_zero (φhat : ℝ → ℝ) (k : ℝ) :
    Tendsto (fun ε : ℝ => noisyWeight ε φhat k) (𝓝[Set.Ioi 0] 0)
      (𝓝 (noiselessWeight φhat k)) := by
  have h := (noisyFactor_tendsto k).mul_const (φhat k ^ 2)
  rw [show k ^ 2 * φhat k ^ 2 = noiselessWeight φhat k by rw [noiselessWeight]; ring] at h
  exact h

private lemma sSup_tendsto (φhat : ℝ → ℝ) (K : Set ℝ) (hK : K.Nonempty)
    (hmax : ∀ ε > 0, ∃ m, IsGreatest (noisyWeight ε φhat '' K) m) (M : ℝ)
    (hM : IsLUB (noiselessWeight φhat '' K) M) :
    Tendsto (fun ε : ℝ => sSup (noisyWeight ε φhat '' K)) (𝓝[Set.Ioi 0] 0) (𝓝 M) := by
  have hpos : ∀ᶠ ε in 𝓝[Set.Ioi 0] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨_, ⟨k, hk, rfl⟩, hak, -⟩ := hM.exists_between ha
    filter_upwards [hpos, (noisyWeight_tendsto_zero φhat k).eventually (lt_mem_nhds hak)]
      with ε hε hlt
    obtain ⟨m, hm⟩ := hmax ε hε
    exact lt_of_lt_of_le hlt (le_csSup ⟨m, hm.2⟩ ⟨k, hk, rfl⟩)
  · filter_upwards [hpos] with ε hε
    refine lt_of_le_of_lt (csSup_le (hK.image _) ?_) hb
    rintro _ ⟨k, hk, rfl⟩
    exact (noisyWeight_le ε hε φhat k).trans (hM.1 ⟨k, hk, rfl⟩)

private lemma sSup_tendsto_atTop (φhat : ℝ → ℝ) (K : Set ℝ)
    (hmax : ∀ ε > 0, ∃ m, IsGreatest (noisyWeight ε φhat '' K) m)
    (hM : ¬ BddAbove (noiselessWeight φhat '' K)) :
    Tendsto (fun ε : ℝ => sSup (noisyWeight ε φhat '' K)) (𝓝[Set.Ioi 0] 0) atTop := by
  have hpos : ∀ᶠ ε in 𝓝[Set.Ioi 0] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨_, ⟨k, hk, rfl⟩, hbk⟩ := not_bddAbove_iff.mp hM b
  filter_upwards [hpos, (noisyWeight_tendsto_zero φhat k).eventually (lt_mem_nhds hbk)]
    with ε hε hlt
  obtain ⟨m, hm⟩ := hmax ε hε
  exact hlt.le.trans (le_csSup ⟨m, hm.2⟩ ⟨k, hk, rfl⟩)

/-- **Linear stability of a uniform SPP density among obstacles.** Linearize the
one-dimensional SPP equation in `sppResidual` at the constant `ρ₀`, substituting the
prerequisite's `noisyApproximation` or `noiselessApproximation`. The first variation
is the equation in `linearizedResidual`, and a nonzero plane wave solves it exactly
at the stated dispersion relation. The obstacle variation explicitly produces the
second-order memory multiplier `ρ₀γ²k⁴φ̂(k)²/(ζη)`; first order removes the `γ²` terms.
The source's dispersion relation (34) has `k²` in place of `k⁴` in this multiplier; `k⁴` is what
substituting the source's own `ρ̂_f` into its equation for `ρ̂_g` gives, and is derived here.
The quadratic spatial correction has zero first variation at the constant state.
No unproved prerequisite result is assumed.

The real kernel is even and integrable in the coordinate `x ↦ single 0 x`.
The Fourier normalization is `φ̂(k) = ∫ exp(-ikx) φ(x) dx`. In the periodic case,
whole-line convolution on periodic perturbations represents convolution with the
periodized kernel, and the wave numbers are `2πℤ`. All of `ρ₀, ζ, η, γ, μ, δ` are
positive. First variations and differential equations are pointwise on space-time;
complexification means varying real and imaginary components separately.

Stability means strict decay of each nonzero allowed mode, excluding the conserved
zero mode. The noisy weight attains a finite maximum on both wave-number sets:
its continuity and decay at infinity follow from integrability and the
Riemann–Lebesgue lemma, and it is nonnegative with value zero at the origin.
Only the noiseless maximum clauses require an attainment hypothesis, since
integrability alone does not control the factor `k²`. Equality at the threshold
has a nonzero neutral mode. Nonnegative memory changes the growth rates but not
the stability criterion. Noise reduces the weight; its right-sided zero-noise
limit yields the noiseless growth rates and stability criteria at both orders.
The noisy maxima and their critical self-repulsion values converge to the finite
noiseless supremum and its scaled value, when that supremum exists; both diverge
to infinity when the noiseless weight is unbounded above.

Source: P. Aceves-Sanchez, P. Degond, E. E. Keaveny, A. Manhart,
S. Merino-Aceituno and D. Peurichard, "Large-scale dynamics of self-propelled particles
moving through obstacles: model derivation and pattern formation", Bulletin of Mathematical
Biology 82 (2020), 129, Proposition 1(i–ii) and Corollary 2,
https://doi.org/10.1007/s11538-020-00805-z. -/
public theorem uniform_spp_linear_stability
    (periodic : Bool) (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x)
    (ρ₀ ζ c₁ η γ μ δ : ℝ)
    (hρ₀ : 0 < ρ₀) (hζ : 0 < ζ) (hη : 0 < η)
    (hγ : 0 < γ) (hμ : 0 < μ) (hδ : 0 < δ) :
    let K := waveNumbers periodic
    let φhat := fun k => (kernelFourier φ k).re
    let Wδ := noisyWeight δ φhat
    let W₀ := noiselessWeight φhat
    let D := fun order => memoryMultiplier order ρ₀ ζ η γ φhat
    let W := fun noiseless : Bool => if noiseless then W₀ else Wδ
    let α := fun order noiseless => modeGrowth ρ₀ ζ c₁ η γ μ (W noiseless) (D order)
    let stable := fun order noiseless =>
      LinearlyStable K order noiseless ρ₀ ζ c₁ η γ μ δ φ
    (∀ k : ℝ, kernelFourier φ k =
      ∫ x : ℝ, Complex.exp (-Complex.I * (k * x : ℝ)) *
        (φ (EuclideanSpace.single 0 x) : ℂ)) ∧
    (∀ k : ℝ, (kernelFourier φ k).im = 0) ∧
    (∀ (order noiseless : Bool) (k : ℝ) (ρ β : ℂ) (x t : ℝ),
      firstVariation (fun q => sppResidual ζ c₁ μ φ
        (obstacleClosure order noiseless η γ δ φ q) q)
        ρ₀ (planeWave ρ k β) x t =
      linearizedResidual ρ₀ ζ c₁ μ φ (planeWave ρ k β)
        (obstacleVariation order noiseless ρ₀ η γ δ φ (planeWave ρ k β)) x t) ∧
    (∀ (order noiseless : Bool) (k : ℝ) (ρ β : ℂ) (x t : ℝ),
      obstacleVariation order noiseless ρ₀ η γ δ φ (planeWave ρ k β) x t =
        ((if noiseless then (-γ / η * k ^ 2 * φhat k : ℝ)
          else (-γ / (η * δ) * (1 - Real.exp (-δ * k ^ 2)) * φhat k : ℝ)) +
          (if order then (γ ^ 2 / η * k ^ 2 * φhat k : ℝ) * β else 0)) *
            planeWave ρ k β x t) ∧
    (∀ (order noiseless : Bool) (k : ℝ) (ρ β : ℂ), ρ ≠ 0 →
      (SolvesLinearized order noiseless ρ₀ ζ c₁ η γ μ δ φ (planeWave ρ k β) ↔
        β = α order noiseless k)) ∧
    (∀ k : ℝ, D true k = ρ₀ * γ ^ 2 / (ζ * η) * k ^ 4 * φhat k ^ 2 ∧
      0 ≤ D true k ∧ D false k = 0) ∧
    (∀ (order noiseless : Bool) (k : ℝ),
      (α order noiseless k).re =
        (ρ₀ / ζ * k ^ 2 * (γ / η * W noiseless k - μ)) / (1 + D order k) ∧
      (α order noiseless k).im = -k * c₁ / (1 + D order k)) ∧
    (∀ order noiseless : Bool, α order noiseless 0 = 0) ∧
    (∃ mδ : ℝ, IsGreatest (Wδ '' K) mδ) ∧
    (∀ (mδ : ℝ), IsGreatest (Wδ '' K) mδ →
      (∀ order : Bool, (stable order false ↔ mδ < μ * η / γ) ∧
        (mδ = μ * η / γ → ∃ k ∈ K, k ≠ 0 ∧
          SolvesLinearized order false ρ₀ ζ c₁ η γ μ δ φ
            (planeWave 1 k (α order false k)) ∧ (α order false k).re = 0))) ∧
    (∀ noiseless : Bool, stable true noiseless ↔ stable false noiseless) ∧
    (∀ k : ℝ, (1 - Real.exp (-δ * k ^ 2)) / δ ≤ k ^ 2 ∧ Wδ k ≤ W₀ k) ∧
    (∀ k : ℝ, Tendsto (fun ε : ℝ => noisyWeight ε φhat k)
      (𝓝[Set.Ioi 0] 0) (𝓝 (W₀ k)) ∧
      (∀ order : Bool, Tendsto (fun ε : ℝ => modeGrowth ρ₀ ζ c₁ η γ μ
        (noisyWeight ε φhat) (D order) k)
        (𝓝[Set.Ioi 0] 0) (𝓝 (α order true k)))) ∧
    (∀ M : ℝ, IsLUB (W₀ '' K) M →
      Tendsto (fun ε : ℝ => sSup (noisyWeight ε φhat '' K))
        (𝓝[Set.Ioi 0] 0) (𝓝 M) ∧
      Tendsto (fun ε : ℝ => γ / η * sSup (noisyWeight ε φhat '' K))
        (𝓝[Set.Ioi 0] 0) (𝓝 (γ / η * M))) ∧
    (¬ BddAbove (W₀ '' K) →
      Tendsto (fun ε : ℝ => sSup (noisyWeight ε φhat '' K))
        (𝓝[Set.Ioi 0] 0) atTop ∧
      Tendsto (fun ε : ℝ => γ / η * sSup (noisyWeight ε φhat '' K))
        (𝓝[Set.Ioi 0] 0) atTop) ∧
    (∀ k : ℝ, (α false true k).re =
      ρ₀ * k ^ 2 / ζ * (γ / η * (k * φhat k) ^ 2 - μ)) ∧
    (∀ (m₀ : ℝ), IsGreatest (W₀ '' K) m₀ →
      (∀ order : Bool, (stable order true ↔ m₀ < μ * η / γ) ∧
        (m₀ = μ * η / γ → ∃ k ∈ K, k ≠ 0 ∧
          SolvesLinearized order true ρ₀ ζ c₁ η γ μ δ φ
            (planeWave 1 k (α order true k)) ∧ (α order true k).re = 0))) ∧
    (∀ order : Bool, stable order true → stable true false ∧ stable false false)
    := by
  dsimp only
  have hK0 := zero_mem_waveNumbers periodic
  have hc : 0 < μ * η / γ := by positivity
  have hmax : ∀ ε > 0, ∃ m, IsGreatest
      (noisyWeight ε (fun k => (kernelFourier φ k).re) '' waveNumbers periodic) m :=
    fun ε hε => exists_isGreatest _
      (by have := phihat_continuous φ hφ; unfold noisyWeight; fun_prop)
      (noisyWeight_tendsto_cocompact φ ε hε) _ (waveNumbers_closed periodic) hK0
      (by simp [noisyWeight])
  have hsolve := fun order noiseless k ρ β hρ =>
    solves_iff order noiseless φ hφ hφeven ρ₀ ζ c₁ η γ μ δ hρ₀ hζ hη hδ k ρ β hρ
  have hstable := fun order noiseless =>
    stable_iff periodic order noiseless φ hφ hφeven ρ₀ ζ c₁ η γ μ δ hρ₀ hζ hη hγ hδ
  have hstab_false : ∀ order : Bool,
      LinearlyStable (waveNumbers periodic) order false ρ₀ ζ c₁ η γ μ δ φ ↔
        ∀ k ∈ waveNumbers periodic, k ≠ 0 →
          noisyWeight δ (fun k => (kernelFourier φ k).re) k < μ * η / γ := by
    intro order
    simpa using hstable order false
  have hstab_true : ∀ order : Bool,
      LinearlyStable (waveNumbers periodic) order true ρ₀ ζ c₁ η γ μ δ φ ↔
        ∀ k ∈ waveNumbers periodic, k ≠ 0 →
          noiselessWeight (fun k => (kernelFourier φ k).re) k < μ * η / γ := by
    intro order
    simpa using hstable order true
  refine ⟨kernelFourier_eq φ, kernelFourier_im φ hφeven,
    fun order noiseless k ρ β x t =>
      firstVar_wave order noiseless φ hφ hφeven ρ₀ ζ c₁ η γ μ δ hδ k ρ β x t,
    fun order noiseless k ρ β x t => ?_, hsolve, fun k => ?_, fun order noiseless k =>
      modeGrowth_re_im ρ₀ ζ c₁ η γ μ _ _ k, fun order noiseless => by simp [modeGrowth],
    hmax δ hδ, fun mδ hm order => ?_, fun noiseless => ?_, fun k => ⟨noisyFactor_le δ hδ k,
      noisyWeight_le δ hδ _ k⟩, fun k => ⟨noisyWeight_tendsto_zero _ k, fun order => ?_⟩,
    fun M hM => ?_, fun hM => ?_, fun k => ?_, fun m₀ hm order => ?_, fun order h => ?_⟩
  · rw [obsVar_wave order noiseless φ hφ hφeven ρ₀ η γ δ hδ k ρ β]
    simp only [planeWave, obsCoeff]
    ring
  · refine ⟨by simp [memoryMultiplier], memoryMultiplier_nonneg true ρ₀ ζ η γ hρ₀ hζ hη _ k,
      by simp [memoryMultiplier]⟩
  · have th := threshold (noisyWeight δ (fun k => (kernelFourier φ k).re)) _
      (by simp [noisyWeight]) _ hc mδ hm
    refine ⟨(hstab_false order).trans th.1, fun h => ?_⟩
    obtain ⟨k, hk, hk0, hWk⟩ := th.2 h
    exact ⟨k, hk, hk0, (hsolve order false k 1 _ one_ne_zero).mpr rfl,
      re_zero ρ₀ ζ c₁ η γ μ hη hγ _ _ k (by simpa using hWk)⟩
  · cases noiseless
    · exact (hstab_false true).trans (hstab_false false).symm
    · exact (hstab_true true).trans (hstab_true false).symm
  · have hcont : Continuous fun w : ℝ => (-Complex.I * ((k * c₁ : ℝ) : ℂ) +
        ((ρ₀ / ζ * k ^ 2 * (γ / η * w - μ) : ℝ) : ℂ)) /
          ((1 + memoryMultiplier order ρ₀ ζ η γ (fun k => (kernelFourier φ k).re) k : ℝ) : ℂ) := by
      fun_prop
    exact (hcont.tendsto _).comp (noisyWeight_tendsto_zero _ k)
  · have h := sSup_tendsto _ _ ⟨0, hK0⟩ hmax M hM
    exact ⟨h, h.const_mul _⟩
  · have h := sSup_tendsto_atTop _ _ hmax hM
    exact ⟨h, h.const_mul_atTop (by positivity)⟩
  · rw [(modeGrowth_re_im ρ₀ ζ c₁ η γ μ _ _ k).1]
    simp only [memoryMultiplier, noiselessWeight, Bool.false_eq_true, ↓reduceIte]
    ring
  · have th := threshold (noiselessWeight (fun k => (kernelFourier φ k).re)) _
      (by simp [noiselessWeight]) _ hc m₀ hm
    refine ⟨(hstab_true order).trans th.1, fun h => ?_⟩
    obtain ⟨k, hk, hk0, hWk⟩ := th.2 h
    exact ⟨k, hk, hk0, (hsolve order true k 1 _ one_ne_zero).mpr rfl,
      re_zero ρ₀ ζ c₁ η γ μ hη hγ _ _ k (by simpa using hWk)⟩
  · have h' := (hstab_true order).mp h
    have hn : ∀ k ∈ waveNumbers periodic, k ≠ 0 →
        noisyWeight δ (fun k => (kernelFourier φ k).re) k < μ * η / γ :=
      fun k hk hk0 => lt_of_le_of_lt (noisyWeight_le δ hδ _ k) (h' k hk hk0)
    exact ⟨(hstab_false true).mpr hn, (hstab_false false).mpr hn⟩

end WantedExt.Biology.UniformSPPLinearStabilityWanted
