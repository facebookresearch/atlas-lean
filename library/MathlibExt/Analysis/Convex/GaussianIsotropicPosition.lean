/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.GaussianBTheorem
public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Isotropic Gaussian positions maximize the Gaussian mass

A set `K` is in isotropic Gaussian position for the parameter `s` when the second-moment matrix of
the Gaussian weight `exp (-π ‖x‖² / s²)` restricted to `K` is a positive multiple of the identity
(`MathlibExt.GeometryOfNumbers.IsGaussIsotropic`). This file proves Proposition 4.3 of Regev and
Stephens-Davidowitz (not read; unverified), which they credit to Bobkov (not read; unverified)
(`MathlibExt.GeometryOfNumbers.gaussMass_image_le_of_isGaussIsotropic`): for a compact, convex,
origin-symmetric body `K` with nonempty interior in isotropic Gaussian position, every linear map
`A` of determinant `1` satisfies `γ_s(A K) ≤ γ_s(K)`.

## Proof

By the change of variables formula, `sⁿ γ_s(A K) = ∫_K exp (-π ‖A x‖² / s²) dx`. Diagonalize
`A* A` in an orthonormal basis `b` with eigenvalues `μᵢ > 0`, `Π μᵢ = det (A* A) = 1`, so that
`‖A x‖² = Σᵢ μᵢ ⟪bᵢ, x⟫²`. The function
`g τ = ∫_K exp (-(π / s²) Σᵢ e^{τ log μᵢ} ⟪bᵢ, x⟫²) dx` is log-concave by the Gaussian (B) theorem
(`MathlibExt.ConvexGeometry.concaveOn_log_integral_exp_neg_diagQuad`); its derivative at `0` is
`-(π / s²) Σᵢ log μᵢ ∫_K e^{-π ‖x‖² / s²} ⟪x, bᵢ⟫² dx = -(π / s²) α Σᵢ log μᵢ = 0` by isotropy.
Hence `g 1 ≤ g 0`, which is the claim.

## References

* S. G. Bobkov, *On Milman's ellipsoids and M-position of convex bodies*, in: Concentration,
  Functional Inequalities and Isoperimetry, Contemp. Math. 545 (2011), Proposition 3.1 (not read;
  unverified).
* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199
  (2024); arXiv:1611.05979v6, Section 4.1, Proposition 4.3 and Theorem 4.5 (not read; unverified).
* D. Cordero-Erausquin, M. Fradelizi, B. Maurey, *The (B) conjecture for the Gaussian measure of
  dilates of symmetric convex sets and related problems*, J. Funct. Anal. 214 (2004), 410–427
  (not read; unverified).
-/

@[expose] public section

open MeasureTheory Real Set Module
open scoped RealInnerProductSpace

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open MathlibExt.ConvexGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Isotropic Gaussian positions maximize the Gaussian mass.** Let $E$ be a real inner product
space of finite dimension $n$, with its standard Lebesgue measure (the unit cube of every
orthonormal basis has volume $1$), and let $s > 0$. Write $\gamma_s(S) = s^{-n} \int_S e^{-\pi
\lVert x \rVert^2 / s^2} \, dx$ for the Gaussian mass of a set $S$ with parameter $s$. A set $K$ is
in isotropic Gaussian position for $s$ when there is $\alpha > 0$ with $\int_K e^{-\pi \lVert x
\rVert^2 / s^2} \langle x, u \rangle \langle x, v \rangle \, dx = \alpha \langle u, v \rangle$ for
all $u, v \in E$, that is, when the second-moment matrix of this Gaussian weight on $K$ is a
positive multiple of the identity. Let $K \subseteq E$ be compact, convex, symmetric about the
origin ($-x \in K$ whenever $x \in K$), with nonempty interior, and in isotropic Gaussian position
for $s$. Then $\gamma_s(AK) \le \gamma_s(K)$ for every linear map $A$ of $E$ with $\det A = 1$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 4.1, Proposition 4.3, which credits it to Bobkov
(not read; unverified). -/
theorem gaussMass_image_le_of_isGaussIsotropic (K : Set E) (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty)
    {s : ℝ} (hs : 0 < s) (hiso : IsGaussIsotropic s K) (A : E ≃L[ℝ] E)
    (hA : LinearMap.det (A : E →ₗ[ℝ] E) = 1) :
    gaussMass s (A '' K) ≤ gaussMass s K := by
  classical
  have hKm : MeasurableSet K := hcomp.measurableSet
  have hpos : volume K ≠ 0 := fun h0 =>
    ((isOpen_interior.measure_pos volume hint).trans_le (measure_mono interior_subset)).ne' h0
  -- Change of variables.
  have hdet : (A : E →L[ℝ] E).det = 1 := hA
  have hcv : gaussMass s (A '' K) = ∫ x in K, (s ^ finrank ℝ E)⁻¹ * gaussWeight s (A x) := by
    unfold gaussMass
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hKm
      (fun x _ => A.hasFDerivAt.hasFDerivWithinAt) A.injective.injOn, hdet, abs_one]
    simp only [one_smul]
  -- Spectral decomposition of `A* A`.
  set T : E →ₗ[ℝ] E := LinearMap.adjoint (A : E →ₗ[ℝ] E) * (A : E →ₗ[ℝ] E) with hT_def
  have hT : T.IsSymmetric := LinearMap.isSymmetric_adjoint_mul_self _
  set b := hT.eigenvectorBasis (rfl : finrank ℝ E = finrank ℝ E) with hb
  set μ := hT.eigenvalues (rfl : finrank ℝ E = finrank ℝ E) with hμ
  have hTb : ∀ i, T (b i) = μ i • b i := fun i => by
    have := hT.apply_eigenvectorBasis (rfl : finrank ℝ E = finrank ℝ E) i
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using this
  have hinner : ∀ x y, ⟪T x, y⟫ = ⟪A x, A y⟫ := fun x y => by
    simp [hT_def, LinearMap.adjoint_inner_left]
  have hμpos : ∀ i, 0 < μ i := fun i => by
    have h1 : ⟪T (b i), b i⟫ = μ i := by
      rw [hTb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    have h2 : ⟪T (b i), b i⟫ = ‖A (b i)‖ ^ 2 := by rw [hinner, real_inner_self_eq_norm_sq]
    have h3 : A (b i) ≠ 0 := fun h =>
      b.orthonormal.ne_zero i (A.injective (by rw [h, map_zero]))
    rw [← h1, h2]
    exact pow_pos (norm_pos_iff.2 h3) 2
  have hnormA : ∀ x, ‖A x‖ ^ 2 = ∑ i, μ i * ⟪b i, x⟫ ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, ← hinner, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT, hTb, real_inner_smul_right, real_inner_comm (b i) x]
    ring
  have hnorm : ∀ x, ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫ ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (b i) x]
    ring
  have hdetT : LinearMap.det T = 1 := by
    have h1 := LinearMap.normDet_sq (A : E →ₗ[ℝ] E)
    rw [LinearMap.normDet_eq_norm_det, hA] at h1
    simp only [norm_one, one_pow, RCLike.ofReal_one] at h1
    rw [hT_def, Module.End.mul_eq_comp, ← h1]
  have hprod : ∏ i, μ i = 1 := by
    have h2 := hT.det_eq_prod_eigenvalues (rfl : finrank ℝ E = finrank ℝ E)
    rw [hdetT] at h2
    simpa using h2.symm
  have hsum : ∑ i, log (μ i) = 0 := by
    rw [← Real.log_prod (fun i _ => (hμpos i).ne'), hprod, log_one]
  -- The diagonal path.
  set c : ℝ := π / s ^ 2 with hc_def
  have hc : 0 ≤ c := by positivity
  have e1 : ∀ x, gaussWeight s (A x) =
      exp (-diagQuad b (fun i => c * exp (1 * log (μ i))) x) := fun x => by
    have : diagQuad b (fun i => c * exp (1 * log (μ i))) x = c * ‖A x‖ ^ 2 := by
      rw [hnormA, Finset.mul_sum]
      simp only [diagQuad, one_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [exp_log (hμpos i)]
      ring
    rw [this, gaussWeight, hc_def]
    congr 1
    ring
  have e0 : ∀ x, gaussWeight s x = exp (-diagQuad b (fun _ => c) x) := fun x => by
    have : diagQuad b (fun _ => c) x = c * ‖x‖ ^ 2 := by
      rw [hnorm, Finset.mul_sum]
      rfl
    rw [this, gaussWeight, hc_def]
    congr 1
    ring
  obtain ⟨α, -, hα⟩ := hiso
  have h0 : ∫ x in K, diagQuad b (fun i => log (μ i) * c) x * exp (-diagQuad b (fun _ => c) x)
      = 0 := by
    have hrw : ∀ x, diagQuad b (fun i => log (μ i) * c) x * exp (-diagQuad b (fun _ => c) x) =
        ∑ i, c * log (μ i) * (gaussWeight s x * (⟪x, b i⟫ * ⟪x, b i⟫)) := fun x => by
      rw [← e0 x]
      simp only [diagQuad]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (b i) x]
      ring
    simp only [hrw]
    calc ∫ x in K, ∑ i, c * log (μ i) * (gaussWeight s x * (⟪x, b i⟫ * ⟪x, b i⟫))
        = ∑ i, ∫ x in K, c * log (μ i) * (gaussWeight s x * (⟪x, b i⟫ * ⟪x, b i⟫)) :=
          integral_finsetSum _ fun i _ => ContinuousOn.integrableOn_compact hcomp
            (Continuous.continuousOn (by unfold gaussWeight; fun_prop))
      _ = ∑ i, c * log (μ i) * α := Finset.sum_congr rfl fun i _ => by
          rw [integral_const_mul, hα, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
          ring
      _ = c * α * ∑ i, log (μ i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hsum, mul_zero]
  have hB := integral_exp_neg_diagQuad_le_of_deriv_zero hconv hcomp hsymm hpos b
    (a := fun _ => c) (fun _ => hc) (fun i => log (μ i)) h0 zero_le_one
  rw [hcv]
  unfold gaussMass
  rw [integral_const_mul, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show (fun x => gaussWeight s (A x)) =
      fun x => exp (-diagQuad b (fun i => c * exp (1 * log (μ i))) x) from funext e1,
    show (fun x => gaussWeight s x) = fun x => exp (-diagQuad b (fun _ => c) x) from funext e0]
  exact hB

end MathlibExt.GeometryOfNumbers
