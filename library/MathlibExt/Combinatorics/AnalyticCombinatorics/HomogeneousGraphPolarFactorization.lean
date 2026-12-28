/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The angular form of a homogeneous complex graph

This module proves that for a smooth map $\eta : \mathbb{R}^{n+1} \setminus \{0\} \to
\mathbb{R}^{n+1}$ that is positively homogeneous of degree $1$, the pullback of the complex
coordinate volume form along $\Phi(t, \theta) = \eta(t\theta) + i t\theta$ factors as
$t^n \, dt \wedge \sigma$, where $\sigma$ is a continuous complex $n$-form on the unit sphere
$S^n$ with integrable coefficient relative to spherical area measure.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
  expanded second edition (§11.3, proof of Lemma 11.37(i), authors' PDF p. 381)][pemantle2024acsv].
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace MathlibExt.Combinatorics

/-- For a map `η : E → E` on `E = ℝ^{n+1}` that is differentiable off zero and positively
homogeneous of degree `1`, its Fréchet derivative is positively homogeneous of degree `0`. -/
private lemma fderiv_smul_eq {n : ℕ}
    {η : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hdiff : ∀ x, x ≠ 0 → DifferentiableAt ℝ η x)
    (hhom : ∀ (r : ℝ), 0 < r → ∀ x, x ≠ 0 → η (r • x) = r • η x)
    {t : ℝ} (ht : 0 < t) {θ : EuclideanSpace ℝ (Fin (n + 1))} (hθ : θ ≠ 0) :
    fderiv ℝ η (t • θ) = fderiv ℝ η θ := by
  have ht_ne : t ≠ 0 := ht.ne'
  have heq : (fun y => η (t • y)) =ᶠ[nhds θ] (fun y => t • η y) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hθ] with y hy
    exact hhom t ht y hy
  have hL : HasFDerivAt (fun y => η (t • y))
      ((fderiv ℝ η (t • θ)).comp (t • ContinuousLinearMap.id ℝ _)) θ :=
    (hdiff (t • θ) (smul_ne_zero ht_ne hθ)).hasFDerivAt.comp θ
      ((hasFDerivAt_id θ).const_smul t)
  have hR : HasFDerivAt (fun y => t • η y) (t • fderiv ℝ η θ) θ :=
    (hdiff θ hθ).hasFDerivAt.const_smul t
  have hfeq := hL.unique (hR.congr_of_eventuallyEq heq)
  apply ContinuousLinearMap.ext
  intro w
  have hw := congrArg (fun L : _ →L[ℝ] _ => L w) hfeq
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at hw
  have hw' := congrArg (fun v => t⁻¹ • v) hw
  simpa [smul_smul, ht_ne] using hw'

/-- The matrix fixing a unit vector `θ` and scaling `θᗮ` by `t ≠ 0` has determinant `t^n`
in dimension `n + 1`, by the Weinstein–Aronszajn identity. -/
private lemma det_radialScale {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin (n + 1))) (hθ : ‖θ‖ = 1) {t : ℝ} (ht : t ≠ 0) :
    (Matrix.of fun i j : Fin (n + 1) =>
      (1 - t) * θ.ofLp i * θ.ofLp j + if i = j then t else 0).det = t ^ n := by
  let A : Matrix (Fin (n + 1)) (Fin 1) ℝ := Matrix.of fun i _ => ((1 - t) / t) * θ.ofLp i
  let B : Matrix (Fin 1) (Fin (n + 1)) ℝ := Matrix.of fun _ j => θ.ofLp j
  have hmat : (Matrix.of fun i j : Fin (n + 1) =>
      (1 - t) * θ.ofLp i * θ.ofLp j + if i = j then t else 0) =
      t • (1 + A * B) := by
    ext i j
    simp only [A, B, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Fintype.sum_unique, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; field_simp [ht]; ring
    · simp only [hij, ↓reduceIte]; field_simp [ht]; ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
  have hnorm_sq : ∑ k : Fin (n + 1), θ.ofLp k ^ 2 = 1 := by
    have h1 : ‖θ‖ ^ 2 = 1 := by rw [hθ, one_pow]
    simpa [EuclideanSpace.norm_sq_eq] using h1
  simp only [A, B, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.of_apply]
  have hsum : ∑ k : Fin (n + 1), θ.ofLp k * (((1 - t) / t) * θ.ofLp k) = (1 - t) / t := by
    calc ∑ k : Fin (n + 1), θ.ofLp k * (((1 - t) / t) * θ.ofLp k)
        = ((1 - t) / t) * ∑ k : Fin (n + 1), θ.ofLp k ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (1 - t) / t := by rw [hnorm_sq, mul_one]
  rw [hsum, pow_succ]
  field_simp [ht]
  ring

/-- In dimension `n + 1`, suppose `η` is smooth off zero and scales linearly under positive
real dilations there. Its value at zero is arbitrary. For `t > 0` and unit `θ`, the pullback
of the complex coordinate volume form by `Φ(t, θ) = η(tθ) + i tθ` is `t^n dt ∧ σ`, where
`σ` is a continuous complex `n`-form on the sphere with finite total variation.

We represent `σ` by its coefficient `a` relative to outward area, so finite variation means
integrability of `a` for spherical area measure. Both sides are evaluated on arbitrary
vectors `(s j, v j)` with `v j` tangent at `θ`. The complex determinant evaluates the pullback;
the real determinant with columns `s j • θ + v j` evaluates `dt` wedged with outward area
(normal first), including on the zero-dimensional sphere.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
expanded second edition (§11.3, proof of Lemma 11.37(i), authors' PDF p. 381)][pemantle2024acsv].
The source uses a finite angular measure on a cone; it does not prove the continuous-form
statement for arbitrary smooth homogeneous graphs. -/
public theorem homogeneousGraph_polarFactorization (n : ℕ)
    (η : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hsmooth : ContDiffOn ℝ ∞ η {0}ᶜ)
    (hhom : ∀ (r : ℝ), 0 < r → ∀ x, x ≠ 0 → η (r • x) = r • η x) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let S := Metric.sphere (0 : E) 1
    let Φ : ℝ × E → Fin (n + 1) → ℂ := fun p i =>
      (η (p.1 • p.2) i : ℂ) + Complex.I * ((p.1 • p.2) i : ℂ)
    ∃ a : S → ℂ, Continuous a ∧ Integrable a volume.toSphere ∧
      ∀ (t : ℝ), 0 < t → ∀ (θ : S) (s : Fin (n + 1) → ℝ) (v : Fin (n + 1) → E),
        (∀ j, inner ℝ θ.val (v j) = 0) →
        (Matrix.of fun i j => fderiv ℝ Φ (t, θ.val) (s j, v j) i).det =
          (t : ℂ) ^ n * a θ * ((Matrix.of fun i j => (s j • θ.val + v j) i).det : ℝ) := by
  intro E S Φ
  have hdiff : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ η x := fun x hx =>
    (hsmooth.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  let M : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun x =>
    Matrix.of fun i k =>
      (fderiv ℝ η x (EuclideanSpace.single k 1) i : ℂ) +
        Complex.I * ((EuclideanSpace.single k (1 : ℝ) : E) i : ℂ)
  let a : S → ℂ := fun θ => (M θ.val).det
  have hcont_fderiv : ContinuousOn (fun x : E => fderiv ℝ η x) {0}ᶜ :=
    hsmooth.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have hcont_a : Continuous a := by
    have hmem : ∀ θ : S, θ.val ∈ ({0}ᶜ : Set E) := fun θ => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h0
      have h1 : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.prop
      simp [h0] at h1
    have hcont_M : Continuous (fun θ : S => M θ.val) := by
      refine continuous_matrix fun i k => ?_
      have hfd : Continuous (fun θ : S => fderiv ℝ η θ.val) :=
        hcont_fderiv.comp_continuous continuous_subtype_val hmem
      have hcoord : Continuous (fun θ : S => fderiv ℝ η θ.val (EuclideanSpace.single k 1) i) :=
        (EuclideanSpace.proj i).continuous.comp
          ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single k 1)).continuous.comp hfd)
      exact (Complex.continuous_ofReal.comp hcoord).add continuous_const
    exact hcont_M.matrix_det
  have hint_a : Integrable a volume.toSphere := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    exact hcont_a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)
  refine ⟨a, hcont_a, hint_a, ?_⟩
  intro t ht θ s v hv
  have hθ_norm : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.prop
  have hθ_ne : θ.val ≠ 0 := by
    intro h0; simp [h0] at hθ_norm
  have htθ_ne : t • θ.val ≠ 0 := smul_ne_zero ht.ne' hθ_ne
  -- Compute fderiv ℝ Φ (t, θ.val) (s j, v j) i using the chain rule and homogeneity.
  have hfd_Φ : ∀ j i, fderiv ℝ Φ (t, θ.val) (s j, v j) i =
      (fderiv ℝ η θ.val (s j • θ.val + t • v j) i : ℂ) +
        Complex.I * ((s j • θ.val + t • v j) i : ℂ) := by
    have hsmul : HasFDerivAt (fun p : ℝ × E => p.1 • p.2)
        (t • ContinuousLinearMap.snd ℝ ℝ E +
          (ContinuousLinearMap.fst ℝ ℝ E).smulRight θ.val)
        (t, θ.val) :=
      HasFDerivAt.smul (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, θ.val)))
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, θ.val)))
    let mulI : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℂ ℂ Complex.I).restrictScalars ℝ
    have hcomp_i : ∀ i : Fin (n + 1),
        HasFDerivAt (fun p : ℝ × E => Φ p i)
          (((Complex.ofRealCLM.comp
                ((EuclideanSpace.proj i : E →L[ℝ] ℝ).comp (fderiv ℝ η (t • θ.val)))) +
              (mulI.comp (Complex.ofRealCLM.comp (EuclideanSpace.proj i : E →L[ℝ] ℝ)))).comp
            (t • ContinuousLinearMap.snd ℝ ℝ E +
              (ContinuousLinearMap.fst ℝ ℝ E).smulRight θ.val))
          (t, θ.val) := by
      intro i
      let pi : E →L[ℝ] ℝ := EuclideanSpace.proj i
      have h1 : HasFDerivAt (fun y : E => (η y i : ℂ))
          (Complex.ofRealCLM.comp (pi.comp (fderiv ℝ η (t • θ.val))))
          (t • θ.val) :=
        Complex.ofRealCLM.hasFDerivAt.comp (t • θ.val)
          (pi.hasFDerivAt.comp (t • θ.val) (hdiff (t • θ.val) htθ_ne).hasFDerivAt)
      have h2 : HasFDerivAt (fun y : E => Complex.I * (y i : ℂ))
          (mulI.comp (Complex.ofRealCLM.comp pi))
          (t • θ.val) :=
        mulI.hasFDerivAt.comp (t • θ.val)
          (Complex.ofRealCLM.hasFDerivAt.comp (t • θ.val) pi.hasFDerivAt)
      exact (h1.add h2).comp (t, θ.val) hsmul
    have hpi : HasFDerivAt Φ
        (ContinuousLinearMap.pi fun i =>
          (((Complex.ofRealCLM.comp
                ((EuclideanSpace.proj i : E →L[ℝ] ℝ).comp (fderiv ℝ η (t • θ.val)))) +
              (mulI.comp (Complex.ofRealCLM.comp (EuclideanSpace.proj i : E →L[ℝ] ℝ)))).comp
            (t • ContinuousLinearMap.snd ℝ ℝ E +
              (ContinuousLinearMap.fst ℝ ℝ E).smulRight θ.val)))
        (t, θ.val) := hasFDerivAt_pi.mpr hcomp_i
    intro j i
    rw [hpi.fderiv, fderiv_smul_eq hdiff hhom ht hθ_ne]
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
      mulI]
    change ↑(((fderiv ℝ η θ.val) (t • v j + s j • θ.val)).ofLp i) +
      Complex.I * ↑((t • v j + s j • θ.val).ofLp i) = _
    rw [add_comm (t • v j) (s j • θ.val)]
  -- Factor the Jacobian matrix as M θ.val * B_t.
  let B_t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun k j => (s j • θ.val + t • v j) k
  let B_1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun k j => (s j • θ.val + v j) k
  have hmat_fac : (Matrix.of fun i j => fderiv ℝ Φ (t, θ.val) (s j, v j) i) =
      M θ.val * B_t.map Complex.ofRealHom := by
    ext i j
    rw [Matrix.of_apply, hfd_Φ j i, Matrix.mul_apply]
    set w : E := s j • θ.val + t • v j
    have hw : w = ∑ k : Fin (n + 1), w k • EuclideanSpace.single k (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr w).symm
    have hlin : fderiv ℝ η θ.val w i =
        ∑ k : Fin (n + 1), w k * fderiv ℝ η θ.val (EuclideanSpace.single k 1) i := by
      conv_lhs => rw [hw]
      rw [map_sum]
      simp [map_smul, smul_eq_mul]
    rw [hlin]
    simp only [M, B_t, Matrix.of_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i]
      · simp [w]
      · intro x _ hx
        simp [hx.symm]
      · simp
  -- Factor det B_t = t^n * det B_1 using the radial scaling matrix R_t.
  let R_t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => (1 - t) * θ.val.ofLp i * θ.val.ofLp j + if i = j then t else 0
  have hB_fac : B_t = R_t * B_1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hinner : ∑ k : Fin (n + 1), θ.val.ofLp k * (s j • θ.val + v j).ofLp k = s j := by
      have h0 : ⟪θ.val, s j • θ.val + v j⟫ = s j := by
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hθ_norm, hv j]
        ring
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h0
      simpa [mul_comm] using h0
    simp only [R_t, B_t, B_1, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hpull : ∑ k : Fin (n + 1), (1 - t) * θ.val.ofLp i * θ.val.ofLp k *
        (s j • θ.val + v j).ofLp k =
        (1 - t) * θ.val.ofLp i * ∑ k : Fin (n + 1),
          θ.val.ofLp k * (s j • θ.val + v j).ofLp k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull, hinner]
    change s j * θ.val.ofLp i + t * (v j).ofLp i =
      (1 - t) * θ.val.ofLp i * s j + t * (s j * θ.val.ofLp i + (v j).ofLp i)
    ring
  have hdet_Bt : B_t.det = t ^ n * B_1.det := by
    rw [hB_fac, Matrix.det_mul]
    exact congrArg (· * B_1.det) (det_radialScale θ.val hθ_norm ht.ne')
  rw [hmat_fac, Matrix.det_mul]
  change (M θ.val).det * (Complex.ofRealHom.mapMatrix B_t).det =
    (t : ℂ) ^ n * (M θ.val).det * (B_1.det : ℂ)
  rw [← RingHom.map_det, hdet_Bt]
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

end MathlibExt.Combinatorics
