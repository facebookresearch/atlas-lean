/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Geometry.Urysohn
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# A position of large Gaussian mass for a symmetric convex body

Let `K` be a symmetric convex body of volume one in an `n`-dimensional real inner product space.
Following Regev and Stephens-Davidowitz, we combine Urysohn's inequality with the `ℓℓ*` theorem
of Figiel–Tomczak-Jaegermann, Lewis and Pisier to find a determinant-one map `A` such that the
Gaussian mass of `A K` with parameter `1 / (10 (log n + 2))` is at least `2/3`.

* `lt_ellNorm_innerPolar` (Lemma 4.9): `n / (2π√e) < ℓ_{K°}((A⁻¹)ᵀ)` for every determinant-one
  `A`; it follows from Urysohn's inequality and the bound `Γ(x + 1) > (x / e)^x`.
* `ellNorm_le_two_sqrt_exp_mul` (Corollary 4.10): an `ℓℓ*` bound
  `ℓ_K(A) ℓ_{K°}((A⁻¹)ᵀ) ≤ n (log₂ n + 2) / π` gives `ℓ_K(A) ≤ 2√e (log₂ n + 2)`.
* `one_sub_ellNorm_sq_div_le_gaussMass` (Markov's inequality):
  `1 - ℓ_K(A)² / t² ≤ γ_{1/t}(A⁻¹ K)`.
* `exists_position_gaussMass_ge` (Theorem 4.7 at the parameter `10 (log n + 2)`), assuming the
  conclusion of the `ℓℓ*` theorem; `exists_position_gaussMass_ge_of_log` assumes the weaker bound
  `(5/9) n (log n + 2)` instead.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024, Section 4.1.
-/

@[expose] public section

open MeasureTheory Metric Module Real Set Filter Topology
open scoped RealInnerProductSpace Pointwise

open MathlibExt.GeometryOfNumbers

namespace MathlibExt.ConvexBody

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The inverse of a determinant-one continuous linear equivalence has determinant one. -/
theorem det_symm_eq_one (A : E ≃L[ℝ] E) (hA : LinearMap.det (A : E →ₗ[ℝ] E) = 1) :
    LinearMap.det (A.symm : E →ₗ[ℝ] E) = 1 := by
  have h : (A.symm : E →ₗ[ℝ] E) ∘ₗ (A : E →ₗ[ℝ] E) = LinearMap.id := by
    ext x; simp
  have := congrArg LinearMap.det h
  rwa [LinearMap.det_comp, LinearMap.det_id, hA, mul_one] at this

omit [FiniteDimensional ℝ E] in
/-- The gauge of a preimage under a linear map: `gauge (B ⁻¹' S) x = gauge S (B x)`. -/
theorem gauge_preimage (B : E →L[ℝ] E) (S : Set E) (x : E) :
    gauge (B ⁻¹' S) x = gauge S (B x) := by
  rw [gauge_def', gauge_def']
  simp only [mem_preimage, map_smul]

/-- The polar body of `A⁻¹ K` is the preimage of `K°` under `(A⁻¹)ᵀ`. -/
theorem innerPolar_image_symm (K : Set E) (A : E ≃L[ℝ] E) :
    innerPolar (A.symm '' K) = ((A.symm : E →L[ℝ] E).adjoint) ⁻¹' innerPolar K := by
  ext z
  simp only [innerPolar, mem_ofPred_eq, mem_preimage, forall_mem_image,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Lemma 4.9 of Regev–Stephens-Davidowitz.** For a compact convex symmetric `K` of volume
one with `0` in its interior and a determinant-one `A`,
`n / (2π√e) < ℓ_{K°}((A⁻¹)ᵀ)`, where `n` is the dimension. -/
theorem lt_ellNorm_innerPolar (K : Set E) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (h0 : (0 : E) ∈ interior K) (hvol : volume K = 1)
    (hn : 1 ≤ finrank ℝ E) (A : E ≃L[ℝ] E) (hA : LinearMap.det (A : E →ₗ[ℝ] E) = 1) :
    (finrank ℝ E : ℝ) / (2 * π * √(rexp 1)) <
      ellNorm (innerPolar K) ((A.symm : E →L[ℝ] E).adjoint) := by
  have hn0 : 0 < finrank ℝ E := hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn0
  have hn' : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 hn0
  have hconv' : Convex ℝ (A.symm '' K) := hconv.linear_image (A.symm : E →ₗ[ℝ] E)
  have hcomp' : IsCompact (A.symm '' K) := hcomp.image A.symm.continuous
  have hsymm' : ∀ x ∈ A.symm '' K, -x ∈ A.symm '' K := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hsymm y hy, map_neg _ _⟩
  have h0' : (0 : E) ∈ interior (A.symm '' K) :=
    interior_maximal (image_mono interior_subset)
      (A.symm.toHomeomorph.isOpenMap _ isOpen_interior) ⟨0, h0, A.symm.map_zero⟩
  have hvol' : volume (A.symm '' K) = 1 := by
    rw [Measure.addHaar_image_continuousLinearEquiv, det_symm_eq_one A hA, abs_one,
      ENNReal.ofReal_one, one_mul, hvol]
  have hU := urysohn_gaussian _ hconv' hcomp' hsymm' h0' hn0
  rw [hvol', ENNReal.toReal_one] at hU
  have hell : ellNorm (innerPolar K) ((A.symm : E →L[ℝ] E).adjoint) =
      √(∫ x, gauge (innerPolar (A.symm '' K)) x ^ 2 * rexp (-π * ‖x‖ ^ 2)) := by
    simp only [ellNorm, innerPolar_image_symm, gauge_preimage]
  rw [hell, Real.lt_sqrt (by positivity)]
  refine lt_of_lt_of_le ?_ hU
  have hΓ : 0 < Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hv : (volume (closedBall (0 : E) 1)).toReal =
      √π ^ finrank ℝ E / Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) := by
    rw [InnerProductSpace.volume_closedBall]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal (div_nonneg (by positivity) hΓ.le)
  have hsq : √π ^ finrank ℝ E = π ^ ((finrank ℝ E : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
    ring_nf
  have hx : (0 : ℝ) < (finrank ℝ E : ℝ) / 2 := by positivity
  have hG := rpow_div_exp_one_lt_Gamma_add_one hx
  have ha0 : 0 < (finrank ℝ E : ℝ) / (2 * π * rexp 1) := by positivity
  have haπ : (finrank ℝ E : ℝ) / (2 * π * rexp 1) * π = (finrank ℝ E : ℝ) / 2 / rexp 1 := by
    field_simp
  have h1 : ((finrank ℝ E : ℝ) / (2 * π * rexp 1)) ^ ((finrank ℝ E : ℝ) / 2) <
      1 / (volume (closedBall (0 : E) 1)).toReal := by
    rw [hv, one_div_div, lt_div_iff₀ (by positivity), hsq, ← Real.mul_rpow ha0.le pi_pos.le, haπ]
    exact hG
  have h2 : (finrank ℝ E : ℝ) / (2 * π * rexp 1) <
      (1 / (volume (closedBall (0 : E) 1)).toReal) ^ (2 / (finrank ℝ E : ℝ)) := by
    have := Real.rpow_lt_rpow (by positivity) h1 (by positivity : (0 : ℝ) < 2 / finrank ℝ E)
    rwa [← Real.rpow_mul ha0.le,
      show (finrank ℝ E : ℝ) / 2 * (2 / finrank ℝ E) = 1 by field_simp, Real.rpow_one] at this
  calc ((finrank ℝ E : ℝ) / (2 * π * √(rexp 1))) ^ 2 =
        (finrank ℝ E : ℝ) / (2 * π) * ((finrank ℝ E : ℝ) / (2 * π * rexp 1)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (exp_pos 1).le]
        field_simp
    _ < _ := mul_lt_mul_of_pos_left h2 (by positivity)

/-- From a bound `ℓ_K(A) ℓ_{K°}((A⁻¹)ᵀ) ≤ L` and Lemma 4.9, `ℓ_K(A) ≤ L (2π√e) / n`. -/
theorem ellNorm_le_of_mul_le (K : Set E) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (h0 : (0 : E) ∈ interior K) (hvol : volume K = 1)
    (hn : 1 ≤ finrank ℝ E) (A : E ≃L[ℝ] E) (hA : LinearMap.det (A : E →ₗ[ℝ] E) = 1) {L : ℝ}
    (hL : ellNorm K A * ellNorm (innerPolar K) ((A.symm : E →L[ℝ] E).adjoint) ≤ L) :
    ellNorm K A ≤ L * (2 * π * √(rexp 1)) / finrank ℝ E := by
  have hP := lt_ellNorm_innerPolar K hconv hcomp hsymm h0 hvol hn A hA
  have hn' : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 hn
  have hc : 0 < 2 * π * √(rexp 1) := by positivity
  have hell0 : 0 ≤ ellNorm K A := Real.sqrt_nonneg _
  have h1 : ellNorm K A * ((finrank ℝ E : ℝ) / (2 * π * √(rexp 1))) ≤ L :=
    (mul_le_mul_of_nonneg_left hP.le hell0).trans hL
  rw [le_div_iff₀ hn']
  have := mul_le_mul_of_nonneg_right h1 hc.le
  rwa [mul_assoc, div_mul_cancel₀ _ hc.ne'] at this

/-- **Corollary 4.10 of Regev–Stephens-Davidowitz.** If
`ℓ_K(A) ℓ_{K°}((A⁻¹)ᵀ) ≤ n (log₂ n + 2) / π`, then `ℓ_K(A) ≤ 2√e (log₂ n + 2)`. -/
theorem ellNorm_le_two_sqrt_exp_mul (K : Set E) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (h0 : (0 : E) ∈ interior K) (hvol : volume K = 1)
    (hn : 1 ≤ finrank ℝ E) (A : E ≃L[ℝ] E) (hA : LinearMap.det (A : E →ₗ[ℝ] E) = 1)
    (hL : ellNorm K A * ellNorm (innerPolar K) ((A.symm : E →L[ℝ] E).adjoint) ≤
      finrank ℝ E * (Real.logb 2 (finrank ℝ E) + 2) / π) :
    ellNorm K A ≤ 2 * √(rexp 1) * (Real.logb 2 (finrank ℝ E) + 2) := by
  have h := ellNorm_le_of_mul_le K hconv hcomp hsymm h0 hvol hn A hA hL
  have hn' : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 hn
  have heq : (finrank ℝ E : ℝ) * (Real.logb 2 (finrank ℝ E) + 2) / π * (2 * π * √(rexp 1)) /
      finrank ℝ E = 2 * √(rexp 1) * (Real.logb 2 (finrank ℝ E) + 2) := by
    field_simp
  rwa [heq] at h

/-- **Markov's inequality for the Gaussian mass of a position.** For a compact convex `K` with
`0` in its interior, a linear equivalence `A` and `t > 0`,
`1 - ℓ_K(A)² / t² ≤ γ_{1/t}(A⁻¹ K)`. -/
theorem one_sub_ellNorm_sq_div_le_gaussMass (K : Set E) (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (h0 : (0 : E) ∈ interior K) (A : E ≃L[ℝ] E) {t : ℝ} (ht : 0 < t) :
    1 - ellNorm K A ^ 2 / t ^ 2 ≤ gaussMass (1 / t) (A.symm '' K) := by
  have hK0 : K ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.1 h0
  have hKc : IsClosed K := hcomp.isClosed
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hK0
  have hgcont : Continuous (gauge K) := continuous_gauge hconv hK0
  have hgle : ∀ y, gauge K y ≤ ‖y‖ / r := fun y => by
    have := mul_gauge_le_norm (x := y) hball
    rw [le_div_iff₀ hr]; linarith
  have hiG : Integrable fun x : E =>
      gauge K ((A : E →L[ℝ] E) x) ^ 2 * rexp (-π * ‖x‖ ^ 2) := by
    refine ((integrable_sq_norm_mul_exp_neg_mul_sq_norm (E := E) pi_pos).const_mul
      ((‖(A : E →L[ℝ] E)‖ / r) ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : gauge K ((A : E →L[ℝ] E) x) ≤ ‖(A : E →L[ℝ] E)‖ / r * ‖x‖ := by
      calc gauge K ((A : E →L[ℝ] E) x) ≤ ‖(A : E →L[ℝ] E) x‖ / r := hgle _
        _ ≤ ‖(A : E →L[ℝ] E)‖ * ‖x‖ / r := by
            gcongr; exact (A : E →L[ℝ] E).le_opNorm x
        _ = _ := by ring
    have h2 := pow_le_pow_left₀ (gauge_nonneg _) h1 2
    calc gauge K ((A : E →L[ℝ] E) x) ^ 2 * rexp (-π * ‖x‖ ^ 2)
        ≤ (‖(A : E →L[ℝ] E)‖ / r * ‖x‖) ^ 2 * rexp (-π * ‖x‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hell2 : ellNorm K A ^ 2 = ∫ x : E, gauge K ((A : E →L[ℝ] E) x) ^ 2 *
      rexp (-π * ‖x‖ ^ 2) := by
    simp only [ellNorm]
    exact Real.sq_sqrt (integral_nonneg fun x => by positivity)
  have hS : MeasurableSet (A.symm '' K) := (hcomp.image A.symm.continuous).isClosed.measurableSet
  have hmass : gaussMass (1 / t) (A.symm '' K) =
      ∫ z : E, (A.symm '' K).indicator (fun x => rexp (-π * ‖t • x‖ ^ 2)) (t⁻¹ • z) := by
    rw [Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E)) _ ht.le, smul_eq_mul,
      integral_indicator hS, gaussMass, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gaussWeight, norm_smul, Real.norm_of_nonneg ht.le, one_div, inv_pow, inv_inv]
    congr 2
    rw [div_inv_eq_mul]
    ring
  have hgauss : Integrable fun z : E => rexp (-π * ‖z‖ ^ 2) :=
    integrable_exp_neg_mul_sq_norm pi_pos
  have hone : ∫ z : E, rexp (-π * ‖z‖ ^ 2) = 1 := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm pi_pos, div_self pi_pos.ne', Real.one_rpow]
  have hind : Integrable fun z : E =>
      (A.symm '' K).indicator (fun x => rexp (-π * ‖t • x‖ ^ 2)) (t⁻¹ • z) := by
    refine hgauss.mono' ((Measurable.indicator (by fun_prop) hS).comp
      (measurable_const_smul t⁻¹)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => (exp_pos _).le) _)]
    by_cases hz : t⁻¹ • z ∈ A.symm '' K
    · rw [indicator_of_mem hz, smul_inv_smul₀ ht.ne']
    · rw [indicator_of_notMem hz]; exact (exp_pos _).le
  have hpt : ∀ z : E, rexp (-π * ‖z‖ ^ 2) - (t ^ 2)⁻¹ *
      (gauge K ((A : E →L[ℝ] E) z) ^ 2 * rexp (-π * ‖z‖ ^ 2)) ≤
      (A.symm '' K).indicator (fun x => rexp (-π * ‖t • x‖ ^ 2)) (t⁻¹ • z) := by
    intro z
    have he := exp_pos (-π * ‖z‖ ^ 2)
    by_cases hg : gauge K ((A : E →L[ℝ] E) z) ≤ t
    · have hmem : t⁻¹ • z ∈ A.symm '' K := by
        refine ⟨A (t⁻¹ • z), ?_, by simp⟩
        rw [map_smul]
        have h1 : gauge K (t⁻¹ • A z) ≤ 1 := by
          rw [gauge_smul_of_nonneg (inv_nonneg.2 ht.le), smul_eq_mul, inv_mul_le_one₀ ht]
          exact hg
        have := (gauge_le_one_iff_mem_closure hconv hK0).1 h1
        rwa [hKc.closure_eq] at this
      rw [indicator_of_mem hmem, smul_inv_smul₀ ht.ne']
      have : 0 ≤ (t ^ 2)⁻¹ * (gauge K ((A : E →L[ℝ] E) z) ^ 2 * rexp (-π * ‖z‖ ^ 2)) := by
        positivity
      linarith
    · replace hg := lt_of_not_ge hg
      have h1 : 1 ≤ (t ^ 2)⁻¹ * gauge K ((A : E →L[ℝ] E) z) ^ 2 := by
        rw [← div_eq_inv_mul, one_le_div (by positivity)]
        exact pow_le_pow_left₀ ht.le hg.le 2
      have h2 : 0 ≤ (A.symm '' K).indicator (fun x => rexp (-π * ‖t • x‖ ^ 2)) (t⁻¹ • z) :=
        indicator_nonneg (fun _ _ => (exp_pos _).le) _
      nlinarith [mul_le_mul_of_nonneg_right h1 he.le]
  rw [hmass, hell2]
  calc 1 - (∫ x : E, gauge K ((A : E →L[ℝ] E) x) ^ 2 * rexp (-π * ‖x‖ ^ 2)) / t ^ 2
      = ∫ z : E, (rexp (-π * ‖z‖ ^ 2) - (t ^ 2)⁻¹ *
          (gauge K ((A : E →L[ℝ] E) z) ^ 2 * rexp (-π * ‖z‖ ^ 2))) := by
        rw [integral_sub hgauss (hiG.const_mul _), integral_const_mul, hone]
        ring
    _ ≤ _ := integral_mono (hgauss.sub (hiG.const_mul _)) hind hpt

/-- The numerical inequality `2 √(3e) (log₂ n + 2) ≤ 10 (log n + 2)` for every `n ≥ 1`. -/
theorem two_mul_sqrt_three_mul_exp_mul_le (n : ℕ) (hn : 1 ≤ n) :
    2 * √(3 * rexp 1) * (Real.logb 2 n + 2) ≤ 10 * (Real.log n + 2) := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have he := Real.exp_one_lt_d9
  have hl2 := Real.log_two_gt_d9
  have hs : √(3 * rexp 1) ≤ 2.86 := by
    calc √(3 * rexp 1) ≤ √(2.86 ^ 2) := Real.sqrt_le_sqrt (by norm_num; linarith)
      _ = 2.86 := Real.sqrt_sq (by norm_num)
  rw [Real.logb]
  have hq : Real.log n / Real.log 2 ≤ 1.45 * Real.log n := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hb : 0 ≤ Real.log n / Real.log 2 + 2 := by
    have := div_nonneg hlog (Real.log_nonneg one_le_two)
    linarith
  calc 2 * √(3 * rexp 1) * (Real.log n / Real.log 2 + 2)
      ≤ 2 * 2.86 * (1.45 * Real.log n + 2) := by gcongr
    _ ≤ 10 * (Real.log n + 2) := by nlinarith

/-- **Theorem 4.7 of Regev–Stephens-Davidowitz, at the parameter `10 (log n + 2)`.** Let `K` be a
compact convex symmetric set of volume one with `0` in its interior, in a real inner product space
of dimension `n ≥ 1`. If some determinant-one `A` satisfies the `ℓℓ*` bound
`ℓ_K(A) ℓ_{K°}((A⁻¹)ᵀ) ≤ n (log₂ n + 2) / π`, then some determinant-one position `A' K` has
Gaussian mass `γ_{1/t}(A' K) ≥ 2/3` with `t = revMinkParam n = 10 (log n + 2)`. -/
theorem exists_position_gaussMass_ge (K : Set E) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (h0 : (0 : E) ∈ interior K) (hvol : MeasureTheory.volume K = 1)
    (hn : 1 ≤ finrank ℝ E)
    (hll : ∃ A : E ≃L[ℝ] E, LinearMap.det (A : E →ₗ[ℝ] E) = 1 ∧
      ellNorm K A * ellNorm (innerPolar K) ((A.symm : E →L[ℝ] E).adjoint) ≤
        finrank ℝ E * (Real.logb 2 (finrank ℝ E) + 2) / π) :
    ∃ A : E ≃L[ℝ] E, LinearMap.det (A : E →ₗ[ℝ] E) = 1 ∧
      2 / 3 ≤ gaussMass (1 / revMinkParam (finrank ℝ E)) (A '' K) := by
  obtain ⟨A, hA, hAll⟩ := hll
  refine ⟨A.symm, det_symm_eq_one A hA, ?_⟩
  have hell := ellNorm_le_two_sqrt_exp_mul K hconv hcomp hsymm h0 hvol hn A hA hAll
  have hlog : 0 ≤ Real.log (finrank ℝ E) := Real.log_nonneg (by exact_mod_cast hn)
  have ht : 0 < revMinkParam (finrank ℝ E) := by unfold revMinkParam; linarith
  have hmk := one_sub_ellNorm_sq_div_le_gaussMass K hconv hcomp h0 A ht
  refine le_trans ?_ hmk
  have hnum := two_mul_sqrt_three_mul_exp_mul_le (finrank ℝ E) hn
  have hell0 : 0 ≤ ellNorm K A := Real.sqrt_nonneg _
  have h3 : √3 * ellNorm K A ≤ revMinkParam (finrank ℝ E) := by
    calc √3 * ellNorm K A ≤ √3 * (2 * √(rexp 1) * (Real.logb 2 (finrank ℝ E) + 2)) :=
          mul_le_mul_of_nonneg_left hell (Real.sqrt_nonneg _)
      _ = 2 * √(3 * rexp 1) * (Real.logb 2 (finrank ℝ E) + 2) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; ring
      _ ≤ revMinkParam (finrank ℝ E) := hnum
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h4
  have h5 : ellNorm K A ^ 2 / revMinkParam (finrank ℝ E) ^ 2 ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **Theorem 4.7 of Regev–Stephens-Davidowitz from a weaker `ℓℓ*` bound.** The conclusion of
`exists_position_gaussMass_ge` also holds when the `ℓℓ*` hypothesis is weakened to
`ℓ_K(A) ℓ_{K°}((A⁻¹)ᵀ) ≤ (5/9) n (log n + 2)`. -/
theorem exists_position_gaussMass_ge_of_log (K : Set E) (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hsymm : ∀ x ∈ K, -x ∈ K) (h0 : (0 : E) ∈ interior K)
    (hvol : MeasureTheory.volume K = 1) (hn : 1 ≤ finrank ℝ E)
    (hll : ∃ A : E ≃L[ℝ] E, LinearMap.det (A : E →ₗ[ℝ] E) = 1 ∧
      ellNorm K A * ellNorm (innerPolar K) ((A.symm : E →L[ℝ] E).adjoint) ≤
        (5 / 9) * finrank ℝ E * (Real.log (finrank ℝ E) + 2)) :
    ∃ A : E ≃L[ℝ] E, LinearMap.det (A : E →ₗ[ℝ] E) = 1 ∧
      2 / 3 ≤ gaussMass (1 / revMinkParam (finrank ℝ E)) (A '' K) := by
  obtain ⟨A, hA, hAll⟩ := hll
  refine ⟨A.symm, det_symm_eq_one A hA, ?_⟩
  have hell := ellNorm_le_of_mul_le K hconv hcomp hsymm h0 hvol hn A hA hAll
  have hn' : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 hn
  have hb : (5 / 9) * (finrank ℝ E : ℝ) * (Real.log (finrank ℝ E) + 2) *
      (2 * π * √(rexp 1)) / finrank ℝ E =
      10 / 9 * π * √(rexp 1) * (Real.log (finrank ℝ E) + 2) := by
    field_simp
    ring
  rw [hb] at hell
  have hlog : 0 ≤ Real.log (finrank ℝ E) := Real.log_nonneg (by exact_mod_cast hn)
  have ht : 0 < revMinkParam (finrank ℝ E) := by unfold revMinkParam; linarith
  have hmk := one_sub_ellNorm_sq_div_le_gaussMass K hconv hcomp h0 A ht
  refine le_trans ?_ hmk
  have hell0 : 0 ≤ ellNorm K A := Real.sqrt_nonneg _
  have h2 := pow_le_pow_left₀ hell0 hell 2
  have hsq : (10 / 9 * π * √(rexp 1) * (Real.log (finrank ℝ E) + 2)) ^ 2 =
      100 / 81 * (π ^ 2 * rexp 1) * (Real.log (finrank ℝ E) + 2) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (exp_pos 1).le]
    ring
  rw [hsq] at h2
  have hpe : π ^ 2 * rexp 1 < 27 := by
    have hπ2 : π ^ 2 < 3.1416 ^ 2 := pow_lt_pow_left₀ pi_lt_d4 pi_pos.le two_ne_zero
    calc π ^ 2 * rexp 1 < 3.1416 ^ 2 * 2.7182818286 :=
          mul_lt_mul'' hπ2 Real.exp_one_lt_d9 (by positivity) (exp_pos 1).le
      _ ≤ 27 := by norm_num
  have h5 : ellNorm K A ^ 2 / revMinkParam (finrank ℝ E) ^ 2 ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    unfold revMinkParam
    nlinarith [mul_le_mul_of_nonneg_right hpe.le (sq_nonneg (Real.log (finrank ℝ E) + 2))]
  linarith

end MathlibExt.ConvexBody
