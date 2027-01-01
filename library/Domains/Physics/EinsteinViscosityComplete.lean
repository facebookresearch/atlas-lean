/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Einstein's effective viscosity of a dilute suspension of rigid spheres -/

open Filter Laplacian Matrix MeasureTheory Metric Real Set Topology
open scoped ContDiff Pointwise

namespace WantedExt.Physics

section Helpers

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev σ₁ : Measure (sphere (0 : E3) 1) :=
  (volume : Measure E3).toSphere

private noncomputable abbrev e (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-! ### Section 1: Unit-sphere surface measure and moment integrals -/

private lemma volume_ball_E3 (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure E3) (ball (0 : E3) r) = ENNReal.ofReal (4 / 3 * π * r ^ 3) := by
  have hdim : Module.finrank ℝ E3 = 2 * 1 + 1 := by simp [E3]
  rw [InnerProductSpace.volume_ball_of_dim_odd hdim (0 : E3) r, hdim,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
  congr 1
  norm_num [Nat.doubleFactorial]
  ring

private lemma toSphere_real_univ : σ₁.real univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ]
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [hdim, measureReal_def, volume_ball_E3 1 zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma measurePreserving_sphere_of_linearIsometryEquiv (T : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (fun θ : sphere (0 : E3) 1 =>
      (⟨T θ.1, by simp [T.norm_map, mem_sphere_zero_iff_norm.mp θ.2]⟩ :
        sphere (0 : E3) 1)) σ₁ σ₁ := by
  let f : sphere (0 : E3) 1 → sphere (0 : E3) 1 := fun θ =>
    ⟨T θ.1, by simp [T.norm_map, mem_sphere_zero_iff_norm.mp θ.2]⟩
  have hf_meas : Measurable f :=
    (T.continuous.comp continuous_subtype_val).measurable.subtype_mk
  refine ⟨hf_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hf_meas hs, Measure.toSphere_apply' (volume : Measure E3) hs,
    Measure.toSphere_apply' (volume : Measure E3) (hf_meas hs)]
  congr 1
  have hT_vol : MeasurePreserving (T.toHomeomorph.toMeasurableEquiv) volume volume :=
    T.measurePreserving
  have hpre : T.toHomeomorph.toMeasurableEquiv ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
      Ioo (0 : ℝ) 1 • (Subtype.val '' (f ⁻¹' s)) := by
    ext x
    simp only [mem_preimage, Set.mem_smul, mem_image, Subtype.exists]
    constructor
    · rintro ⟨r, hr, y, ⟨y', hy', hys, rfl⟩, hxy⟩
      refine ⟨r, hr, T.symm y', ⟨T.symm y', by simpa [T.symm.norm_map] using hy', ?_, rfl⟩, ?_⟩
      · simpa [f] using hys
      · apply T.injective
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
        exact hxy
    · rintro ⟨r, hr, y, ⟨y', hy', hys, rfl⟩, rfl⟩
      refine ⟨r, hr, T y', ⟨T y', by simpa [T.norm_map] using hy', hys, rfl⟩, by simp [map_smul]⟩
  rw [← hpre]
  exact hT_vol.measure_preimage_equiv _

private lemma integral_sphere_comp_linearIsometryEquiv
    (T : E3 ≃ₗᵢ[ℝ] E3) (g : E3 → ℝ) :
    ∫ θ : sphere (0 : E3) 1, g (T θ.1) ∂σ₁ = ∫ θ : sphere (0 : E3) 1, g θ.1 ∂σ₁ := by
  let f : sphere (0 : E3) 1 ≃ᵐ sphere (0 : E3) 1 :=
    { toFun := fun θ =>
        ⟨T θ.1, mem_sphere_zero_iff_norm.mpr (by rw [T.norm_map, mem_sphere_zero_iff_norm.mp θ.2])⟩
      invFun := fun θ =>
        ⟨T.symm θ.1, mem_sphere_zero_iff_norm.mpr
          (by rw [T.symm.norm_map, mem_sphere_zero_iff_norm.mp θ.2])⟩
      left_inv := fun θ => by ext; simp
      right_inv := fun θ => by ext; simp
      measurable_toFun := (T.continuous.comp continuous_subtype_val).measurable.subtype_mk
      measurable_invFun := (T.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk }
  have hmp : MeasurePreserving f σ₁ σ₁ := measurePreserving_sphere_of_linearIsometryEquiv T
  exact hmp.integral_comp' (g := fun θ : sphere (0 : E3) 1 => g θ.1)

private noncomputable def negCoordIsometry (i : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x => WithLp.toLp 2 (fun j => if j = i then -x j else x j)
      invFun := fun x => WithLp.toLp 2 (fun j => if j = i then -x j else x j)
      map_add' := fun x y => by ext j; by_cases h : j = i <;> simp [h]; ring
      map_smul' := fun r x => by ext j; by_cases h : j = i <;> simp [h]
      left_inv := fun x => by ext j; by_cases h : j = i <;> simp [h]
      right_inv := fun x => by ext j; by_cases h : j = i <;> simp [h] }
    (fun x => by
      simp only [EuclideanSpace.norm_eq]
      apply le_of_eq
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : j = i <;> simp [h])
    (fun x => by
      simp only [EuclideanSpace.norm_eq]
      apply le_of_eq
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : j = i <;> simp [h])

private noncomputable def swapCoordIsometry (i j : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x => WithLp.toLp 2 (fun k => x (Equiv.swap i j k))
      invFun := fun x => WithLp.toLp 2 (fun k => x (Equiv.swap i j k))
      map_add' := fun x y => by ext k; simp
      map_smul' := fun r x => by ext k; simp
      left_inv := fun x => by ext k; simp
      right_inv := fun x => by ext k; simp }
    (fun x => by
      simp only [EuclideanSpace.norm_eq]
      apply le_of_eq
      congr 1
      exact Equiv.sum_comp (Equiv.swap i j) (fun k => ‖x k‖ ^ 2))
    (fun x => by
      simp only [EuclideanSpace.norm_eq]
      apply le_of_eq
      congr 1
      exact Equiv.sum_comp (Equiv.swap i j) (fun k => ‖x k‖ ^ 2))

private lemma negCoordIsometry_apply (i j : Fin 3) (x : E3) :
    (negCoordIsometry i x) j = if j = i then -x j else x j := rfl

private lemma swapCoordIsometry_apply (i j k : Fin 3) (x : E3) :
    (swapCoordIsometry i j x) k = x (Equiv.swap i j k) := rfl

private lemma integral_sphere_coord (i : Fin 3) :
    ∫ θ : sphere (0 : E3) 1, θ.1 i ∂σ₁ = 0 := by
  have h := integral_sphere_comp_linearIsometryEquiv (negCoordIsometry i) (fun x : E3 => x i)
  have hneg : (fun θ : sphere (0 : E3) 1 => (negCoordIsometry i θ.1) i) =
      fun θ : sphere (0 : E3) 1 => -(θ.1 i) := by
    funext θ; simp [negCoordIsometry_apply]
  rw [hneg, integral_neg] at h
  linarith

private lemma integral_sphere_coord_mul (i j : Fin 3) :
    ∫ θ : sphere (0 : E3) 1, θ.1 i * θ.1 j ∂σ₁ = if i = j then 4 * π / 3 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have heq : ∀ k : Fin 3, ∫ θ : sphere (0 : E3) 1, θ.1 k * θ.1 k ∂σ₁ =
        ∫ θ : sphere (0 : E3) 1, θ.1 i * θ.1 i ∂σ₁ := by
      intro k
      have h := integral_sphere_comp_linearIsometryEquiv (swapCoordIsometry i k)
        (fun x : E3 => x i * x i)
      simpa [swapCoordIsometry_apply] using h
    have hsum : (∑ k : Fin 3, ∫ θ : sphere (0 : E3) 1, θ.1 k * θ.1 k ∂σ₁) = 4 * π := by
      have hint : ∀ k : Fin 3, Integrable (fun θ : sphere (0 : E3) 1 => θ.1 k * θ.1 k) σ₁ := by
        intro k
        have hcont : Continuous (fun θ : sphere (0 : E3) 1 => θ.1 k * θ.1 k) :=
          ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val).mul
            ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hadd : (∑ k : Fin 3, ∫ θ : sphere (0 : E3) 1, θ.1 k * θ.1 k ∂σ₁) =
          ∫ θ : sphere (0 : E3) 1, (∑ k : Fin 3, θ.1 k * θ.1 k) ∂σ₁ := by
        symm
        simp only [Fin.sum_univ_three]
        have h01 : Integrable (fun θ : sphere (0 : E3) 1 =>
            θ.1 0 * θ.1 0 + θ.1 1 * θ.1 1) σ₁ := (hint 0).add (hint 1)
        rw [integral_add h01 (hint 2), integral_add (hint 0) (hint 1)]
      rw [hadd]
      have h1 : (fun θ : sphere (0 : E3) 1 => ∑ k : Fin 3, θ.1 k * θ.1 k) = fun _ => (1 : ℝ) := by
        funext θ
        have hn : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
        have hsq : ‖θ.1‖ ^ 2 = 1 := by rw [hn, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [sq, Real.norm_eq_abs] using hsq
      rw [h1, integral_const, smul_eq_mul, mul_one, toSphere_real_univ]
    have h3 : (∑ k : Fin 3, ∫ θ : sphere (0 : E3) 1, θ.1 k * θ.1 k ∂σ₁) =
        3 * ∫ θ : sphere (0 : E3) 1, θ.1 i * θ.1 i ∂σ₁ := by
      simp_rw [heq]
      simp
    linarith
  · simp only [hij, ↓reduceIte]
    have h := integral_sphere_comp_linearIsometryEquiv (negCoordIsometry i)
      (fun x : E3 => x i * x j)
    have hneg : (fun θ : sphere (0 : E3) 1 => (negCoordIsometry i θ.1) i *
        (negCoordIsometry i θ.1) j) = fun θ : sphere (0 : E3) 1 => -(θ.1 i * θ.1 j) := by
      funext θ
      simp [negCoordIsometry_apply, Ne.symm hij]
    rw [hneg, integral_neg] at h
    linarith

/-! ### Section 2: Einstein's explicit Stokes solution `(u₀, p₀)` -/

private noncomputable def quadForm (E : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : ℝ :=
  ∑ k : Fin 3, ∑ l : Fin 3, E k l * x k * x l

private noncomputable def einsteinU (a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : E3 :=
  toEuclideanLin E x - (5 / 2 * a ^ 3) • ((quadForm E x / ‖x‖ ^ 5) • x) -
    a ^ 5 • ((1 / ‖x‖ ^ 5) • toEuclideanLin E x -
      (5 / 2 : ℝ) • ((quadForm E x / ‖x‖ ^ 7) • x))

private noncomputable def einsteinP (η a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : ℝ :=
  -(5 * η * a ^ 3) * (quadForm E x / ‖x‖ ^ 5)

private lemma contDiffAt_norm_pow_neg {x : E3} (hx : x ≠ 0) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun y : E3 => (‖y‖ ^ m)⁻¹) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖) x := contDiffAt_id.norm ℝ hx
  exact (h1.pow m).inv (pow_ne_zero m (norm_ne_zero_iff.mpr hx))

private lemma contDiff_quadForm (E : Matrix (Fin 3) (Fin 3) ℝ) :
    ContDiff ℝ ∞ (quadForm E) := by
  unfold quadForm
  refine ContDiff.sum (fun k _ => ContDiff.sum (fun l _ => ?_))
  exact (contDiff_const.mul (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff).mul
    (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).contDiff

private lemma contDiffAt_einsteinU (a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) {x : E3} (hx0 : x ≠ 0) :
    ContDiffAt ℝ ∞ (einsteinU a E) x := by
  have hlin : ContDiffAt ℝ ∞ (toEuclideanLin E) x :=
    (toEuclideanLin E).toContinuousLinearMap.contDiff.contDiffAt
  have hq : ContDiffAt ℝ ∞ (quadForm E) x := (contDiff_quadForm E).contDiffAt
  have hr5 : ContDiffAt ℝ ∞ (fun y : E3 => (‖y‖ ^ 5)⁻¹) x := contDiffAt_norm_pow_neg hx0 5
  have hr7 : ContDiffAt ℝ ∞ (fun y : E3 => (‖y‖ ^ 7)⁻¹) x := contDiffAt_norm_pow_neg hx0 7
  have h1 : ContDiffAt ℝ ∞ (fun y : E3 => (quadForm E y / ‖y‖ ^ 5) • y) x := by
    have : (fun y : E3 => (quadForm E y / ‖y‖ ^ 5) • y) =
        fun y => (quadForm E y * (‖y‖ ^ 5)⁻¹) • y := by funext y; simp [div_eq_mul_inv]
    rw [this]
    exact (hq.mul hr5).smul contDiffAt_id
  have h2 : ContDiffAt ℝ ∞ (fun y : E3 => (1 / ‖y‖ ^ 5) • toEuclideanLin E y) x := by
    have : (fun y : E3 => (1 / ‖y‖ ^ 5) • toEuclideanLin E y) =
        fun y => (‖y‖ ^ 5)⁻¹ • toEuclideanLin E y := by funext y; simp [one_div]
    rw [this]
    exact hr5.smul hlin
  have h3 : ContDiffAt ℝ ∞ (fun y : E3 => (quadForm E y / ‖y‖ ^ 7) • y) x := by
    have : (fun y : E3 => (quadForm E y / ‖y‖ ^ 7) • y) =
        fun y => (quadForm E y * (‖y‖ ^ 7)⁻¹) • y := by funext y; simp [div_eq_mul_inv]
    rw [this]
    exact (hq.mul hr7).smul contDiffAt_id
  exact (hlin.sub (h1.const_smul _)).sub ((h2.sub (h3.const_smul _)).const_smul _)

private lemma contDiffAt_einsteinP (η a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) {x : E3} (hx0 : x ≠ 0) :
    ContDiffAt ℝ ∞ (einsteinP η a E) x := by
  have hq : ContDiffAt ℝ ∞ (quadForm E) x := (contDiff_quadForm E).contDiffAt
  have hr5 : ContDiffAt ℝ ∞ (fun y : E3 => (‖y‖ ^ 5)⁻¹) x := contDiffAt_norm_pow_neg hx0 5
  have : einsteinP η a E = fun y => -(5 * η * a ^ 3) * (quadForm E y * (‖y‖ ^ 5)⁻¹) := by
    funext y; simp [einsteinP, div_eq_mul_inv]
  rw [this]
  exact contDiffAt_const.mul (hq.mul hr5)

private lemma contDiffOn_einsteinU {a : ℝ} (ha : 0 < a) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    ContDiffOn ℝ ∞ (einsteinU a E) {x : E3 | a ≤ ‖x‖} := fun _ hx =>
  (contDiffAt_einsteinU a E (norm_pos_iff.mp (lt_of_lt_of_le ha hx))).contDiffWithinAt

private lemma contDiffOn_einsteinP {η a : ℝ} (ha : 0 < a) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    ContDiffOn ℝ ∞ (einsteinP η a E) {x : E3 | a ≤ ‖x‖} := fun _ hx =>
  (contDiffAt_einsteinP η a E (norm_pos_iff.mp (lt_of_lt_of_le ha hx))).contDiffWithinAt

private lemma einsteinU_eq_zero_on_sphere {a : ℝ} (ha : 0 < a) (E : Matrix (Fin 3) (Fin 3) ℝ)
    {x : E3} (hx : ‖x‖ = a) : einsteinU a E x = 0 := by
  ext i
  simp only [einsteinU, hx, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  field_simp [ha.ne']
  ring

private lemma quadForm_abs_le (E : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) :
    |quadForm E x| ≤ (∑ k : Fin 3, ∑ l : Fin 3, |E k l|) * ‖x‖ ^ 2 := by
  unfold quadForm
  calc |∑ k : Fin 3, ∑ l : Fin 3, E k l * x k * x l|
      ≤ ∑ k : Fin 3, |∑ l : Fin 3, E k l * x k * x l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 3, ∑ l : Fin 3, |E k l * x k * x l| :=
        Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k : Fin 3, ∑ l : Fin 3, |E k l| * ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => ?_))
        have hk : |x k| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k
        have hl : |x l| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x l
        rw [abs_mul, abs_mul, sq]
        calc |E k l| * |x k| * |x l| = |E k l| * (|x k| * |x l|) := by ring
          _ ≤ |E k l| * (‖x‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hk hl (abs_nonneg _) (norm_nonneg _))
                (abs_nonneg _)
    _ = (∑ k : Fin 3, ∑ l : Fin 3, |E k l|) * ‖x‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]

private lemma tendsto_einsteinU_sub_cocompact (a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    Tendsto (fun x : E3 => einsteinU a E x - toEuclideanLin E x) (cocompact E3) (𝓝 0) := by
  let Cq : ℝ := ∑ k : Fin 3, ∑ l : Fin 3, |E k l|
  let Ce : ℝ := ‖(toEuclideanLin E).toContinuousLinearMap‖
  let B : ℝ := (5 / 2 * |a| ^ 3 * Cq) + |a| ^ 5 * (Ce + 5 / 2 * Cq)
  have hB : 0 ≤ B := by positivity
  have hbound : ∀ x : E3, 1 ≤ ‖x‖ → ‖einsteinU a E x - toEuclideanLin E x‖ ≤ B / ‖x‖ ^ 2 := by
    intro x hx
    have hpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
    have hq := quadForm_abs_le E x
    have hlin : ‖toEuclideanLin E x‖ ≤ Ce * ‖x‖ :=
      ContinuousLinearMap.le_opNorm (toEuclideanLin E).toContinuousLinearMap x
    have hsub : einsteinU a E x - toEuclideanLin E x =
        -((5 / 2 * a ^ 3) • ((quadForm E x / ‖x‖ ^ 5) • x)) -
        a ^ 5 • ((1 / ‖x‖ ^ 5) • toEuclideanLin E x -
          (5 / 2 : ℝ) • ((quadForm E x / ‖x‖ ^ 7) • x)) := by
      simp only [einsteinU]; abel
    rw [hsub]
    have h1 : ‖(5 / 2 * a ^ 3) • ((quadForm E x / ‖x‖ ^ 5) • x)‖ ≤
        (5 / 2 * |a| ^ 3 * Cq) / ‖x‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2), abs_div, abs_pow, abs_of_pos hpos]
      calc 5 / 2 * |a| ^ 3 * (|quadForm E x| / ‖x‖ ^ 5 * ‖x‖)
          ≤ 5 / 2 * |a| ^ 3 * ((Cq * ‖x‖ ^ 2) / ‖x‖ ^ 5 * ‖x‖) := by gcongr
        _ = (5 / 2 * |a| ^ 3 * Cq) / ‖x‖ ^ 2 := by field_simp [hpos.ne']
    have h2 : ‖(1 / ‖x‖ ^ 5) • toEuclideanLin E x‖ ≤ Ce / ‖x‖ ^ 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_one, abs_pow, abs_of_pos hpos]
      calc 1 / ‖x‖ ^ 5 * ‖toEuclideanLin E x‖ ≤ 1 / ‖x‖ ^ 5 * (Ce * ‖x‖) := by gcongr
        _ = Ce / ‖x‖ ^ 4 := by field_simp [hpos.ne']
    have h3 : ‖(5 / 2 : ℝ) • ((quadForm E x / ‖x‖ ^ 7) • x)‖ ≤ (5 / 2 * Cq) / ‖x‖ ^ 4 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2), abs_div, abs_pow, abs_of_pos hpos]
      calc 5 / 2 * (|quadForm E x| / ‖x‖ ^ 7 * ‖x‖)
          ≤ 5 / 2 * ((Cq * ‖x‖ ^ 2) / ‖x‖ ^ 7 * ‖x‖) := by gcongr
        _ = (5 / 2 * Cq) / ‖x‖ ^ 4 := by field_simp [hpos.ne']
    have hr4 : (Ce + 5 / 2 * Cq) / ‖x‖ ^ 4 ≤ (Ce + 5 / 2 * Cq) / ‖x‖ ^ 2 := by
      have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
      have hpow : ‖x‖ ^ 2 ≤ ‖x‖ ^ 4 := by nlinarith [sq_nonneg ‖x‖]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    have h4 : ‖a ^ 5 • ((1 / ‖x‖ ^ 5) • toEuclideanLin E x -
        (5 / 2 : ℝ) • ((quadForm E x / ‖x‖ ^ 7) • x))‖ ≤ |a| ^ 5 * (Ce + 5 / 2 * Cq) / ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      have htri := norm_sub_le ((1 / ‖x‖ ^ 5) • toEuclideanLin E x)
        ((5 / 2 : ℝ) • ((quadForm E x / ‖x‖ ^ 7) • x))
      have hsum : Ce / ‖x‖ ^ 4 + 5 / 2 * Cq / ‖x‖ ^ 4 = (Ce + 5 / 2 * Cq) / ‖x‖ ^ 4 := by ring
      have hle' : ‖(1 / ‖x‖ ^ 5) • toEuclideanLin E x -
          (5 / 2 : ℝ) • ((quadForm E x / ‖x‖ ^ 7) • x)‖ ≤ (Ce + 5 / 2 * Cq) / ‖x‖ ^ 2 := by
        linarith
      calc |a| ^ 5 * ‖(1 / ‖x‖ ^ 5) • toEuclideanLin E x -
              (5 / 2 : ℝ) • ((quadForm E x / ‖x‖ ^ 7) • x)‖
          ≤ |a| ^ 5 * ((Ce + 5 / 2 * Cq) / ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hle' (by positivity)
        _ = |a| ^ 5 * (Ce + 5 / 2 * Cq) / ‖x‖ ^ 2 := by ring
    calc ‖-((5 / 2 * a ^ 3) • ((quadForm E x / ‖x‖ ^ 5) • x)) -
            a ^ 5 • ((1 / ‖x‖ ^ 5) • toEuclideanLin E x -
              (5 / 2 : ℝ) • ((quadForm E x / ‖x‖ ^ 7) • x))‖
        ≤ ‖-((5 / 2 * a ^ 3) • ((quadForm E x / ‖x‖ ^ 5) • x))‖ +
            ‖a ^ 5 • ((1 / ‖x‖ ^ 5) • toEuclideanLin E x -
              (5 / 2 : ℝ) • ((quadForm E x / ‖x‖ ^ 7) • x))‖ := norm_sub_le _ _
      _ = ‖(5 / 2 * a ^ 3) • ((quadForm E x / ‖x‖ ^ 5) • x)‖ +
            ‖a ^ 5 • ((1 / ‖x‖ ^ 5) • toEuclideanLin E x -
              (5 / 2 : ℝ) • ((quadForm E x / ‖x‖ ^ 7) • x))‖ := by rw [norm_neg]
      _ ≤ (5 / 2 * |a| ^ 3 * Cq) / ‖x‖ ^ 2 + |a| ^ 5 * (Ce + 5 / 2 * Cq) / ‖x‖ ^ 2 :=
            add_le_add h1 h4
      _ = B / ‖x‖ ^ 2 := by simp only [B]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun x : E3 => B / ‖x‖ ^ 2) ?_ ?_
  · filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [norm_norm]
    exact hbound x hx
  · have hinv : Tendsto (fun x : E3 => B / ‖x‖ ^ 2) (cocompact E3) (𝓝 0) := by
      have hsq : Tendsto (fun x : E3 => ‖x‖ ^ 2) (cocompact E3) atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop
      simpa using tendsto_const_nhds.div_atTop hsq
    exact hinv

private lemma tendsto_einsteinP_cocompact (η a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    Tendsto (einsteinP η a E) (cocompact E3) (𝓝 0) := by
  let Cq : ℝ := ∑ k : Fin 3, ∑ l : Fin 3, |E k l|
  let B : ℝ := 5 * |η| * |a| ^ 3 * Cq
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun x : E3 => B / ‖x‖ ^ 3) ?_ ?_
  · filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with x hx
    have hpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
    have hq := quadForm_abs_le E x
    rw [norm_norm, Real.norm_eq_abs, einsteinP, abs_mul, abs_neg, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_div, abs_pow, abs_of_pos hpos]
    calc 5 * |η| * |a| ^ 3 * (|quadForm E x| / ‖x‖ ^ 5)
        ≤ 5 * |η| * |a| ^ 3 * ((Cq * ‖x‖ ^ 2) / ‖x‖ ^ 5) := by gcongr
      _ = B / ‖x‖ ^ 3 := by simp only [B]; field_simp [hpos.ne']
  · have hcube : Tendsto (fun x : E3 => ‖x‖ ^ 3) (cocompact E3) atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_norm_cocompact_atTop
    simpa using tendsto_const_nhds.div_atTop hcube

/-! ### Section 2b: Derivatives, Stokes equations, traction, and stresslet of `(u₀, p₀)` -/

private lemma hasFDerivAt_norm_sq_E3 (x : E3) :
    HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have heq : (fun t : E3 => inner ℝ (id t) (id t)) = (fun y : E3 => ‖y‖ ^ 2) := by
    ext y; exact real_inner_self_eq_norm_sq y
  rw [heq] at h
  convert h using 1
  ext v
  simp [two_smul, real_inner_comm]

private lemma hasFDerivAt_norm_E3 {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x (hasFDerivAt_norm_sq_E3 x)
  have heq : ((fun t : ℝ => Real.sqrt t) ∘ fun y : E3 => ‖y‖ ^ 2) = (fun y : E3 => ‖y‖) := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hsqrt
  convert hsqrt using 1
  ext v
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [Real.sqrt_sq (norm_nonneg x)]
  field_simp [hnorm]

private lemma hasFDerivAt_inv_norm_pow_E3 (n : ℕ) {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => (1 : ℝ) / ‖y‖ ^ n)
      ((-(n : ℝ) / ‖x‖ ^ (n + 2)) • innerSL ℝ x) x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hpow : HasFDerivAt (fun y : E3 => ‖y‖ ^ n)
      (((n : ℝ) * ‖x‖ ^ (n - 1) * ‖x‖⁻¹) • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_norm_E3 hx).pow n
    convert h1 using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hinv := (hasDerivAt_inv (pow_ne_zero n hnorm)).comp_hasFDerivAt x hpow
  have heq : ((fun t : ℝ => t⁻¹) ∘ fun y : E3 => ‖y‖ ^ n) = (fun y : E3 => (1 : ℝ) / ‖y‖ ^ n) := by
    ext y; simp [one_div]
  rw [heq] at hinv
  convert hinv using 1
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hpow_ne : ‖x‖ ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hnorm
    field_simp [hnorm, hpow_ne]
    ring

private lemma toEuclideanLin_apply_E3 (E : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) (i : Fin 3) :
    toEuclideanLin E x i = (E *ᵥ (x : Fin 3 → ℝ)) i := by
  simp [Matrix.toEuclideanLin]

private lemma quadForm_eq_inner (E : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) :
    quadForm E x = inner ℝ x (toEuclideanLin E x) := by
  rw [quadForm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, toEuclideanLin_apply_E3, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma hasFDerivAt_quadForm (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.IsSymm) (x : E3) :
    HasFDerivAt (quadForm E) ((2 : ℝ) • innerSL ℝ (toEuclideanLin E x)) x := by
  have hlin : HasFDerivAt (fun y : E3 => toEuclideanLin E y)
      (toEuclideanLin E).toContinuousLinearMap x :=
    (toEuclideanLin E).toContinuousLinearMap.hasFDerivAt
  have h := (hasFDerivAt_id x).inner ℝ hlin
  have heq : (fun t : E3 => inner ℝ (id t) (toEuclideanLin E t)) = quadForm E := by
    ext y; exact (quadForm_eq_inner E y).symm
  rw [heq] at h
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, LinearMap.coe_toContinuousLinearMap',
    smul_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
  have hsymm : inner ℝ x (toEuclideanLin E v) = inner ℝ (toEuclideanLin E x) v := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      toEuclideanLin_apply_E3, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hkl : E k l = E l k := by
      have := congr_fun (congr_fun hE l) k
      simpa [Matrix.transpose_apply] using this
    rw [hkl]; ring
  rw [hsymm, real_inner_comm v (toEuclideanLin E x)]
  ring

private lemma inner_single_E3 (x : E3) (j : Fin 3) :
    inner ℝ x (EuclideanSpace.single j (1 : ℝ)) = x j := by
  simp [EuclideanSpace.inner_single_right]

private lemma fderiv_coord_E3 {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x)
    (v : E3) (i : Fin 3) :
    fderiv ℝ u x v i = fderiv ℝ (fun y : E3 => u y i) x v := by
  let proj : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := proj.hasFDerivAt.comp x hu.hasFDerivAt
  have heq : fderiv ℝ (fun y : E3 => u y i) x = proj.comp (fderiv ℝ u x) := h.fderiv
  simpa [proj] using congr_arg (fun L : E3 →L[ℝ] ℝ => L v) heq.symm

private lemma laplacian_eq_sum_pderiv_E3 {f : E3 → ℝ} (x : E3) :
    Δ f x = ∑ k : Fin 3,
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

private lemma laplacian_apply_E3 {u : E3 → E3} {x : E3} (hu : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    (Δ u x) i = Δ (fun y : E3 => u y i) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  rw [laplacian_eq_sum_pderiv_E3]
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum : (∑ k : Fin 3, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1)) i =
      ∑ k : Fin 3, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1) i := by
    simp [Finset.sum_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let proj : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
  let post : (E3 →L[ℝ] E3) →L[ℝ] (E3 →L[ℝ] ℝ) := proj.compL ℝ E3 E3 ℝ
  have hfd1 : fderiv ℝ (fun y : E3 => u y i) =ᶠ[𝓝 x] fun y => post (fderiv ℝ u y) := by
    have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
      (hu.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy =>
        hy.differentiableAt (by decide)
    filter_upwards [hdiff] with y hy
    ext v
    exact (fderiv_coord_E3 hy v i).symm
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  rw [hfd1.fderiv_eq]
  have hcomp := (post.hasFDerivAt.comp x hfd2.hasFDerivAt).fderiv
  change (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) i =
    fderiv ℝ (post ∘ fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
  rw [hcomp]
  rfl

private lemma fderiv_fderiv_apply_eq {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x)
    (v w : E3) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fun y : E3 => fderiv ℝ f y w) x v := by
  let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hcomp := (ev.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  change fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (ev ∘ fderiv ℝ f) x v
  rw [hcomp]
  rfl

private lemma laplacian_eq_sum_fderiv_pderiv {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ k : Fin 3,
      fderiv ℝ (fun y : E3 => fderiv ℝ f y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single k 1) := by
  rw [laplacian_eq_sum_pderiv_E3]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact fderiv_fderiv_apply_eq hf _ _

private lemma gradient_apply_E3 {p : E3 → ℝ} {x : E3} (i : Fin 3) :
    gradient p x i = fderiv ℝ p x (EuclideanSpace.single i 1) := by
  rw [← inner_single_E3, inner_gradient_left]

private lemma laplacian_div_norm_pow {f : E3 → ℝ} {x : E3} (n : ℕ) (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 2 f x) :
    Δ (fun y : E3 => f y / ‖y‖ ^ n) x =
      Δ f x / ‖x‖ ^ n -
      2 * (n : ℝ) * (∑ k : Fin 3, fderiv ℝ f x (EuclideanSpace.single k 1) * x k) /
        ‖x‖ ^ (n + 2) +
      (n : ℝ) * ((n : ℝ) - 1) * f x / ‖x‖ ^ (n + 2) := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hinv_c2 : ContDiffAt ℝ 2 (fun y : E3 => (1 : ℝ) / ‖y‖ ^ n) x := by
    have hnorm_c2 : ContDiffAt ℝ 2 (fun y : E3 => ‖y‖) x :=
      contDiffAt_id.norm ℝ hx
    exact contDiffAt_const.div (hnorm_c2.pow n) (pow_ne_zero n hnorm)
  have hg_eq : (fun y : E3 => f y / ‖y‖ ^ n) = f * (fun y : E3 => (1 : ℝ) / ‖y‖ ^ n) := by
    ext y; simp [div_eq_mul_inv]
  have hg_c2 : ContDiffAt ℝ 2 (fun y : E3 => f y / ‖y‖ ^ n) x := by
    rw [hg_eq]; exact hf.mul hinv_c2
  rw [laplacian_eq_sum_fderiv_pderiv hg_c2, laplacian_eq_sum_fderiv_pderiv hf]
  have hterm : ∀ k : Fin 3,
      fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => f z / ‖z‖ ^ n) y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single k 1) =
      fderiv ℝ (fun y : E3 => fderiv ℝ f y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single k 1) / ‖x‖ ^ n -
      2 * (n : ℝ) * fderiv ℝ f x (EuclideanSpace.single k 1) * x k / ‖x‖ ^ (n + 2) -
      (n : ℝ) * f x / ‖x‖ ^ (n + 2) +
      (n : ℝ) * ((n : ℝ) + 2) * f x * x k ^ 2 / ‖x‖ ^ (n + 4) := by
    intro k
    let ek : E3 := EuclideanSpace.single k 1
    have hfirst : (fun y : E3 => fderiv ℝ (fun z => f z / ‖z‖ ^ n) y ek) =ᶠ[𝓝 x]
        fun y : E3 => fderiv ℝ f y ek * ((1 : ℝ) / ‖y‖ ^ n) -
          (n : ℝ) * (f y * y k * ((1 : ℝ) / ‖y‖ ^ (n + 2))) := by
      have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
      have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
        (hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy =>
          hy.differentiableAt (by decide)
      filter_upwards [hne, hdiff] with y hy hfy
      have hprod := hfy.hasFDerivAt.mul (hasFDerivAt_inv_norm_pow_E3 n hy)
      rw [← hg_eq] at hprod
      have := congr_arg (fun L : E3 →L[ℝ] ℝ => L ek) hprod.fderiv
      simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, ek,
        inner_single_E3] at this
      rw [this]; ring
    rw [hfirst.fderiv_eq]
    have hf1 : DifferentiableAt ℝ (fun y : E3 => fderiv ℝ f y ek) x := by
      let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ek
      exact ev.differentiableAt.comp x
        ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    have hf0 : DifferentiableAt ℝ f x := hf.differentiableAt (by decide)
    have hxk : HasFDerivAt (fun y : E3 => y k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
    have hA := hf1.hasFDerivAt.mul (hasFDerivAt_inv_norm_pow_E3 n hx)
    have hB1 := (hf0.hasFDerivAt.mul hxk).mul (hasFDerivAt_inv_norm_pow_E3 (n + 2) hx)
    have hB := hB1.const_mul (n : ℝ)
    have hsub : HasFDerivAt
        (fun y : E3 => fderiv ℝ f y ek * ((1 : ℝ) / ‖y‖ ^ n) -
          (n : ℝ) * (f y * y k * ((1 : ℝ) / ‖y‖ ^ (n + 2)))) _ x := hA.sub hB
    have hval := congr_arg (fun L : E3 →L[ℝ] ℝ => L ek) hsub.fderiv
    simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, ek, inner_single_E3, EuclideanSpace.proj, PiLp.proj_apply,
      EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, Pi.mul_apply] at hval
    rw [hval]
    have hpow : ‖x‖ ^ (n + 2 + 2) = ‖x‖ ^ (n + 4) := by ring
    rw [hpow]
    push_cast
    ring
  simp_rw [hterm]
  have hnorm_sq : ∑ k : Fin 3, x k ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  have hsum_eq :
      ∑ k : Fin 3,
        (fderiv ℝ (fun y : E3 => fderiv ℝ f y (EuclideanSpace.single k 1)) x
            (EuclideanSpace.single k 1) / ‖x‖ ^ n -
          2 * (n : ℝ) * fderiv ℝ f x (EuclideanSpace.single k 1) * x k / ‖x‖ ^ (n + 2) -
          (n : ℝ) * f x / ‖x‖ ^ (n + 2) +
          (n : ℝ) * ((n : ℝ) + 2) * f x * x k ^ 2 / ‖x‖ ^ (n + 4)) =
      (∑ k : Fin 3, fderiv ℝ (fun y : E3 => fderiv ℝ f y (EuclideanSpace.single k 1)) x
          (EuclideanSpace.single k 1)) / ‖x‖ ^ n -
      2 * (n : ℝ) * (∑ k : Fin 3, fderiv ℝ f x (EuclideanSpace.single k 1) * x k) /
        ‖x‖ ^ (n + 2) -
      3 * (n : ℝ) * f x / ‖x‖ ^ (n + 2) +
      (n : ℝ) * ((n : ℝ) + 2) * f x * (∑ k : Fin 3, x k ^ 2) / ‖x‖ ^ (n + 4) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
    push_cast
    ring
  rw [hsum_eq, hnorm_sq]
  have hpow4 : ‖x‖ ^ (n + 4) = ‖x‖ ^ (n + 2) * ‖x‖ ^ 2 := by ring
  rw [hpow4]
  have hpn : ‖x‖ ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) hnorm
  have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm
  field_simp [hpn, hsq]
  ring

private lemma hasFDerivAt_einsteinU_coord (a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.IsSymm)
    {x : E3} (hx : x ≠ 0) (i : Fin 3) :
    fderiv ℝ (fun y : E3 => einsteinU a E y i) x =
      (EuclideanSpace.proj i).comp (toEuclideanLin E).toContinuousLinearMap -
      (5 / 2 * a ^ 3) • (
        (quadForm E x * (1 / ‖x‖ ^ 5)) • EuclideanSpace.proj i +
        (2 * x i * (1 / ‖x‖ ^ 5)) • innerSL ℝ (toEuclideanLin E x) +
        (-(5 : ℝ) * quadForm E x * x i / ‖x‖ ^ 7) • innerSL ℝ x) -
      a ^ 5 • (
        ((1 / ‖x‖ ^ 5) • ((EuclideanSpace.proj i).comp (toEuclideanLin E).toContinuousLinearMap) +
          (-(5 : ℝ) * (toEuclideanLin E x i) / ‖x‖ ^ 7) • innerSL ℝ x) -
        (5 / 2 : ℝ) • (
          (quadForm E x * (1 / ‖x‖ ^ 7)) • EuclideanSpace.proj i +
          (2 * x i * (1 / ‖x‖ ^ 7)) • innerSL ℝ (toEuclideanLin E x) +
          (-(7 : ℝ) * quadForm E x * x i / ‖x‖ ^ 9) • innerSL ℝ x)) := by
  have hEx : HasFDerivAt (fun y : E3 => toEuclideanLin E y i)
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (toEuclideanLin E).toContinuousLinearMap) x :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp x
      (toEuclideanLin E).toContinuousLinearMap.hasFDerivAt
  have hxi : HasFDerivAt (fun y : E3 => y i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have hq := hasFDerivAt_quadForm E hE x
  have hr5 := hasFDerivAt_inv_norm_pow_E3 5 hx
  have hr7 := hasFDerivAt_inv_norm_pow_E3 7 hx
  have hterm1 : HasFDerivAt (fun y : E3 => quadForm E y / ‖y‖ ^ 5 * y i)
      ((quadForm E x * (1 / ‖x‖ ^ 5)) • EuclideanSpace.proj i +
        (2 * x i * (1 / ‖x‖ ^ 5)) • innerSL ℝ (toEuclideanLin E x) +
        (-(5 : ℝ) * quadForm E x * x i / ‖x‖ ^ 7) • innerSL ℝ x) x := by
    have h : HasFDerivAt (fun y : E3 => quadForm E y * (1 / ‖y‖ ^ 5) * y i) _ x :=
      (hq.mul hr5).mul hxi
    have heq : (fun y : E3 => quadForm E y * (1 / ‖y‖ ^ 5) * y i) =
        (fun y : E3 => quadForm E y / ‖y‖ ^ 5 * y i) := by ext y; ring
    rw [heq] at h
    convert h using 1
    ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, Pi.mul_apply]
    norm_num
    ring
  have hterm2 : HasFDerivAt (fun y : E3 => 1 / ‖y‖ ^ 5 * toEuclideanLin E y i)
      ((1 / ‖x‖ ^ 5) • ((EuclideanSpace.proj i).comp (toEuclideanLin E).toContinuousLinearMap) +
        (-(5 : ℝ) * (toEuclideanLin E x i) / ‖x‖ ^ 7) • innerSL ℝ x) x := by
    have h : HasFDerivAt (fun y : E3 => 1 / ‖y‖ ^ 5 * toEuclideanLin E y i) _ x := hr5.mul hEx
    convert h using 1
    ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      innerSL_apply_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    norm_num
    ring
  have hterm3 : HasFDerivAt (fun y : E3 => quadForm E y / ‖y‖ ^ 7 * y i)
      ((quadForm E x * (1 / ‖x‖ ^ 7)) • EuclideanSpace.proj i +
        (2 * x i * (1 / ‖x‖ ^ 7)) • innerSL ℝ (toEuclideanLin E x) +
        (-(7 : ℝ) * quadForm E x * x i / ‖x‖ ^ 9) • innerSL ℝ x) x := by
    have h : HasFDerivAt (fun y : E3 => quadForm E y * (1 / ‖y‖ ^ 7) * y i) _ x :=
      (hq.mul hr7).mul hxi
    have heq : (fun y : E3 => quadForm E y * (1 / ‖y‖ ^ 7) * y i) =
        (fun y : E3 => quadForm E y / ‖y‖ ^ 7 * y i) := by ext y; ring
    rw [heq] at h
    convert h using 1
    ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, Pi.mul_apply]
    norm_num
    ring
  have hfull : HasFDerivAt
      (fun y : E3 => toEuclideanLin E y i - 5 / 2 * a ^ 3 * (quadForm E y / ‖y‖ ^ 5 * y i) -
        a ^ 5 * (1 / ‖y‖ ^ 5 * toEuclideanLin E y i -
          5 / 2 * (quadForm E y / ‖y‖ ^ 7 * y i))) _ x :=
    (hEx.sub (hterm1.const_mul (5 / 2 * a ^ 3))).sub
      ((hterm2.sub (hterm3.const_mul (5 / 2 : ℝ))).const_mul (a ^ 5))
  have heq : (fun y : E3 => einsteinU a E y i) =
      (fun y : E3 => toEuclideanLin E y i - 5 / 2 * a ^ 3 * (quadForm E y / ‖y‖ ^ 5 * y i) -
        a ^ 5 * (1 / ‖y‖ ^ 5 * toEuclideanLin E y i -
          5 / 2 * (quadForm E y / ‖y‖ ^ 7 * y i))) := by
    ext y
    simp only [einsteinU, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [heq]
  exact hfull.fderiv

private lemma fderiv_einsteinU_single (a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.IsSymm)
    {x : E3} (hx : x ≠ 0) (i j : Fin 3) :
    fderiv ℝ (einsteinU a E) x (EuclideanSpace.single j 1) i =
      E i j -
      (5 / 2 * a ^ 3) * (quadForm E x * (if j = i then 1 else 0) / ‖x‖ ^ 5 +
        2 * x i * toEuclideanLin E x j / ‖x‖ ^ 5 -
        5 * quadForm E x * x i * x j / ‖x‖ ^ 7) -
      a ^ 5 * (E i j / ‖x‖ ^ 5 - 5 * toEuclideanLin E x i * x j / ‖x‖ ^ 7 -
        5 / 2 * (quadForm E x * (if j = i then 1 else 0) / ‖x‖ ^ 7 +
          2 * x i * toEuclideanLin E x j / ‖x‖ ^ 7 -
          7 * quadForm E x * x i * x j / ‖x‖ ^ 9)) := by
  have hu_diff : DifferentiableAt ℝ (einsteinU a E) x :=
    (contDiffAt_einsteinU a E hx).differentiableAt (by decide)
  rw [fderiv_coord_E3 hu_diff, hasFDerivAt_einsteinU_coord a E hE hx i]
  have hEj : toEuclideanLin E (EuclideanSpace.single j 1) i = E i j := by
    simp [toEuclideanLin_apply_E3, Matrix.mulVec, dotProduct, EuclideanSpace.single]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', EuclideanSpace.proj, PiLp.proj_apply,
    innerSL_apply_apply, inner_single_E3, smul_eq_mul, hEj,
    EuclideanSpace.single, PiLp.single_apply]
  by_cases hij : j = i
  · subst hij; simp only [↓reduceIte]; ring
  · simp only [hij, Ne.symm hij, ↓reduceIte]; ring

private lemma div_einsteinU_eq_zero (a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.IsSymm)
    (htr : E.trace = 0) {x : E3} (hx : x ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (einsteinU a E) x (EuclideanSpace.single i 1) i = 0 := by
  simp_rw [fderiv_einsteinU_single a E hE hx]
  simp only [↓reduceIte]
  have hsum_tr : ∑ i : Fin 3, E i i = 0 := by simpa [Matrix.trace, Matrix.diag] using htr
  have hsum_q : ∑ i : Fin 3, x i * toEuclideanLin E x i = quadForm E x := by
    rw [quadForm_eq_inner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsum_q' : ∑ i : Fin 3, toEuclideanLin E x i * x i = quadForm E x := by
    rw [← hsum_q]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsum_sq : ∑ i : Fin 3, x i * x i = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h1 : ∑ i : Fin 3, (quadForm E x * 1 / ‖x‖ ^ 5 +
      2 * x i * toEuclideanLin E x i / ‖x‖ ^ 5 -
      5 * quadForm E x * x i * x i / ‖x‖ ^ 7) = 0 := by
    have : ∑ i : Fin 3, (quadForm E x * 1 / ‖x‖ ^ 5 +
        2 * x i * toEuclideanLin E x i / ‖x‖ ^ 5 -
        5 * quadForm E x * x i * x i / ‖x‖ ^ 7) =
        3 * (quadForm E x / ‖x‖ ^ 5) +
        2 * (∑ i : Fin 3, x i * toEuclideanLin E x i) / ‖x‖ ^ 5 -
        5 * quadForm E x * (∑ i : Fin 3, x i * x i) / ‖x‖ ^ 7 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div,
        mul_assoc, ← Finset.mul_sum]
      push_cast; ring
    rw [this, hsum_q, hsum_sq]
    field_simp [hnorm]
    ring
  have h2 : ∑ i : Fin 3, (E i i / ‖x‖ ^ 5 - 5 * toEuclideanLin E x i * x i / ‖x‖ ^ 7 -
      5 / 2 * (quadForm E x * 1 / ‖x‖ ^ 7 + 2 * x i * toEuclideanLin E x i / ‖x‖ ^ 7 -
        7 * quadForm E x * x i * x i / ‖x‖ ^ 9)) = 0 := by
    have : ∑ i : Fin 3, (E i i / ‖x‖ ^ 5 - 5 * toEuclideanLin E x i * x i / ‖x‖ ^ 7 -
        5 / 2 * (quadForm E x * 1 / ‖x‖ ^ 7 + 2 * x i * toEuclideanLin E x i / ‖x‖ ^ 7 -
          7 * quadForm E x * x i * x i / ‖x‖ ^ 9)) =
        (∑ i : Fin 3, E i i) / ‖x‖ ^ 5 -
        5 * (∑ i : Fin 3, toEuclideanLin E x i * x i) / ‖x‖ ^ 7 -
        5 / 2 * (3 * (quadForm E x / ‖x‖ ^ 7) +
          2 * (∑ i : Fin 3, x i * toEuclideanLin E x i) / ‖x‖ ^ 7 -
          7 * quadForm E x * (∑ i : Fin 3, x i * x i) / ‖x‖ ^ 9) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div,
        mul_assoc, ← Finset.mul_sum]
      push_cast; ring
    rw [this, hsum_tr, hsum_q', hsum_q, hsum_sq]
    field_simp [hnorm]
    ring
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_tr, h1, h2]
  ring

private lemma laplacian_linear_E3 (L : E3 →L[ℝ] ℝ) (x : E3) : Δ (fun y : E3 => L y) x = 0 := by
  rw [laplacian_eq_sum_fderiv_pderiv (L.contDiff (n := (2 : WithTop ℕ∞))).contDiffAt]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hconst : (fun y : E3 => fderiv ℝ (fun z => L z) y (EuclideanSpace.single k 1)) =
      fun _ => L (EuclideanSpace.single k 1) := by
    ext y; rw [L.fderiv]
  rw [hconst, fderiv_const_apply]; rfl

private lemma laplacian_quadForm_mul_coord (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.IsSymm)
    (htr : E.trace = 0) (i : Fin 3) (x : E3) :
    Δ (fun y : E3 => quadForm E y * y i) x = 4 * toEuclideanLin E x i := by
  have hqx_c : ContDiff ℝ ∞ (fun y : E3 => quadForm E y * y i) :=
    (contDiff_quadForm E).mul (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  rw [laplacian_eq_sum_fderiv_pderiv (hqx_c.contDiffAt.of_le (by decide))]
  have hterm : ∀ k : Fin 3,
      fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => quadForm E z * z i) y
        (EuclideanSpace.single k 1)) x (EuclideanSpace.single k 1) =
      2 * E k k * x i + 4 * toEuclideanLin E x k * (if k = i then 1 else 0) := by
    intro k
    let ek : E3 := EuclideanSpace.single k 1
    have h1 : (fun y : E3 => fderiv ℝ (fun z => quadForm E z * z i) y ek) =
        fun y : E3 => 2 * toEuclideanLin E y k * y i +
          quadForm E y * (if k = i then 1 else 0) := by
      ext y
      have hprod : HasFDerivAt (fun z : E3 => quadForm E z * z i) _ y :=
        (hasFDerivAt_quadForm E hE y).mul (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
      have := congr_arg (fun L : E3 →L[ℝ] ℝ => L ek) hprod.fderiv
      simp only [add_apply, smul_apply, innerSL_apply_apply, ek, inner_single_E3,
        EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, EuclideanSpace.single] at this
      rw [this]; by_cases hki : k = i <;> simp [hki, eq_comm] <;> ring
    rw [h1]
    have hExk : HasFDerivAt (fun y : E3 => toEuclideanLin E y k)
        ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).comp (toEuclideanLin E).toContinuousLinearMap) x :=
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp x
        (toEuclideanLin E).toContinuousLinearMap.hasFDerivAt
    have hA := (hExk.const_mul (2 : ℝ)).mul (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
    have hB := (hasFDerivAt_quadForm E hE x).mul_const (if k = i then (1 : ℝ) else 0)
    have hAB : HasFDerivAt (fun y : E3 => 2 * toEuclideanLin E y k * y i +
        quadForm E y * (if k = i then 1 else 0)) _ x := hA.add hB
    have hval := congr_arg (fun L : E3 →L[ℝ] ℝ => L ek) hAB.fderiv
    have hEk : toEuclideanLin E ek k = E k k := by
      simp [ek, toEuclideanLin_apply_E3, Matrix.mulVec, dotProduct, EuclideanSpace.single]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', EuclideanSpace.proj, PiLp.proj_apply,
      innerSL_apply_apply, ek, inner_single_E3, smul_eq_mul, hEk,
      EuclideanSpace.single] at hval
    rw [hval]; by_cases hki : k = i <;> simp [hki, eq_comm] <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum_tr : ∑ k : Fin 3, E k k = 0 := by simpa [Matrix.trace, Matrix.diag] using htr
  rw [hsum_tr]
  simp only [mul_zero, zero_mul, zero_add, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma laplacian_einsteinU_eq_grad_einsteinP (η a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ)
    (hE : E.IsSymm) (htr : E.trace = 0) {x : E3} (hx : x ≠ 0) :
    η • Δ (einsteinU a E) x = gradient (einsteinP η a E) x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu_c2 : ContDiffAt ℝ 2 (einsteinU a E) x :=
    (contDiffAt_einsteinU a E hx).of_le (by decide)
  have hp_diff : DifferentiableAt ℝ (einsteinP η a E) x :=
    (contDiffAt_einsteinP η a E hx).differentiableAt (by decide)
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, laplacian_apply_E3 hu_c2 i, gradient_apply_E3 i]
  have hp_fd : fderiv ℝ (einsteinP η a E) x (EuclideanSpace.single i 1) =
      -5 * η * a ^ 3 * (2 * toEuclideanLin E x i / ‖x‖ ^ 5 -
        5 * quadForm E x * x i / ‖x‖ ^ 7) := by
    have hprod : HasFDerivAt (fun y : E3 => -5 * η * a ^ 3 * (quadForm E y * (1 / ‖y‖ ^ 5))) _ x :=
      ((hasFDerivAt_quadForm E hE x).mul
        (hasFDerivAt_inv_norm_pow_E3 5 hx)).const_mul (-5 * η * a ^ 3)
    have heq : (fun y : E3 => -5 * η * a ^ 3 * (quadForm E y * (1 / ‖y‖ ^ 5))) =
        einsteinP η a E := by ext y; simp only [einsteinP]; ring
    rw [heq] at hprod
    have hval := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hprod.fderiv
    simp only [add_apply, smul_apply, innerSL_apply_apply, inner_single_E3, smul_eq_mul,
      Nat.cast_ofNat] at hval
    rw [hval]
    have h52 : (5 : ℕ) + 2 = 7 := rfl
    rw [h52]; ring
  rw [hp_fd]
  -- Decompose `(einsteinU a E · i)` into its four scalar summands
  let f0 : E3 → ℝ := fun y => toEuclideanLin E y i
  let f1 : E3 → ℝ := fun y => (quadForm E y * y i) / ‖y‖ ^ 5
  let f2 : E3 → ℝ := fun y => (toEuclideanLin E y i) / ‖y‖ ^ 5
  let f3 : E3 → ℝ := fun y => (quadForm E y * y i) / ‖y‖ ^ 7
  have hdecomp : (fun y : E3 => einsteinU a E y i) =
      fun y => f0 y - (5 / 2 * a ^ 3) * f1 y - a ^ 5 * (f2 y - (5 / 2 : ℝ) * f3 y) := by
    ext y; simp only [einsteinU, f0, f1, f2, f3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hf0_c2 : ContDiffAt ℝ 2 f0 x :=
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp
      (toEuclideanLin E).toContinuousLinearMap).contDiff.contDiffAt
  have hqx_c2 : ContDiffAt ℝ 2 (fun y : E3 => quadForm E y * y i) x :=
    ((contDiff_quadForm E).mul
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff).contDiffAt.of_le (by decide)
  have hr_c2 : ∀ n : ℕ, ContDiffAt ℝ 2 (fun y : E3 => ‖y‖ ^ n) x := fun n =>
    (contDiffAt_id.norm ℝ hx).pow n
  have hf1_c2 : ContDiffAt ℝ 2 f1 x := hqx_c2.div (hr_c2 5) (pow_ne_zero 5 hnorm)
  have hf2_c2 : ContDiffAt ℝ 2 f2 x := hf0_c2.div (hr_c2 5) (pow_ne_zero 5 hnorm)
  have hf3_c2 : ContDiffAt ℝ 2 f3 x := hqx_c2.div (hr_c2 7) (pow_ne_zero 7 hnorm)
  -- Linearity of `Δ` at `x`
  have hlap_sub : ∀ g₁ g₂ : E3 → ℝ, ContDiffAt ℝ 2 g₁ x → ContDiffAt ℝ 2 g₂ x →
      Δ (fun y => g₁ y - g₂ y) x = Δ g₁ x - Δ g₂ x := by
    intro g₁ g₂ hg₁ hg₂
    rw [laplacian_eq_sum_fderiv_pderiv (hg₁.sub hg₂), laplacian_eq_sum_fderiv_pderiv hg₁,
      laplacian_eq_sum_fderiv_pderiv hg₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    let ek : E3 := EuclideanSpace.single k 1
    have h1 : (fun y => fderiv ℝ (fun z => g₁ z - g₂ z) y ek) =ᶠ[𝓝 x]
        fun y => fderiv ℝ g₁ y ek - fderiv ℝ g₂ y ek := by
      have hd1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g₁ y :=
        (hg₁.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy =>
          hy.differentiableAt (by decide)
      have hd2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g₂ y :=
        (hg₂.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy =>
          hy.differentiableAt (by decide)
      filter_upwards [hd1, hd2] with y hy1 hy2
      rw [fderiv_fun_sub hy1 hy2]; rfl
    rw [h1.fderiv_eq]
    have hfd1 : DifferentiableAt ℝ (fun y => fderiv ℝ g₁ y ek) x :=
      (ContinuousLinearMap.apply ℝ ℝ ek).differentiableAt.comp x
        ((hg₁.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    have hfd2 : DifferentiableAt ℝ (fun y => fderiv ℝ g₂ y ek) x :=
      (ContinuousLinearMap.apply ℝ ℝ ek).differentiableAt.comp x
        ((hg₂.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    rw [fderiv_fun_sub hfd1 hfd2]; rfl
  have hlap_cmul : ∀ (c : ℝ) (g : E3 → ℝ), ContDiffAt ℝ 2 g x →
      Δ (fun y => c * g y) x = c * Δ g x := by
    intro c g hg
    rw [laplacian_eq_sum_fderiv_pderiv (contDiffAt_const.mul hg),
      laplacian_eq_sum_fderiv_pderiv hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    let ek : E3 := EuclideanSpace.single k 1
    have h1 : (fun y => fderiv ℝ (fun z => c * g z) y ek) =ᶠ[𝓝 x]
        fun y => c * fderiv ℝ g y ek := by
      have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
        (hg.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy =>
          hy.differentiableAt (by decide)
      filter_upwards [hd] with y hy
      rw [fderiv_const_mul hy]; rfl
    rw [h1.fderiv_eq]
    have hfd : DifferentiableAt ℝ (fun y => fderiv ℝ g y ek) x :=
      (ContinuousLinearMap.apply ℝ ℝ ek).differentiableAt.comp x
        ((hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    rw [fderiv_const_mul hfd]; rfl
  rw [hdecomp,
    hlap_sub _ _ (hf0_c2.sub (contDiffAt_const.mul hf1_c2))
      (contDiffAt_const.mul (hf2_c2.sub (contDiffAt_const.mul hf3_c2))),
    hlap_sub _ _ hf0_c2 (contDiffAt_const.mul hf1_c2),
    hlap_cmul _ _ hf1_c2,
    hlap_cmul _ _ (hf2_c2.sub (contDiffAt_const.mul hf3_c2)),
    hlap_sub _ _ hf2_c2 (contDiffAt_const.mul hf3_c2),
    hlap_cmul _ _ hf3_c2]
  -- Evaluate each of `Δ f0`, `Δ f1`, `Δ f2`, `Δ f3`
  have hΔf0 : Δ f0 x = 0 :=
    laplacian_linear_E3 ((EuclideanSpace.proj i).comp (toEuclideanLin E).toContinuousLinearMap) x
  have heuler_qx : ∑ k : Fin 3,
      fderiv ℝ (fun y : E3 => quadForm E y * y i) x (EuclideanSpace.single k 1) * x k =
      3 * (quadForm E x * x i) := by
    have hterm : ∀ k : Fin 3,
        fderiv ℝ (fun y : E3 => quadForm E y * y i) x (EuclideanSpace.single k 1) * x k =
        2 * (toEuclideanLin E x k * x k) * x i +
        quadForm E x * (if k = i then x k else 0) := by
      intro k
      have hprod : HasFDerivAt (fun y : E3 => quadForm E y * y i) _ x :=
        (hasFDerivAt_quadForm E hE x).mul (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
      have := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) hprod.fderiv
      simp only [add_apply, smul_apply, innerSL_apply_apply, inner_single_E3,
        EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, EuclideanSpace.single,
        PiLp.single_apply] at this
      rw [this]
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte]; ring
      · simp only [hki, Ne.symm hki, ↓reduceIte]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_q : ∑ k : Fin 3, toEuclideanLin E x k * x k = quadForm E x := by
      rw [quadForm_eq_inner, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
    rw [hsum_q, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have heuler_f0 : ∑ k : Fin 3, fderiv ℝ f0 x (EuclideanSpace.single k 1) * x k = f0 x := by
    have hterm : ∀ k : Fin 3,
        fderiv ℝ f0 x (EuclideanSpace.single k 1) * x k = E i k * x k := by
      intro k
      let L : E3 →L[ℝ] ℝ :=
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (toEuclideanLin E).toContinuousLinearMap
      change fderiv ℝ L x (EuclideanSpace.single k 1) * x k = E i k * x k
      rw [L.fderiv]
      simp [L, toEuclideanLin_apply_E3, Matrix.mulVec, dotProduct, EuclideanSpace.single]
    simp_rw [hterm]
    simp [f0, toEuclideanLin_apply_E3, Matrix.mulVec, dotProduct]
  have hΔf1 : Δ f1 x = 4 * toEuclideanLin E x i / ‖x‖ ^ 5 - 10 * quadForm E x * x i / ‖x‖ ^ 7 := by
    have h := laplacian_div_norm_pow 5 hx hqx_c2
    rw [laplacian_quadForm_mul_coord E hE htr i x, heuler_qx] at h
    change Δ (fun y : E3 => quadForm E y * y i / ‖y‖ ^ 5) x = _
    rw [h]; norm_num; ring
  have hΔf2 : Δ f2 x = 10 * toEuclideanLin E x i / ‖x‖ ^ 7 := by
    have h := laplacian_div_norm_pow 5 hx hf0_c2
    rw [hΔf0, heuler_f0] at h
    change Δ (fun y : E3 => f0 y / ‖y‖ ^ 5) x = _
    rw [h]; dsimp only [f0]; norm_num; ring
  have hΔf3 : Δ f3 x = 4 * toEuclideanLin E x i / ‖x‖ ^ 7 := by
    have h := laplacian_div_norm_pow 7 hx hqx_c2
    rw [laplacian_quadForm_mul_coord E hE htr i x, heuler_qx] at h
    change Δ (fun y : E3 => quadForm E y * y i / ‖y‖ ^ 7) x = _
    rw [h]; norm_num; ring
  rw [hΔf0, hΔf1, hΔf2, hΔf3]
  ring

private lemma uniqueDiffOn_exterior {a : ℝ} (ha : 0 < a) :
    UniqueDiffOn ℝ {x : E3 | a ≤ ‖x‖} := by
  intro x (hx : a ≤ ‖x‖)
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le ha hx
  let H : Set E3 := {y : E3 | 0 ≤ inner ℝ x (y - x)}
  have hH_sub : H ⊆ {y : E3 | a ≤ ‖y‖} := by
    intro y (hy : 0 ≤ inner ℝ x (y - x))
    change a ≤ ‖y‖
    have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have hdecomp : y = x + (y - x) := by abel
      conv_rhs => rw [hdecomp]
      rw [norm_add_sq_real]
      nlinarith [sq_nonneg ‖y - x‖]
    have ha_sq : a ^ 2 ≤ ‖y‖ ^ 2 := le_trans (by nlinarith) hsq
    nlinarith [norm_nonneg y]
  have hxH : x ∈ H := by change 0 ≤ inner ℝ x (x - x); simp
  have hconv : Convex ℝ H := by
    intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hsum
    change 0 ≤ inner ℝ x (c₁ • y₁ + c₂ • y₂ - x)
    have hlin : c₁ • y₁ + c₂ • y₂ - x = c₁ • (y₁ - x) + c₂ • (y₂ - x) := by
      calc c₁ • y₁ + c₂ • y₂ - x = c₁ • y₁ + c₂ • y₂ - (c₁ + c₂) • x := by rw [hsum, one_smul]
        _ = c₁ • (y₁ - x) + c₂ • (y₂ - x) := by module
    rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
    exact add_nonneg (mul_nonneg hc₁ hy₁) (mul_nonneg hc₂ hy₂)
  have hne : (interior H).Nonempty := by
    refine ⟨(2 : ℝ) • x, ?_⟩
    have hopen : IsOpen {y : E3 | 0 < inner ℝ x (y - x)} :=
      isOpen_lt continuous_const (continuous_const.inner (continuous_id.sub continuous_const))
    refine mem_interior.mpr ⟨{y : E3 | 0 < inner ℝ x (y - x)},
      fun y (hy : 0 < inner ℝ x (y - x)) => le_of_lt hy, hopen, ?_⟩
    change 0 < inner ℝ x ((2 : ℝ) • x - x)
    rw [show (2 : ℝ) • x - x = x by module, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos hxpos
  exact (uniqueDiffOn_convex hconv hne x hxH).mono hH_sub

private lemma traction_einsteinU_eq {η a : ℝ} (ha : 0 < a) (E : Matrix (Fin 3) (Fin 3) ℝ)
    (hE : E.IsSymm) (θ : sphere (0 : E3) 1) :
    let K : Set E3 := {x | a ≤ ‖x‖}
    let stress : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
      -(einsteinP η a E x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        η • (Matrix.of fun i j =>
          fderivWithin ℝ (einsteinU a E) K x (EuclideanSpace.single j 1) i +
          fderivWithin ℝ (einsteinU a E) K x (EuclideanSpace.single i 1) j)
    stress (a • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ) =
      (5 * η) • (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) := by
  intro K stress
  have hθnorm : ‖(↑θ : E3)‖ = 1 := by simp
  have hxnorm : ‖a • (↑θ : E3)‖ = a := by
    rw [norm_smul, Real.norm_of_nonneg ha.le, hθnorm, mul_one]
  have hxne : a • (↑θ : E3) ≠ 0 := by
    intro h; rw [h, norm_zero] at hxnorm; linarith
  have hxK : a • (↑θ : E3) ∈ K := by change a ≤ ‖a • (↑θ : E3)‖; rw [hxnorm]
  have hu_diff : DifferentiableAt ℝ (einsteinU a E) (a • (↑θ : E3)) :=
    (contDiffAt_einsteinU a E hxne).differentiableAt (by decide)
  have hfd_eq : fderivWithin ℝ (einsteinU a E) K (a • (↑θ : E3)) =
      fderiv ℝ (einsteinU a E) (a • (↑θ : E3)) :=
    fderivWithin_eq_fderiv ((uniqueDiffOn_exterior ha) _ hxK) hu_diff
  have hq_scale : quadForm E (a • (↑θ : E3)) = a ^ 2 * quadForm E (↑θ : E3) := by
    simp only [quadForm, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hE_scale : ∀ k : Fin 3,
      toEuclideanLin E (a • (↑θ : E3)) k = a * toEuclideanLin E (↑θ : E3) k := by
    intro k; rw [map_smul]; rfl
  have hgrad_at : ∀ i j : Fin 3,
      fderiv ℝ (einsteinU a E) (a • (↑θ : E3)) (EuclideanSpace.single j 1) i =
      5 * toEuclideanLin E (↑θ : E3) i * (↑θ : E3) j -
      5 * quadForm E (↑θ : E3) * (↑θ : E3) i * (↑θ : E3) j := by
    intro i j
    rw [fderiv_einsteinU_single a E hE hxne i j, hxnorm, hq_scale, hE_scale, hE_scale]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [ha.ne']
    ring
  have hp_at : einsteinP η a E (a • (↑θ : E3)) = -5 * η * quadForm E (↑θ : E3) := by
    rw [einsteinP, hxnorm, hq_scale]
    field_simp [ha.ne']
  have hθ_sq : ∑ j : Fin 3, (↑θ : E3) j * (↑θ : E3) j = 1 := by
    have h1 : ∑ j : Fin 3, ‖(↑θ : E3) j‖ ^ 2 = 1 := by
      simpa [hθnorm] using (EuclideanSpace.norm_sq_eq (↑θ : E3)).symm
    calc ∑ j : Fin 3, (↑θ : E3) j * (↑θ : E3) j
        = ∑ j : Fin 3, ‖(↑θ : E3) j‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, sq]
      _ = 1 := h1
  have hθ_q : ∑ j : Fin 3, toEuclideanLin E (↑θ : E3) j * (↑θ : E3) j = quadForm E (↑θ : E3) := by
    rw [quadForm_eq_inner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
  ext i
  simp only [stress, hfd_eq, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Pi.smul_apply, hp_at]
  simp_rw [hgrad_at]
  have hsum : ∑ j : Fin 3,
      (-(-5 * η * quadForm E (↑θ : E3)) * (if i = j then (1 : ℝ) else 0) +
        η * (5 * toEuclideanLin E (↑θ : E3) i * (↑θ : E3) j -
          5 * quadForm E (↑θ : E3) * (↑θ : E3) i * (↑θ : E3) j +
          (5 * toEuclideanLin E (↑θ : E3) j * (↑θ : E3) i -
            5 * quadForm E (↑θ : E3) * (↑θ : E3) j * (↑θ : E3) i))) * (↑θ : E3) j =
      5 * η * quadForm E (↑θ : E3) * (↑θ : E3) i +
      5 * η * toEuclideanLin E (↑θ : E3) i * (∑ j : Fin 3, (↑θ : E3) j * (↑θ : E3) j) +
      5 * η * (∑ j : Fin 3, toEuclideanLin E (↑θ : E3) j * (↑θ : E3) j) * (↑θ : E3) i -
      10 * η * quadForm E (↑θ : E3) * (↑θ : E3) i * (∑ j : Fin 3, (↑θ : E3) j * (↑θ : E3) j) := by
    have hsplit : ∀ j : Fin 3,
        (-(-5 * η * quadForm E (↑θ : E3)) * (if i = j then (1 : ℝ) else 0) +
          η * (5 * toEuclideanLin E (↑θ : E3) i * (↑θ : E3) j -
            5 * quadForm E (↑θ : E3) * (↑θ : E3) i * (↑θ : E3) j +
            (5 * toEuclideanLin E (↑θ : E3) j * (↑θ : E3) i -
              5 * quadForm E (↑θ : E3) * (↑θ : E3) j * (↑θ : E3) i))) * (↑θ : E3) j =
        (if i = j then 5 * η * quadForm E (↑θ : E3) * (↑θ : E3) j else 0) +
        5 * η * toEuclideanLin E (↑θ : E3) i * ((↑θ : E3) j * (↑θ : E3) j) +
        5 * η * (toEuclideanLin E (↑θ : E3) j * (↑θ : E3) j) * (↑θ : E3) i -
        10 * η * quadForm E (↑θ : E3) * (↑θ : E3) i * ((↑θ : E3) j * (↑θ : E3) j) := by
      intro j; split_ifs <;> ring
    simp_rw [hsplit]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum, hθ_sq, hθ_q, toEuclideanLin_apply_E3]
  simp only [Matrix.mulVec, dotProduct]
  ring

private lemma integral_fin3_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Fin 3 → α → ℝ) (hf : ∀ k : Fin 3, Integrable (f k) μ) :
    ∫ x, (∑ k : Fin 3, f k x) ∂μ = ∑ k : Fin 3, ∫ x, f k x ∂μ := by
  simp only [Fin.sum_univ_three]
  have h01 : Integrable (fun x => f 0 x + f 1 x) μ := (hf 0).add (hf 1)
  rw [integral_add h01 (hf 2), integral_add (hf 0) (hf 1)]

private lemma eval_integral_fin3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → Fin 3 → ℝ) (hf : Integrable f μ) (i : Fin 3) :
    (∫ x, f x ∂μ) i = ∫ x, f x i ∂μ := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).integral_comp_comm hf
  simpa using h.symm

private lemma force_einsteinU_eq_zero {η a : ℝ} (E : Matrix (Fin 3) (Fin 3) ℝ) :
    let σ₁ : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere
    a ^ 2 • ∫ θ, ((5 * η) • (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ))) ∂σ₁ = 0 := by
  intro σ₁
  ext i
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  rw [eval_integral_fin3 _
    (Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (HasCompactSupport.of_compactSpace _)) i]
  have hinner : ∫ θ : sphere (0 : E3) 1,
      ((5 * η) • (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ))) i ∂σ₁ = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [integral_const_mul, integral_fin3_sum]
    · simp only [integral_const_mul, show σ₁ = (volume : Measure E3).toSphere from rfl]
      simp only [integral_sphere_coord, mul_zero, Finset.sum_const_zero]
    · intro k
      exact Continuous.integrable_of_hasCompactSupport
        (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [hinner, mul_zero]

private lemma torque_einsteinU_eq_zero {η a : ℝ} (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.IsSymm) :
    let σ₁ : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere
    a ^ 2 • ∫ θ, ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃
      ((5 * η) • (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)))) ∂σ₁ = 0 := by
  intro σ₁
  have hsymm : ∀ j k : Fin 3, E j k = E k j := fun j k => by
    have := congr_fun (congr_fun hE k) j
    simpa [Matrix.transpose_apply] using this
  have hpair : ∀ r s : Fin 3,
      ∫ θ : sphere (0 : E3) 1,
        (↑θ : E3) r * (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) s ∂σ₁ =
      4 * π / 3 * E s r := by
    intro r s
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [integral_fin3_sum]
    · have hterm : ∀ k : Fin 3,
          ∫ θ : sphere (0 : E3) 1, (↑θ : E3) r * (E s k * (↑θ : E3) k) ∂σ₁ =
          E s k * (if r = k then 4 * π / 3 else 0) := by
        intro k
        have heq : (fun θ : sphere (0 : E3) 1 => (↑θ : E3) r * (E s k * (↑θ : E3) k)) =
            fun θ : sphere (0 : E3) 1 => E s k * ((↑θ : E3) r * (↑θ : E3) k) := by ext θ; ring
        rw [heq, integral_const_mul, integral_sphere_coord_mul]
      simp_rw [hterm]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    · intro k
      exact Continuous.integrable_of_hasCompactSupport
        (by fun_prop) (HasCompactSupport.of_compactSpace _)
  ext i
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  rw [eval_integral_fin3 _ (Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (HasCompactSupport.of_compactSpace _)) i]
  have hzero : ∫ θ : sphere (0 : E3) 1,
      ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃
        ((5 * η) • (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)))) i ∂σ₁ = 0 := by
    fin_cases i <;>
    · simp only [cross_apply, Fin.isValue,
                Pi.smul_apply, smul_eq_mul]
      have hsub : ∀ r s : Fin 3,
          ∫ θ : sphere (0 : E3) 1,
            (a * (↑θ : E3) r * (5 * η * (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) s) -
              a * (↑θ : E3) s * (5 * η * (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) r)) ∂σ₁ = 0 := by
        intro r s
        have heq : (fun θ : sphere (0 : E3) 1 =>
            a * (↑θ : E3) r * (5 * η * (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) s) -
            a * (↑θ : E3) s * (5 * η * (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) r)) =
            fun θ : sphere (0 : E3) 1 =>
              (5 * a * η) * ((↑θ : E3) r * (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) s -
                (↑θ : E3) s * (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) r) := by ext θ; ring
        rw [heq, integral_const_mul, integral_sub
          (Continuous.integrable_of_hasCompactSupport
            (by fun_prop) (HasCompactSupport.of_compactSpace _))
          (Continuous.integrable_of_hasCompactSupport
            (by fun_prop) (HasCompactSupport.of_compactSpace _)),
          hpair r s, hpair s r, hsymm s r, sub_self, mul_zero]
      exact hsub _ _
  rw [hzero, mul_zero]

private lemma stresslet_einsteinU_eq {η a : ℝ} (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.IsSymm)
    (htr : E.trace = 0) :
    let σ₁ : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere
    Matrix.of (fun i j : Fin 3 => a ^ 2 * ∫ θ, (let x : Fin 3 → ℝ :=
        a • ((↑θ : E3) : Fin 3 → ℝ)
      let t : Fin 3 → ℝ := (5 * η) • (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ))
      (x i * t j + t i * x j) / 2 -
        (x ⬝ᵥ t) / 3 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ∂σ₁) =
      (20 * π / 3 * η * a ^ 3) • E := by
  intro σ₁
  have hsymm : ∀ j k : Fin 3, E j k = E k j := fun j k => by
    have := congr_fun (congr_fun hE k) j
    simpa [Matrix.transpose_apply] using this
  have hpair : ∀ r s : Fin 3,
      ∫ θ : sphere (0 : E3) 1,
        (↑θ : E3) r * (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) s ∂σ₁ =
      4 * π / 3 * E s r := by
    intro r s
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [integral_fin3_sum]
    · have hterm : ∀ k : Fin 3,
          ∫ θ : sphere (0 : E3) 1, (↑θ : E3) r * (E s k * (↑θ : E3) k) ∂σ₁ =
          E s k * (if r = k then 4 * π / 3 else 0) := by
        intro k
        have heq : (fun θ : sphere (0 : E3) 1 => (↑θ : E3) r * (E s k * (↑θ : E3) k)) =
            fun θ : sphere (0 : E3) 1 => E s k * ((↑θ : E3) r * (↑θ : E3) k) := by ext θ; ring
        rw [heq, integral_const_mul, integral_sphere_coord_mul]
      simp_rw [hterm]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    · intro k
      exact Continuous.integrable_of_hasCompactSupport
        (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hdot : ∫ θ : sphere (0 : E3) 1,
      (((↑θ : E3) : Fin 3 → ℝ) ⬝ᵥ (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ))) ∂σ₁ = 0 := by
    simp only [dotProduct]
    rw [integral_fin3_sum]
    · simp_rw [hpair]
      rw [← Finset.mul_sum]
      have htr' : ∑ k : Fin 3, E k k = 0 := by simpa [Matrix.trace, Matrix.diag] using htr
      rw [htr', mul_zero]
    · intro k
      exact Continuous.integrable_of_hasCompactSupport
        (by fun_prop) (HasCompactSupport.of_compactSpace _)
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hint_eq : (fun θ : sphere (0 : E3) 1 =>
      let x : Fin 3 → ℝ := a • ((↑θ : E3) : Fin 3 → ℝ)
      let t : Fin 3 → ℝ := (5 * η) • (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ))
      (x i * t j + t i * x j) / 2 -
        (x ⬝ᵥ t) / 3 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) =
      fun θ : sphere (0 : E3) 1 =>
        (5 * η * a / 2) * ((↑θ : E3) i * (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) j +
          (↑θ : E3) j * (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) i) -
        (5 * η * a / 3 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) *
          (((↑θ : E3) : Fin 3 → ℝ) ⬝ᵥ (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ))) := by
    ext θ
    simp only [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul]
    ring
  rw [hint_eq, integral_sub
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace
      _)),
    integral_const_mul, integral_const_mul, hdot, mul_zero, sub_zero,
    integral_add
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace
        _))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace
        _)),
    hpair i j, hpair j i, hsymm j i]
  ring

/-! ### Section 3: Weak maximum principle, polar coordinates, and annulus divergence theorem -/

private lemma second_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hmax : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hg'_diff : DifferentiableAt ℝ (deriv g) 0 := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
      (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have heq : deriv g = fun t : ℝ => fderiv ℝ g t 1 := by ext t; rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp 0 hfd
  have hg'_0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  -- Since `deriv (deriv g) 0 > 0` and `deriv g 0 = 0`, `deriv g t > 0` for small `t > 0`.
  have hslope := hg'_diff.hasDerivAt.tendsto_slope_zero_right
  rw [hg'_0] at hslope
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv g t := by
    filter_upwards [hslope.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with t ht htpos
    simp only [zero_add, sub_zero, smul_eq_mul] at ht
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr htpos)).mp ht
  have hmax_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0 :=
    nhdsWithin_le_nhds hmax
  have hg_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t :=
    (hg.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun t ht =>
      ht.differentiableAt (by decide)
  have hall_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      0 < deriv g t ∧ g t ≤ g 0 ∧ DifferentiableAt ℝ g t :=
    eventually_nhdsWithin_iff.mp (hpos_ev.and (hmax_ev.and (nhdsWithin_le_nhds hg_diff_ev)))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hall_ev
  -- Pick `t = δ / 2 > 0`; on `[0, t]`, `g` is differentiable and `g' > 0` on `(0, t]`.
  have htpos : 0 < δ / 2 := half_pos hδpos
  have hcont : ContinuousOn g (Icc 0 (δ / 2)) := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · exact (hg.differentiableAt (by decide)).continuousAt.continuousWithinAt
    · have hmem : s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hspos]
        linarith [hs.2]
      exact (hδ hmem hspos).2.2.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Ioo 0 (δ / 2)) := fun s hs => by
    have hmem : s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2]
    exact (hδ hmem hs.1).2.2.differentiableWithinAt
  obtain ⟨c, hc, hslope_eq⟩ := exists_deriv_eq_slope g htpos hcont hdiff
  have hc_mem : c ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    linarith [hc.2]
  have hc_pos : 0 < deriv g c := (hδ hc_mem hc.1).1
  have ht_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]; linarith
  have ht_le : g (δ / 2) ≤ g 0 := (hδ ht_mem htpos).2.1
  have hdiv_le : (g (δ / 2) - g 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht_le) (by linarith)
  linarith

private lemma laplacian_nonpos_of_isLocalMax {v : E3 → ℝ} {x₀ : E3}
    (hv : ContDiffAt ℝ 2 v x₀) (hmax : IsLocalMax v x₀) : Δ v x₀ ≤ 0 := by
  rw [laplacian_eq_sum_fderiv_pderiv hv]
  refine Finset.sum_nonpos fun k _ => ?_
  let ek : E3 := EuclideanSpace.single k 1
  let γ : ℝ → E3 := fun t => x₀ + t • ek
  have hγ_c2 : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hg_c2 : ContDiffAt ℝ 2 (v ∘ γ) 0 := by
    have hv0 : ContDiffAt ℝ 2 v (γ 0) := by rwa [hγ0]
    exact hv0.comp (0 : ℝ) hγ_c2.contDiffAt
  have hg_max : IsLocalMax (v ∘ γ) 0 := by
    have hmax0 : IsLocalMax v (γ 0) := by rwa [hγ0]
    exact hmax0.comp_of_tendsto hγ_c2.continuous.continuousAt
  have hle := second_deriv_nonpos_of_isLocalMax hg_c2 hg_max
  have hderiv1 : deriv (v ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ v (γ t) ek := by
    have hdiff_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ v y :=
      (hv.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy =>
        hy.differentiableAt (by decide)
    have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      rw [← hγ0]; exact hγ_c2.continuous.continuousAt
    filter_upwards [hγ_tend.eventually hdiff_ev] with t ht
    have hγd : HasDerivAt γ ek t := by
      simpa [γ] using (hasDerivAt_id t).smul_const ek |>.const_add x₀
    exact (ht.hasFDerivAt.comp_hasDerivAt t hγd).deriv
  have hderiv2 : deriv (deriv (v ∘ γ)) 0 =
      fderiv ℝ (fun y : E3 => fderiv ℝ v y ek) x₀ ek := by
    rw [hderiv1.deriv_eq]
    have hfd : DifferentiableAt ℝ (fun y : E3 => fderiv ℝ v y ek) (γ 0) := by
      rw [hγ0]
      exact (ContinuousLinearMap.apply ℝ ℝ ek).differentiableAt.comp x₀
        ((hv.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    have hγd : HasDerivAt γ ek (0 : ℝ) := by
      simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const ek |>.const_add x₀
    have hcomp := hfd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγd
    simpa [hγ0, Function.comp_def] using hcomp.deriv
  linarith

private lemma laplacian_norm_sq_E3 (x : E3) : Δ (fun y : E3 => ‖y‖ ^ 2) x = 6 := by
  have hc2 : ContDiff ℝ 2 (fun y : E3 => ‖y‖ ^ 2) := by
    have heq : (fun y : E3 => ‖y‖ ^ 2) = fun y => inner ℝ y y := by
      ext y; exact (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  rw [laplacian_eq_sum_fderiv_pderiv hc2.contDiffAt]
  have hterm : ∀ k : Fin 3,
      fderiv ℝ (fun y : E3 => fderiv ℝ (fun z : E3 => ‖z‖ ^ 2) y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single k 1) = 2 := by
    intro k
    have h1 : (fun y : E3 => fderiv ℝ (fun z : E3 => ‖z‖ ^ 2) y (EuclideanSpace.single k 1)) =
        fun y : E3 => 2 * y k := by
      ext y
      have := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1))
        (hasFDerivAt_norm_sq_E3 y).fderiv
      simp [smul_apply, innerSL_apply_apply, inner_single_E3]
    rw [h1]
    have h2 : HasFDerivAt (fun y : E3 => 2 * y k)
        ((2 : ℝ) • (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)) x :=
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.const_mul 2
    have := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) h2.fderiv
    simpa [smul_apply, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single,
      PiLp.single_apply, smul_eq_mul] using this
  simp_rw [hterm]
  norm_num

private lemma laplacian_add_E3 {f g : E3 → ℝ} {x : E3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => f y + g y) x = Δ f x + Δ g x := by
  rw [laplacian_eq_sum_fderiv_pderiv (hf.add hg), laplacian_eq_sum_fderiv_pderiv hf,
    laplacian_eq_sum_fderiv_pderiv hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let ek : E3 := EuclideanSpace.single k 1
  have h1 : (fun y => fderiv ℝ (fun z => f z + g z) y ek) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y ek + fderiv ℝ g y ek := by
    have hd1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      (hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy =>
        hy.differentiableAt (by decide)
    have hd2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
      (hg.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy =>
        hy.differentiableAt (by decide)
    filter_upwards [hd1, hd2] with y hy1 hy2
    rw [fderiv_fun_add hy1 hy2]; rfl
  rw [h1.fderiv_eq]
  have hfd1 : DifferentiableAt ℝ (fun y => fderiv ℝ f y ek) x :=
    (ContinuousLinearMap.apply ℝ ℝ ek).differentiableAt.comp x
      ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
  have hfd2 : DifferentiableAt ℝ (fun y => fderiv ℝ g y ek) x :=
    (ContinuousLinearMap.apply ℝ ℝ ek).differentiableAt.comp x
      ((hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
  rw [fderiv_fun_add hfd1 hfd2]; rfl

private lemma laplacian_const_mul_E3 (c : ℝ) {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    Δ (fun y => c * f y) x = c * Δ f x := by
  rw [laplacian_eq_sum_fderiv_pderiv (contDiffAt_const.mul hf),
    laplacian_eq_sum_fderiv_pderiv hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let ek : E3 := EuclideanSpace.single k 1
  have h1 : (fun y => fderiv ℝ (fun z => c * f z) y ek) =ᶠ[𝓝 x]
      fun y => c * fderiv ℝ f y ek := by
    have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      (hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy =>
        hy.differentiableAt (by decide)
    filter_upwards [hd] with y hy
    rw [fderiv_const_mul hy]; rfl
  rw [h1.fderiv_eq]
  have hfd : DifferentiableAt ℝ (fun y => fderiv ℝ f y ek) x :=
    (ContinuousLinearMap.apply ℝ ℝ ek).differentiableAt.comp x
      ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
  rw [fderiv_const_mul hfd]; rfl

private lemma weak_max_principle_subharmonic {V : Set E3} (hV_open : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) {u : E3 → ℝ} (hu_cont : ContinuousOn u (closure V))
    (hu_c2 : ContDiffOn ℝ 2 u V) (hsub : ∀ x ∈ V, 0 ≤ Δ u x) {M : ℝ}
    (hbdry : ∀ x ∈ frontier V, u x ≤ M) : ∀ x ∈ closure V, u x ≤ M := by
  have hcomp : IsCompact (closure V) := hV_bdd.isCompact_closure
  obtain ⟨R, hR⟩ := hV_bdd.closure.subset_closedBall (0 : E3)
  have hnorm_le : ∀ x ∈ closure V, ‖x‖ ≤ max R 0 := fun x hx => by
    have hx' : dist x 0 ≤ R := hR hx
    rw [dist_zero_right] at hx'
    exact le_trans hx' (le_max_left R 0)
  let R₀ : ℝ := max R 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right R 0
  intro x hx
  have hstep : ∀ ε : ℝ, 0 < ε → u x ≤ M + ε * R₀ ^ 2 := by
    intro ε hε
    let v : E3 → ℝ := fun y => u y + ε * ‖y‖ ^ 2
    have hv_cont : ContinuousOn v (closure V) :=
      hu_cont.add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)
    obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hcomp.exists_isMaxOn ⟨x, hx⟩ hv_cont
    have hx₀_not_V : x₀ ∉ V := by
      intro hx₀V
      have hmax_loc : IsLocalMax v x₀ := by
        filter_upwards [hV_open.mem_nhds hx₀V] with y hy
        exact hx₀_max (subset_closure hy)
      have hu_at : ContDiffAt ℝ 2 u x₀ := hu_c2.contDiffAt (hV_open.mem_nhds hx₀V)
      have hnsq_c2 : ContDiffAt ℝ 2 (fun y : E3 => ‖y‖ ^ 2) x₀ := by
        have heq : (fun y : E3 => ‖y‖ ^ 2) = fun y => inner ℝ y y := by
          ext y; exact (real_inner_self_eq_norm_sq y).symm
        rw [heq]; exact (contDiff_id.inner ℝ contDiff_id).contDiffAt
      have hv_at : ContDiffAt ℝ 2 v x₀ := hu_at.add (contDiffAt_const.mul hnsq_c2)
      have hΔ_nonpos := laplacian_nonpos_of_isLocalMax hv_at hmax_loc
      have hΔ_eq : Δ v x₀ = Δ u x₀ + ε * 6 := by
        change Δ (fun y : E3 => u y + ε * ‖y‖ ^ 2) x₀ = _
        rw [laplacian_add_E3 hu_at (contDiffAt_const.mul hnsq_c2),
          laplacian_const_mul_E3 ε hnsq_c2, laplacian_norm_sq_E3]
      have hΔu := hsub x₀ hx₀V
      linarith
    have hx₀_fr : x₀ ∈ frontier V := ⟨hx₀_cl, by rwa [hV_open.interior_eq]⟩
    have hv_le : v x ≤ v x₀ := hx₀_max hx
    have hu_x₀ : u x₀ ≤ M := hbdry x₀ hx₀_fr
    have hnorm_x₀ : ‖x₀‖ ^ 2 ≤ R₀ ^ 2 := by
      have h1 := hnorm_le x₀ hx₀_cl
      nlinarith [norm_nonneg x₀]
    have h1 : u x ≤ v x := by
      dsimp only [v]; linarith [mul_nonneg hε.le (sq_nonneg ‖x‖)]
    nlinarith
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (u x - M) / (2 * (R₀ ^ 2 + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hle := hstep ε hε
  have hprod : ε * R₀ ^ 2 < u x - M := by
    have hden : 0 < 2 * (R₀ ^ 2 + 1) := by positivity
    calc ε * R₀ ^ 2 = (u x - M) * (R₀ ^ 2 / (2 * (R₀ ^ 2 + 1))) := by dsimp only [ε]; ring
      _ < (u x - M) * 1 := by
        apply mul_lt_mul_of_pos_left _ (sub_pos.mpr hlt)
        rw [div_lt_one hden]
        nlinarith
      _ = u x - M := mul_one _
  linarith

private lemma integral_polar_E3 {f : E3 → ℝ} (hf : Integrable f volume) :
    ∫ x : E3, f x =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * ∫ θ : sphere (0 : E3) 1, f (r • (↑θ : E3)) ∂σ₁ := by
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp [E3]
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have h1 : ∫ x : E3, f x = ∫ x : ({(0 : E3)}ᶜ : Set E3), f x.1 ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton (0 : E3)).compl f,
      restrict_compl_singleton]
  have h2 : ∫ x : ({(0 : E3)}ᶜ : Set E3), f x.1 ∂(volume.comap Subtype.val) =
      ∫ p : sphere (0 : E3) 1 × Ioi (0 : ℝ), f (p.2.1 • p.1.1) ∂(σ₁.prod (.volumeIoiPow 2)) := by
    have hcomp := hmp.integral_comp (Homeomorph.measurableEmbedding _)
      (fun p : sphere (0 : E3) 1 × Ioi (0 : ℝ) => f (p.2.1 • p.1.1))
    rw [← hdim]
    rw [← hcomp]
    congr 1
    ext ⟨x, hx⟩
    simp only [homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  have hf_prod : Integrable (fun p : sphere (0 : E3) 1 × Ioi (0 : ℝ) => f (p.2.1 • p.1.1))
      (σ₁.prod (.volumeIoiPow 2)) := by
    have hcomp := hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)
      (g := fun p : sphere (0 : E3) 1 × Ioi (0 : ℝ) => f (p.2.1 • p.1.1))
    rw [← hdim]
    apply hcomp.mp
    have hsub : Integrable (fun x : ({(0 : E3)}ᶜ : Set E3) => f x.1)
        (volume.comap Subtype.val) := by
      change Integrable (f ∘ Subtype.val) (volume.comap Subtype.val)
      rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E3)).compl]
      exact hf.integrableOn
    refine hsub.congr (Eventually.of_forall fun ⟨x, hx⟩ => ?_)
    simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  have h3 : ∫ p : sphere (0 : E3) 1 × Ioi (0 : ℝ), f (p.2.1 • p.1.1) ∂(σ₁.prod (.volumeIoiPow 2)) =
      ∫ r : Ioi (0 : ℝ), ∫ θ : sphere (0 : E3) 1, f (r.1 • θ.1) ∂σ₁ ∂(.volumeIoiPow 2) :=
    integral_prod_symm _ hf_prod
  have h4 : ∫ r : Ioi (0 : ℝ), ∫ θ : sphere (0 : E3) 1, f (r.1 • θ.1) ∂σ₁ ∂(.volumeIoiPow 2) =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * ∫ θ : sphere (0 : E3) 1, f (r • θ.1) ∂σ₁ := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (by fun_prop),
      integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => Real.toNNReal (r ^ 2) • ∫ θ : sphere (0 : E3) 1, f (r • θ.1) ∂σ₁)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]
  rw [h1, h2, h3, h4]

private lemma integral_divergence_of_hasCompactSupport {G : E3 → E3} (hG_c1 : ContDiff ℝ 1 G)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ x : E3, R < ‖x‖ → G x = 0) :
    ∫ x : E3, (∑ i : Fin 3, fderiv ℝ G x (EuclideanSpace.single i 1) i) = 0 := by
  let M : ℝ := R + 1
  have hM : 0 < M := by dsimp only [M]; linarith
  let eL : E3 ≃L[ℝ] (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearEquiv
  let a : Fin 3 → ℝ := fun _ => -M
  let b : Fin 3 → ℝ := fun _ => M
  have hle : a ≤ b := fun _ => by dsimp only [a, b]; linarith
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => (G (eL.symm y) : Fin 3 → ℝ)
  let g' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun y =>
    (eL : E3 →L[ℝ] (Fin 3 → ℝ)).comp ((fderiv ℝ G (eL.symm y)).comp (eL.symm : (Fin 3 →
      ℝ) →L[ℝ] E3))
  have hg_cont : ContinuousOn g (Icc a b) :=
    (eL.continuous.comp (hG_c1.continuous.comp eL.symm.continuous)).continuousOn
  have hg_deriv : ∀ y ∈ (Set.pi univ fun i => Ioo (a i) (b i)) \ (∅ : Set (Fin 3 → ℝ)),
      HasFDerivAt g (g' y) y := by
    intro y _
    have hG_diff : HasFDerivAt G (fderiv ℝ G (eL.symm y)) (eL.symm y) :=
      (hG_c1.differentiable (by decide) (eL.symm y)).hasFDerivAt
    exact (eL.hasFDerivAt.comp (eL.symm y) hG_diff).comp y eL.symm.hasFDerivAt
  have hdiv_eq : ∀ y : Fin 3 → ℝ,
      (∑ i : Fin 3, g' y (Pi.single i 1) i) =
      ∑ i : Fin 3, fderiv ℝ G (eL.symm y) (EuclideanSpace.single i 1) i := by
    intro y
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g', ContinuousLinearMap.comp_apply, eL]
    rfl
  have hdiv_cont : Continuous (fun y : Fin 3 → ℝ => ∑ i : Fin 3, g' y (Pi.single i 1) i) := by
    simp_rw [hdiv_eq]
    have hfd_cont : Continuous (fderiv ℝ G) := hG_c1.continuous_fderiv (by decide)
    have hterm : ∀ i : Fin 3, Continuous (fun y : Fin 3 → ℝ =>
        fderiv ℝ G (eL.symm y) (EuclideanSpace.single i 1) i) := fun i =>
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp
        ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous.comp
          (hfd_cont.comp eL.symm.continuous))
    simp_rw [Fin.sum_univ_three]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  have hbox := integral_divergence_of_hasFDerivAt_off_countable a b hle g g' ∅ countable_empty
    hg_cont hg_deriv (hdiv_cont.integrableOn_Icc)
  have hface_zero : ∀ i : Fin 3,
      (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), g (i.insertNth (b i) y) i) -
      (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), g (i.insertNth (a i) y) i) = 0 := by
    intro i
    have hfront : ∀ y : Fin 2 → ℝ, g (i.insertNth (b i) y) i = 0 := by
      intro y
      have hnorm : R < ‖eL.symm (i.insertNth (b i) y)‖ := by
        have hcoord : |eL.symm (i.insertNth (b i) y) i| ≤ ‖eL.symm (i.insertNth (b i) y)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (eL.symm (i.insertNth (b i) y)) i
        have hval : eL.symm (i.insertNth (b i) y) i = M := by
          simp [eL, b, Fin.insertNth_apply_same]
        rw [hval, abs_of_pos hM] at hcoord
        dsimp only [M] at hcoord; linarith
      simp [g, hsupp _ hnorm]
    have hback : ∀ y : Fin 2 → ℝ, g (i.insertNth (a i) y) i = 0 := by
      intro y
      have hnorm : R < ‖eL.symm (i.insertNth (a i) y)‖ := by
        have hcoord : |eL.symm (i.insertNth (a i) y) i| ≤ ‖eL.symm (i.insertNth (a i) y)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (eL.symm (i.insertNth (a i) y)) i
        have hval : eL.symm (i.insertNth (a i) y) i = -M := by
          simp [eL, a, Fin.insertNth_apply_same]
        rw [hval, abs_neg, abs_of_pos hM] at hcoord
        dsimp only [M] at hcoord; linarith
      simp [g, hsupp _ hnorm]
    simp [hfront, hback]
  have hbox_zero : ∫ y in Icc a b, (∑ i : Fin 3, g' y (Pi.single i 1) i) = 0 := by
    rw [hbox]
    exact Finset.sum_eq_zero fun i _ => hface_zero i
  -- Transfer from `Icc a b ⊆ Fin 3 → ℝ` to all of `E3`
  have hmp_lp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hfull_eq : ∫ x : E3, (∑ i : Fin 3, fderiv ℝ G x (EuclideanSpace.single i 1) i) =
      ∫ y : Fin 3 → ℝ, (∑ i : Fin 3, g' y (Pi.single i 1) i) := by
    have hcomp := hmp_lp.integral_comp'
      (g := fun x : E3 => ∑ i : Fin 3, fderiv ℝ G x (EuclideanSpace.single i 1) i)
    rw [← hcomp]
    rfl
  rw [hfull_eq]
  have hvanish_out : ∀ y : Fin 3 → ℝ, y ∉ Icc a b →
      (∑ i : Fin 3, g' y (Pi.single i 1) i) = 0 := by
    intro y hy
    rw [hdiv_eq]
    have hgt : R < ‖eL.symm y‖ := by
      by_contra hle_R
      push Not at hle_R
      apply hy
      constructor <;> intro i
      · have hc : |eL.symm y i| ≤ ‖eL.symm y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (eL.symm y) i
        have hle_M : |y i| ≤ R := le_trans hc hle_R
        have := (abs_le.mp hle_M).1
        dsimp only [a, M]; linarith
      · have hc : |eL.symm y i| ≤ ‖eL.symm y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (eL.symm y) i
        have hle_M : |y i| ≤ R := le_trans hc hle_R
        have := (abs_le.mp hle_M).2
        dsimp only [b, M]; linarith
    have hev : G =ᶠ[𝓝 (eL.symm y)] fun _ => (0 : E3) := by
      have hopen : IsOpen {z : E3 | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hgt] with z hz
      exact hsupp z hz
    rw [hev.fderiv_eq, fderiv_const_apply]
    simp
  rw [← hbox_zero]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hvanish_out

/-- Smooth `C¹` Hermite step function `0 → 1` on `[0, 1]`. -/
private noncomputable def hermiteStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

private noncomputable def hermiteStepDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 6 * t * (1 - t)

private lemma hasDerivAt_hermiteStep (t : ℝ) :
    HasDerivAt hermiteStep (hermiteStepDeriv t) t := by
  by_cases h0 : t < 0
  · have hev : hermiteStep =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h0] with s hs
      simp [hermiteStep, le_of_lt hs]
    have hval : hermiteStepDeriv t = 0 := by simp [hermiteStepDeriv, le_of_lt h0]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h0eq : t = 0
    · subst h0eq
      simp only [hermiteStepDeriv, le_refl, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
          ‖s⁻¹ • (hermiteStep (0 + s) - hermiteStep 0)‖ ≤ 5 * |s| := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        have hlt1 : s < 1 := (abs_lt.mp hs).2
        simp only [zero_add, hermiteStep, le_refl, ↓reduceIte, sub_zero, smul_eq_mul,
          Real.norm_eq_abs]
        by_cases hle0 : s ≤ 0
        · simp [hle0]
        · have hspos : 0 < s := not_le.mp hle0
          simp only [not_le.mpr hspos, not_le.mpr hlt1, ↓reduceIte]
          have h1 : s⁻¹ * (3 * s ^ 2 - 2 * s ^ 3) = s * (3 - 2 * s) := by
            field_simp [hspos.ne']
          rw [h1, abs_mul, abs_of_pos hspos]
          have h32 : |3 - 2 * s| ≤ 5 := by rw [abs_le]; constructor <;> linarith
          nlinarith
      refine squeeze_zero_norm' hbound ?_
      have hcont : Continuous (fun s : ℝ => 5 * |s|) := continuous_const.mul continuous_abs
      have h0 : Tendsto (fun s : ℝ => 5 * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 (5 * |(0 : ℝ)|)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    · have htpos : 0 < t := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0eq)
      by_cases h1 : 1 < t
      · have hev : hermiteStep =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds h1] with s (hs : 1 < s)
          have hs0 : ¬ s ≤ 0 := by linarith
          simp [hermiteStep, hs0, le_of_lt hs]
        have hval : hermiteStepDeriv t = 0 := by
          simp [hermiteStepDeriv, not_le.mpr htpos, le_of_lt h1]
        rw [hval]
        exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
      · by_cases h1eq : t = 1
        · subst h1eq
          simp only [hermiteStepDeriv, show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have hbound : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
              ‖s⁻¹ • (hermiteStep (1 + s) - hermiteStep 1)‖ ≤ 5 * |s| := by
            filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with s hs
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
            have hsgt : -1 < s := (abs_lt.mp hs).1
            have h1s_pos : 0 < 1 + s := by linarith
            simp only [hermiteStep, show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte,
              not_le.mpr h1s_pos, smul_eq_mul, Real.norm_eq_abs]
            by_cases hge : 1 ≤ 1 + s
            · simp [hge]
            · simp only [hge, ↓reduceIte]
              have hs_ne : s ≠ 0 := by linarith
              have h1 : s⁻¹ * (3 * (1 + s) ^ 2 - 2 * (1 + s) ^ 3 - 1) =
                  s * (-3 - 2 * s) := by field_simp [hs_ne]; ring
              rw [h1, abs_mul]
              have h32 : |-3 - 2 * s| ≤ 5 := by
                have hlt1 : s < 1 := (abs_lt.mp hs).2
                rw [abs_le]; constructor <;> linarith
              nlinarith [abs_nonneg s]
          refine squeeze_zero_norm' hbound ?_
          have hcont : Continuous (fun s : ℝ => 5 * |s|) := continuous_const.mul continuous_abs
          have h0 : Tendsto (fun s : ℝ => 5 * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 (5 * |(0 : ℝ)|)) :=
            hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa using h0
        · have htlt1 : t < 1 := lt_of_le_of_ne (not_lt.mp h1) h1eq
          have hev : hermiteStep =ᶠ[𝓝 t] fun s => 3 * s ^ 2 - 2 * s ^ 3 := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨htpos, htlt1⟩] with s hs
            simp [hermiteStep, not_le.mpr hs.1, not_le.mpr hs.2]
          have hval : hermiteStepDeriv t = 6 * t * (1 - t) := by
            simp [hermiteStepDeriv, not_le.mpr htpos, not_le.mpr htlt1]
          rw [hval]
          have hd : HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3) (6 * t * (1 - t)) t := by
            have h := ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).sub
              ((hasDerivAt_pow 3 t).const_mul (2 : ℝ))
            convert h using 1; ring
          exact hd.congr_of_eventuallyEq hev

private lemma continuous_hermiteStepDeriv : Continuous hermiteStepDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h0 : t < 0
  · exact (continuousAt_const (y := (0 : ℝ))).congr (by
      filter_upwards [isOpen_Iio.mem_nhds h0] with s (hs : s < 0)
      simp [hermiteStepDeriv, le_of_lt hs])
  · by_cases h1 : 1 < t
    · exact (continuousAt_const (y := (0 : ℝ))).congr (by
        filter_upwards [isOpen_Ioi.mem_nhds h1] with s (hs : 1 < s)
        simp [hermiteStepDeriv, show ¬ s ≤ 0 by linarith, le_of_lt hs])
    · by_cases h0eq : t = 0
      · subst h0eq
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min (ε / 12) (1 / 2), by positivity, fun s hs => ?_⟩
        rw [Real.dist_eq, sub_zero] at hs
        rw [Real.dist_eq]
        simp only [hermiteStepDeriv, le_refl, ↓reduceIte, sub_zero]
        by_cases hs0 : s ≤ 0
        · simp [hs0, hε]
        · have hspos : 0 < s := not_le.mp hs0
          have hslt : s < 1 := by
            have := (abs_lt.mp hs).2
            linarith [min_le_right (ε / 12) (1 / 2 : ℝ)]
          simp only [not_le.mpr hspos, not_le.mpr hslt, ↓reduceIte]
          rw [abs_of_pos (by nlinarith)]
          have hs_le : s < ε / 12 := lt_of_lt_of_le (abs_lt.mp hs).2 (min_le_left _ _)
          nlinarith
      · by_cases h1eq : t = 1
        · subst h1eq
          rw [Metric.continuousAt_iff]
          intro ε hε
          refine ⟨min (ε / 12) (1 / 2), by positivity, fun s hs => ?_⟩
          rw [Real.dist_eq] at hs ⊢
          simp only [hermiteStepDeriv, show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte,
            sub_zero]
          by_cases hs1 : 1 ≤ s
          · have hs0 : ¬ s ≤ 0 := by linarith
            simp [hs0, hs1, hε]
          · have hslt : s < 1 := not_le.mp hs1
            have hs0 : 0 < s := by
              have := (abs_lt.mp hs).1
              linarith [min_le_right (ε / 12) (1 / 2 : ℝ)]
            simp only [not_le.mpr hs0, not_le.mpr hslt, ↓reduceIte]
            rw [abs_of_pos (by nlinarith)]
            have h1s : 1 - s < ε / 12 := by
              have := (abs_lt.mp hs).1
              linarith [min_le_left (ε / 12) (1 / 2 : ℝ)]
            nlinarith
        · have htpos : 0 < t := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0eq)
          have htlt1 : t < 1 := lt_of_le_of_ne (not_lt.mp h1) h1eq
          exact (by fun_prop : ContinuousAt (fun s : ℝ => 6 * s * (1 - s)) t).congr (by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨htpos, htlt1⟩] with s hs
            simp [hermiteStepDeriv, not_le.mpr hs.1, not_le.mpr hs.2])

private lemma contDiff_hermiteStep : ContDiff ℝ 1 hermiteStep := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (hasDerivAt_hermiteStep t).differentiableAt,
    continuous_hermiteStepDeriv.congr (fun t => (hasDerivAt_hermiteStep t).deriv.symm)⟩

private lemma hermiteStep_mem_Icc (t : ℝ) : hermiteStep t ∈ Icc (0 : ℝ) 1 := by
  unfold hermiteStep
  split_ifs with h0 h1
  · exact ⟨le_refl 0, zero_le_one⟩
  · exact ⟨zero_le_one, le_refl 1⟩
  · push Not at h0 h1
    constructor
    · nlinarith [sq_nonneg t]
    · have : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
      nlinarith [sq_nonneg (1 - t)]

private lemma hermiteStepDeriv_nonneg (t : ℝ) : 0 ≤ hermiteStepDeriv t := by
  unfold hermiteStepDeriv
  split_ifs with h0 h1
  · exact le_refl 0
  · exact le_refl 0
  · push Not at h0 h1; nlinarith

private lemma integral_hermiteStepDeriv : ∫ t in (0 : ℝ)..1, hermiteStepDeriv t = 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_hermiteStep t)
    (continuous_hermiteStepDeriv.intervalIntegrable 0 1)
  rw [h]
  simp [hermiteStep]

private lemma annulus_divergence_theorem {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {U : Set E3} (hU : IsOpen U) (hsub : {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} ⊆ U)
    {F : E3 → E3} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂},
        (∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i) =
      r₂ ^ 2 * ∫ θ : sphere (0 : E3) 1, inner ℝ (F (r₂ • (↑θ : E3))) (↑θ : E3) ∂σ₁ -
      r₁ ^ 2 * ∫ θ : sphere (0 : E3) 1, inner ℝ (F (r₁ • (↑θ : E3))) (↑θ : E3) ∂σ₁ := by
  let A : Set E3 := {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hA_comp : IsCompact A := by
    refine (isCompact_closedBall (0 : E3) r₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx => ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  -- Define radial surface flux `Φ(r) = r² ∫_{S²} ⟨F(r θ), θ⟩ dσ₁`, continuous on `[r₁, r₂]`
  let Φ : ℝ → ℝ := fun r =>
    r ^ 2 * ∫ θ : sphere (0 : E3) 1, inner ℝ (F (r • (↑θ : E3))) (↑θ : E3) ∂σ₁
  have hF_cont_A : ContinuousOn F A := hF.continuousOn.mono hsub
  have hΦ_cont : ContinuousOn Φ (Icc r₁ r₂) := by
    refine (continuous_pow 2).continuousOn.mul ?_
    -- Continuity of `r ↦ ∫ θ, ⟨F(r θ), θ⟩ dσ₁` on `Icc r₁ r₂` by dominated convergence
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun ⟨r, hr⟩ => ?_
    have hM_exists : ∃ M : ℝ, ∀ y ∈ A, ‖F y‖ ≤ M := by
      obtain ⟨M, hM⟩ := hA_comp.bddAbove_image (continuous_norm.comp_continuousOn hF_cont_A)
      exact ⟨M, fun y hy => hM ⟨y, hy, rfl⟩⟩
    obtain ⟨M, hM⟩ := hM_exists
    refine continuousAt_of_dominated
      (bound := fun _ : sphere (0 : E3) 1 => max M 0) ?_ ?_ ?_ ?_
    · filter_upwards with s
      have hcont_s : Continuous (fun θ : sphere (0 : E3) 1 =>
          inner ℝ (F (s.1 • (↑θ : E3))) (↑θ : E3)) := by
        refine Continuous.inner ?_ continuous_subtype_val
        refine hF_cont_A.comp_continuous (by fun_prop) fun θ => ?_
        have hθ : ‖(↑θ : E3)‖ = 1 := by simp
        have hs0 : 0 ≤ s.1 := le_trans hr₁.le s.2.1
        change r₁ ≤ ‖s.1 • (↑θ : E3)‖ ∧ ‖s.1 • (↑θ : E3)‖ ≤ r₂
        rw [norm_smul, Real.norm_of_nonneg hs0, hθ, mul_one]
        exact s.2
      exact hcont_s.aestronglyMeasurable
    · filter_upwards with s
      refine Eventually.of_forall fun θ => ?_
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hs0 : 0 ≤ s.1 := le_trans hr₁.le s.2.1
      have hmem : s.1 • (↑θ : E3) ∈ A := by
        change r₁ ≤ ‖s.1 • (↑θ : E3)‖ ∧ ‖s.1 • (↑θ : E3)‖ ≤ r₂
        rw [norm_smul, Real.norm_of_nonneg hs0, hθ, mul_one]; exact s.2
      calc ‖inner ℝ (F (s.1 • (↑θ : E3))) (↑θ : E3)‖
          ≤ ‖F (s.1 • (↑θ : E3))‖ * ‖(↑θ : E3)‖ := norm_inner_le_norm _ _
        _ = ‖F (s.1 • (↑θ : E3))‖ := by rw [hθ, mul_one]
        _ ≤ M := hM _ hmem
        _ ≤ max M 0 := le_max_left _ _
    · exact integrable_const _
    · refine Eventually.of_forall fun θ => ?_
      have hcont_r : Continuous (fun s : Icc r₁ r₂ =>
          inner ℝ (F (s.1 • (↑θ : E3))) (↑θ : E3)) := by
        refine Continuous.inner ?_ continuous_const
        refine hF_cont_A.comp_continuous (by fun_prop) fun s => ?_
        have hθ : ‖(↑θ : E3)‖ = 1 := by simp
        have hs0 : 0 ≤ s.1 := le_trans hr₁.le s.2.1
        change r₁ ≤ ‖s.1 • (↑θ : E3)‖ ∧ ‖s.1 • (↑θ : E3)‖ ≤ r₂
        rw [norm_smul, Real.norm_of_nonneg hs0, hθ, mul_one]; exact s.2
      exact hcont_r.continuousAt
  -- For `0 < ε < (r₂ - r₁) / 4`, define the `C¹` radial bump `ψ ε` supported in `[r₁, r₂]`
  let ε₀ : ℝ := (r₂ - r₁) / 4
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; linarith
  let ψ : ℝ → ℝ → ℝ := fun ε r =>
    hermiteStep ((r - r₁) / ε) * hermiteStep ((r₂ - r) / ε)
  let ψ' : ℝ → ℝ → ℝ := fun ε r =>
    (1 / ε) * hermiteStepDeriv ((r - r₁) / ε) * hermiteStep ((r₂ - r) / ε) -
    hermiteStep ((r - r₁) / ε) * ((1 / ε) * hermiteStepDeriv ((r₂ - r) / ε))
  have hψ_deriv : ∀ ε > 0, ∀ r : ℝ, HasDerivAt (ψ ε) (ψ' ε r) r := by
    intro ε hε r
    have h1 : HasDerivAt (fun s : ℝ => (s - r₁) / ε) (1 / ε) r := by
      simpa using ((hasDerivAt_id r).sub_const r₁).div_const ε
    have h2 : HasDerivAt (fun s : ℝ => (r₂ - s) / ε) (-(1 / ε)) r := by
      have h : HasDerivAt (fun s : ℝ => (r₂ - s) / ε) ((0 - 1) / ε) r :=
        ((hasDerivAt_const r r₂).sub (hasDerivAt_id r)).div_const ε
      have heq : ((0 : ℝ) - 1) / ε = -(1 / ε) := by ring
      rwa [heq] at h
    have ha : HasDerivAt (fun s : ℝ => hermiteStep ((s - r₁) / ε))
        (hermiteStepDeriv ((r - r₁) / ε) * (1 / ε)) r := by
      simpa [Function.comp_def] using (hasDerivAt_hermiteStep ((r - r₁) / ε)).comp r h1
    have hb : HasDerivAt (fun s : ℝ => hermiteStep ((r₂ - s) / ε))
        (hermiteStepDeriv ((r₂ - r) / ε) * (-(1 / ε))) r := by
      simpa [Function.comp_def] using (hasDerivAt_hermiteStep ((r₂ - r) / ε)).comp r h2
    have hprod : HasDerivAt (ψ ε) _ r := ha.mul hb
    convert hprod using 1; ring
  have hψ_c1 : ∀ ε > 0, ContDiff ℝ 1 (ψ ε) := fun ε hε =>
    (contDiff_hermiteStep.comp ((contDiff_id.sub contDiff_const).div_const ε)).mul
      (contDiff_hermiteStep.comp ((contDiff_const.sub contDiff_id).div_const ε))
  -- For each `ε ∈ (0, ε₀)`, `G ε x = ψ ε ‖x‖ • F x` is `C¹` globally and vanishes outside `A`
  have hident : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∫ x : E3, ψ ε ‖x‖ * (∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i) =
        (∫ r in (r₂ - ε)..r₂, (1 / ε) * hermiteStepDeriv ((r₂ - r) / ε) * Φ r) -
        (∫ r in r₁..(r₁ + ε), (1 / ε) * hermiteStepDeriv ((r - r₁) / ε) * Φ r) := by
    intro ε hε hεlt
    let G : E3 → E3 := fun x => if x ∈ A then ψ ε ‖x‖ • F x else 0
    have hψ_zero_out : ∀ x : E3, x ∉ A → ψ ε ‖x‖ = 0 := by
      intro x hx
      simp only [A, mem_ofPred_eq, not_and_or, not_le] at hx
      rcases hx with hlt | hgt
      · have : (‖x‖ - r₁) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
        simp [ψ, hermiteStep, this]
      · have : (r₂ - ‖x‖) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
        simp [ψ, hermiteStep, this]
    have hG_eq : ∀ x ∈ U, G x = ψ ε ‖x‖ • F x := by
      intro x _
      by_cases hx : x ∈ A
      · simp [G, hx]
      · simp [G, hx, hψ_zero_out x hx]
    have hG_c1 : ContDiff ℝ 1 G := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hxA : x ∈ A
      · have hne : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr₁ hxA.1)
        have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds (hsub hxA)
        have hψ_at : ContDiffAt ℝ 1 (fun y : E3 => ψ ε ‖y‖) x :=
          (hψ_c1 ε hε).contDiffAt.comp x (contDiffAt_id.norm ℝ hne)
        have hF_at : ContDiffAt ℝ 1 F x := hF.contDiffAt hU_nhds
        exact (hψ_at.smul hF_at).congr_of_eventuallyEq
          (Filter.eventually_of_mem hU_nhds fun y hy => hG_eq y hy)
      · have hopen_c : IsOpen Aᶜ := hA_comp.isClosed.isOpen_compl
        have hev : G =ᶠ[𝓝 x] fun _ => (0 : E3) :=
          Filter.eventually_of_mem (hopen_c.mem_nhds (show x ∈ Aᶜ from hxA)) fun y hy => by
            simp [G, show y ∉ A from hy]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hG_supp : ∀ x : E3, r₂ + 1 < ‖x‖ → G x = 0 := fun x hx => by
      have : x ∉ A := fun h => by linarith [h.2]
      simp [G, this]
    have hdiv0 := integral_divergence_of_hasCompactSupport hG_c1 (by linarith : 0 < r₂ + 1) hG_supp
    -- Compute `div G` pointwise on `E3`
    have hdivG : ∀ x : E3,
        (∑ i : Fin 3, fderiv ℝ G x (EuclideanSpace.single i 1) i) =
        ψ ε ‖x‖ * (∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i) +
        (if x = 0 then 0 else ψ' ε ‖x‖ * inner ℝ (F x) (‖x‖⁻¹ • x)) := by
      intro x
      by_cases hxA : x ∈ A
      · have hne : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr₁ hxA.1)
        have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds (hsub hxA)
        have hψ_fd : HasFDerivAt (fun y : E3 => ψ ε ‖y‖)
            ((ψ' ε ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := by
          have h : HasFDerivAt (fun y : E3 => ψ ε ‖y‖) _ x :=
            (hψ_deriv ε hε ‖x‖).comp_hasFDerivAt x (hasFDerivAt_norm_E3 hne)
          convert h using 1; ext v; simp [smul_apply, smul_eq_mul]; ring
        have hF_fd : HasFDerivAt F (fderiv ℝ F x) x :=
          ((hF.contDiffAt hU_nhds).differentiableAt (by decide)).hasFDerivAt
        have hG_fd : HasFDerivAt G
            (ψ ε ‖x‖ • fderiv ℝ F x + ((ψ' ε ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x).smulRight (F x)) x :=
          (hψ_fd.smul hF_fd).congr_of_eventuallyEq
            (Filter.eventually_of_mem hU_nhds fun y hy => hG_eq y hy)
        rw [hG_fd.fderiv]
        simp only [hne, ↓reduceIte, add_apply, ContinuousLinearMap.smulRight_apply,
          smul_apply, innerSL_apply_apply, inner_single_E3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hdot : ∑ i : Fin 3, ψ' ε ‖x‖ * ‖x‖⁻¹ * x i * F x i =
            ψ' ε ‖x‖ * inner ℝ (F x) (‖x‖⁻¹ • x) := by
          rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hdot]
      · have hopen_c : IsOpen Aᶜ := hA_comp.isClosed.isOpen_compl
        have hev : G =ᶠ[𝓝 x] fun _ => (0 : E3) :=
          Filter.eventually_of_mem (hopen_c.mem_nhds (show x ∈ Aᶜ from hxA)) fun y hy => by
            simp [G, show y ∉ A from hy]
        rw [hev.fderiv_eq, fderiv_const_apply]
        have hψ0 : ψ ε ‖x‖ = 0 := hψ_zero_out x hxA
        have hψ'0 : ψ' ε ‖x‖ = 0 := by
          simp only [A, mem_ofPred_eq, not_and_or, not_le] at hxA
          rcases hxA with hlt | hgt
          · have h1 : (‖x‖ - r₁) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
            simp [ψ', hermiteStep, hermiteStepDeriv, h1]
          · have h2 : (r₂ - ‖x‖) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
            simp [ψ', hermiteStep, hermiteStepDeriv, h2]
        simp [hψ0, hψ'0]
    simp_rw [hdivG] at hdiv0
    have hdivF_contA : ContinuousOn (fun x : E3 =>
        ∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i) A := by
      have hfd_cont : ContinuousOn (fderiv ℝ F) U := fun x hx =>
        ((hF.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv (by decide)).continuousWithinAt
      have hterm : ∀ i : Fin 3, ContinuousOn (fun x : E3 =>
          fderiv ℝ F x (EuclideanSpace.single i 1) i) A := fun i =>
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous.comp_continuousOn
            (hfd_cont.mono hsub))
      simp_rw [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    have hint1 : Integrable (fun x : E3 =>
        ψ ε ‖x‖ * (∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i)) volume := by
      have hion : IntegrableOn (fun x : E3 =>
          ψ ε ‖x‖ * (∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i)) A volume :=
        (((hψ_c1 ε hε).continuous.comp continuous_norm).continuousOn.mul
          hdivF_contA).integrableOn_compact hA_comp
      refine (hion.integrable_indicator hA_meas).congr (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ A
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, hψ_zero_out x hx]
    have hint2 : Integrable (fun x : E3 =>
        if x = 0 then 0 else ψ' ε ‖x‖ * inner ℝ (F x) (‖x‖⁻¹ • x)) volume := by
      have hvan : ∀ x : E3, x ∉ A →
          (if x = 0 then 0 else ψ' ε ‖x‖ * inner ℝ (F x) (‖x‖⁻¹ • x)) = 0 := by
        intro x hx
        split_ifs with hx0
        · rfl
        · simp only [A, mem_ofPred_eq, not_and_or, not_le] at hx
          rcases hx with hlt | hgt
          · have h1 : (‖x‖ - r₁) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
            simp [ψ', hermiteStep, hermiteStepDeriv, h1]
          · have h2 : (r₂ - ‖x‖) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
            simp [ψ', hermiteStep, hermiteStepDeriv, h2]
      have hψ'_cont : Continuous (ψ' ε) := by
        unfold ψ'
        exact ((continuous_const.mul (continuous_hermiteStepDeriv.comp (by fun_prop))).mul
          (contDiff_hermiteStep.continuous.comp (by fun_prop))).sub
          ((contDiff_hermiteStep.continuous.comp (by fun_prop)).mul
            (continuous_const.mul (continuous_hermiteStepDeriv.comp (by fun_prop))))
      have hne_A : ∀ x ∈ A, x ≠ 0 := fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hr₁ hx.1)
      have hcont2 : ContinuousOn (fun x : E3 =>
          if x = 0 then 0 else ψ' ε ‖x‖ * inner ℝ (F x) (‖x‖⁻¹ • x)) A := by
        refine ContinuousOn.congr
          (f := fun x : E3 => ψ' ε ‖x‖ * inner ℝ (F x) (‖x‖⁻¹ • x)) ?_
          (fun x hx => by simp [hne_A x hx])
        refine (hψ'_cont.comp continuous_norm).continuousOn.mul
          (hF_cont_A.inner ((continuous_norm.continuousOn.inv₀ fun x hx =>
            norm_ne_zero_iff.mpr (hne_A x hx)).smul continuousOn_id))
      refine ((hcont2.integrableOn_compact hA_comp).integrable_indicator hA_meas).congr
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ A
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, hvan x hx]
    rw [integral_add hint1 hint2] at hdiv0
    have hneg : ∫ x : E3, ψ ε ‖x‖ * (∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i) =
        -(∫ x : E3, if x = 0 then 0 else ψ' ε ‖x‖ * inner ℝ (F x) (‖x‖⁻¹ • x)) := by linarith
    rw [hneg, integral_polar_E3 hint2]
    -- Simplify the polar integral on `Ioi 0`
    have hpolar_eq : ∀ r ∈ Ioi (0 : ℝ),
        r ^ 2 * (∫ θ : sphere (0 : E3) 1,
          (if r • (↑θ : E3) = 0 then 0 else
            ψ' ε ‖r • (↑θ : E3)‖ * inner ℝ (F (r • (↑θ : E3)))
              (‖r • (↑θ : E3)‖⁻¹ • (r • (↑θ : E3)))) ∂σ₁) =
        ψ' ε r * Φ r := by
      intro r (hr : 0 < r)
      have hstep : ∀ θ : sphere (0 : E3) 1,
          (if r • (↑θ : E3) = 0 then 0 else
            ψ' ε ‖r • (↑θ : E3)‖ * inner ℝ (F (r • (↑θ : E3)))
              (‖r • (↑θ : E3)‖⁻¹ • (r • (↑θ : E3)))) =
          ψ' ε r * inner ℝ (F (r • (↑θ : E3))) (↑θ : E3) := by
        intro θ
        have hθ : ‖(↑θ : E3)‖ = 1 := by simp
        have hnr : ‖r • (↑θ : E3)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
        have hne : r • (↑θ : E3) ≠ 0 := by
          intro h; rw [h, norm_zero] at hnr; linarith
        rw [ite_eq_right hne, hnr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      simp_rw [hstep]
      rw [integral_const_mul]
      dsimp only [Φ]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpolar_eq]
    -- Split `ψ' ε r` into its two disjoint bumps on `[r₁, r₁ + ε]` and `[r₂ - ε, r₂]`
    have hdisj : r₁ + ε < r₂ - ε := by dsimp only [ε₀] at hεlt; linarith
    have hψ'_split : ∀ r : ℝ,
        ψ' ε r * Φ r =
        (if r ∈ Ioc r₁ (r₁ + ε) then (1 / ε) * hermiteStepDeriv ((r - r₁) / ε) * Φ r else 0) -
        (if r ∈ Ioc (r₂ - ε) r₂ then (1 / ε) * hermiteStepDeriv ((r₂ - r) / ε) * Φ r else 0) := by
      intro r
      by_cases h1 : r ∈ Ioc r₁ (r₁ + ε)
      · have hnot2 : r ∉ Ioc (r₂ - ε) r₂ := fun h2 => by linarith [h1.2, h2.1]
        have hge1 : 1 ≤ (r₂ - r) / ε := by
          rw [le_div_iff₀ hε]; linarith [h1.2]
        have hstep2 : hermiteStep ((r₂ - r) / ε) = 1 := by
          simp [hermiteStep, show ¬ (r₂ - r) / ε ≤ 0 by linarith, hge1]
        have hd2 : hermiteStepDeriv ((r₂ - r) / ε) = 0 := by
          simp [hermiteStepDeriv, show ¬ (r₂ - r) / ε ≤ 0 by linarith, hge1]
        simp [ψ', h1, hnot2, hstep2, hd2]
      · by_cases h2 : r ∈ Ioc (r₂ - ε) r₂
        · have hge1 : 1 ≤ (r - r₁) / ε := by
            rw [le_div_iff₀ hε]; linarith [h2.1]
          have hstep1 : hermiteStep ((r - r₁) / ε) = 1 := by
            simp [hermiteStep, show ¬ (r - r₁) / ε ≤ 0 by linarith, hge1]
          have hd1 : hermiteStepDeriv ((r - r₁) / ε) = 0 := by
            simp [hermiteStepDeriv, show ¬ (r - r₁) / ε ≤ 0 by linarith, hge1]
          simp [ψ', h1, h2, hstep1, hd1]
        · have hd1 : hermiteStepDeriv ((r - r₁) / ε) = 0 := by
            simp only [mem_Ioc, not_and, not_le] at h1
            by_cases hr_le : r ≤ r₁
            · have : (r - r₁) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
              simp [hermiteStepDeriv, this]
            · push Not at hr_le
              have hr_gt := h1 hr_le
              have : 1 ≤ (r - r₁) / ε := by rw [le_div_iff₀ hε]; linarith
              simp [hermiteStepDeriv, show ¬ (r - r₁) / ε ≤ 0 by linarith, this]
          have hd2 : hermiteStepDeriv ((r₂ - r) / ε) = 0 := by
            simp only [mem_Ioc, not_and, not_le] at h2
            by_cases hr_le : r ≤ r₂ - ε
            · have : 1 ≤ (r₂ - r) / ε := by rw [le_div_iff₀ hε]; linarith
              simp [hermiteStepDeriv, show ¬ (r₂ - r) / ε ≤ 0 by linarith, this]
            · push Not at hr_le
              have hr_gt := h2 hr_le
              have : (r₂ - r) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
              simp [hermiteStepDeriv, this]
          simp [ψ', h1, h2, hd1, hd2]
    have hsub1 : Ioc r₁ (r₁ + ε) ⊆ Ioi (0 : ℝ) := fun r hr => lt_trans hr₁ hr.1
    have hsub2 : Ioc (r₂ - ε) r₂ ⊆ Ioi (0 : ℝ) := fun r hr => by
      change 0 < r; dsimp only [ε₀] at hεlt; linarith [hr.1]
    have hint_g1 : IntegrableOn (fun r => (1 / ε) * hermiteStepDeriv ((r - r₁) / ε) * Φ r)
        (Ioc r₁ (r₁ + ε)) volume := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
      exact ((continuous_const.mul (continuous_hermiteStepDeriv.comp (by
        fun_prop))).continuousOn).mul
        (hΦ_cont.mono fun r hr => ⟨hr.1, by dsimp only [ε₀] at hεlt; linarith [hr.2, hεlt]⟩)
    have hint_g2 : IntegrableOn (fun r => (1 / ε) * hermiteStepDeriv ((r₂ - r) / ε) * Φ r)
        (Ioc (r₂ - ε) r₂) volume := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
      exact ((continuous_const.mul (continuous_hermiteStepDeriv.comp (by
        fun_prop))).continuousOn).mul
        (hΦ_cont.mono fun r hr => ⟨by dsimp only [ε₀] at hεlt; linarith [hr.1, hεlt], hr.2⟩)
    have hI1 : IntegrableOn (fun r => if r ∈ Ioc r₁ (r₁ + ε) then
        (1 / ε) * hermiteStepDeriv ((r - r₁) / ε) * Φ r else 0) (Ioi (0 : ℝ)) volume := by
      refine (hint_g1.integrable_indicator measurableSet_Ioc).integrableOn.congr_fun
        (fun r _ => by simp [indicator]) measurableSet_Ioi
    have hI2 : IntegrableOn (fun r => if r ∈ Ioc (r₂ - ε) r₂ then
        (1 / ε) * hermiteStepDeriv ((r₂ - r) / ε) * Φ r else 0) (Ioi (0 : ℝ)) volume := by
      refine (hint_g2.integrable_indicator measurableSet_Ioc).integrableOn.congr_fun
        (fun r _ => by simp [indicator]) measurableSet_Ioi
    simp_rw [hψ'_split]
    rw [integral_sub hI1 hI2]
    have hS1 : ∫ r in Ioi (0 : ℝ), (if r ∈ Ioc r₁ (r₁ + ε) then
        (1 / ε) * hermiteStepDeriv ((r - r₁) / ε) * Φ r else 0) =
        ∫ r in r₁..(r₁ + ε), (1 / ε) * hermiteStepDeriv ((r - r₁) / ε) * Φ r := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have heq : (fun r => if r ∈ Ioc r₁ (r₁ + ε) then
          (1 / ε) * hermiteStepDeriv ((r - r₁) / ε) * Φ r else 0) =
          (Ioc r₁ (r₁ + ε)).indicator (fun r =>
            (1 / ε) * hermiteStepDeriv ((r - r₁) / ε) * Φ r) := by
        ext r; simp [indicator]
      rw [heq, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub1]
    have hS2 : ∫ r in Ioi (0 : ℝ), (if r ∈ Ioc (r₂ - ε) r₂ then
        (1 / ε) * hermiteStepDeriv ((r₂ - r) / ε) * Φ r else 0) =
        ∫ r in (r₂ - ε)..r₂, (1 / ε) * hermiteStepDeriv ((r₂ - r) / ε) * Φ r := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have heq : (fun r => if r ∈ Ioc (r₂ - ε) r₂ then
          (1 / ε) * hermiteStepDeriv ((r₂ - r) / ε) * Φ r else 0) =
          (Ioc (r₂ - ε) r₂).indicator (fun r =>
            (1 / ε) * hermiteStepDeriv ((r₂ - r) / ε) * Φ r) := by
        ext r; simp [indicator]
      rw [heq, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub2]
    rw [hS1, hS2]; ring
  -- Take `ε = ε₀ / (n + 2) → 0⁺` on both sides
  let seq : ℕ → ℝ := fun n => ε₀ / (n + 2 : ℝ)
  have hseq_pos : ∀ n, 0 < seq n := fun n => div_pos hε₀ (by positivity)
  have hseq_lt : ∀ n, seq n < ε₀ := fun n => by
    dsimp only [seq]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]; nlinarith
  have hseq_tend : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- LHS converges to `∫ x in A, div F x` by dominated convergence
  have hLHS : Tendsto (fun n => ∫ x : E3,
      ψ (seq n) ‖x‖ * (∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i))
      atTop (𝓝 (∫ x in A, ∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i)) := by
    let divF : E3 → ℝ := fun x => ∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i
    have hdivF_cont : ContinuousOn divF A := by
      have hfd_cont : ContinuousOn (fderiv ℝ F) U := fun x hx =>
        ((hF.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv (by decide)).continuousWithinAt
      have hterm : ∀ i : Fin 3, ContinuousOn (fun x : E3 =>
          fderiv ℝ F x (EuclideanSpace.single i 1) i) A := fun i =>
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous.comp_continuousOn
            (hfd_cont.mono hsub))
      change ContinuousOn (fun x : E3 => ∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i) A
      simp_rw [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    rw [← integral_indicator hA_meas]
    refine tendsto_integral_of_dominated_convergence (fun x => A.indicator (fun y => ‖divF y‖) x)
      ?_ ?_ ?_ ?_
    · intro n
      have hvan : ∀ x : E3, x ∉ A → ψ (seq n) ‖x‖ * divF x = 0 := fun x hx => by
        have h0 : ψ (seq n) ‖x‖ = 0 := by
          simp only [A, mem_ofPred_eq, not_and_or, not_le] at hx
          rcases hx with hlt | hgt
          · have h1 : (‖x‖ - r₁) / seq n ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (hseq_pos n).le
            simp [ψ, hermiteStep, h1]
          · have h2 : (r₂ - ‖x‖) / seq n ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (hseq_pos n).le
            simp [ψ, hermiteStep, h2]
        simp [h0]
      have hint_n : Integrable (fun x : E3 => ψ (seq n) ‖x‖ * divF x) volume := by
        have hion := (((hψ_c1 _ (hseq_pos n)).continuous.comp continuous_norm).continuousOn.mul
          hdivF_cont).integrableOn_compact (μ := volume) hA_comp
        refine (hion.integrable_indicator hA_meas).congr (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ A
        · simp [indicator_of_mem hx]
        · simp [indicator_of_notMem hx, hvan x hx]
      exact hint_n.aestronglyMeasurable
    · exact (hdivF_cont.norm.integrableOn_compact hA_comp).integrable_indicator hA_meas
    · intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hxA : x ∈ A
      · simp only [indicator_of_mem hxA, Real.norm_eq_abs, abs_mul]
        have h1 := hermiteStep_mem_Icc ((‖x‖ - r₁) / seq n)
        have h2 := hermiteStep_mem_Icc ((r₂ - ‖x‖) / seq n)
        have hψ_le : |ψ (seq n) ‖x‖| ≤ 1 := by
          dsimp only [ψ]
          rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
          nlinarith [h1.1, h1.2, h2.1, h2.2]
        calc |ψ (seq n) ‖x‖| * |divF x| ≤ 1 * |divF x| :=
              mul_le_mul_of_nonneg_right hψ_le (abs_nonneg _)
          _ = |divF x| := one_mul _
      · have h0 : ψ (seq n) ‖x‖ = 0 := by
          simp only [A, mem_ofPred_eq, not_and_or, not_le] at hxA
          rcases hxA with hlt | hgt
          · have h1 : (‖x‖ - r₁) / seq n ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (hseq_pos n).le
            simp [ψ, hermiteStep, h1]
          · have h2 : (r₂ - ‖x‖) / seq n ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (hseq_pos n).le
            simp [ψ, hermiteStep, h2]
        simp [indicator_of_notMem hxA, h0]
    · -- Pointwise a.e. convergence (holds everywhere except the two spheres `‖x‖ = r₁`, `‖x‖ = r₂`,
      -- which have measure 0)
      have hsph0 : ∀ r : ℝ, volume (sphere (0 : E3) r) = 0 := fun r =>
        Measure.addHaar_sphere volume 0 r
      have hae : ∀ᵐ x : E3 ∂volume, ‖x‖ ≠ r₁ ∧ ‖x‖ ≠ r₂ := by
        have h1 : ∀ᵐ x : E3 ∂volume, x ∉ sphere (0 : E3) r₁ := by
          rw [ae_iff]
          have : {a : E3 | ¬ a ∉ sphere (0 : E3) r₁} = sphere (0 : E3) r₁ := by ext x; simp
          rw [this]; exact hsph0 r₁
        have h2 : ∀ᵐ x : E3 ∂volume, x ∉ sphere (0 : E3) r₂ := by
          rw [ae_iff]
          have : {a : E3 | ¬ a ∉ sphere (0 : E3) r₂} = sphere (0 : E3) r₂ := by ext x; simp
          rw [this]; exact hsph0 r₂
        filter_upwards [h1, h2] with x hx1 hx2
        exact ⟨by simpa [mem_sphere_zero_iff_norm] using hx1,
          by simpa [mem_sphere_zero_iff_norm] using hx2⟩
      filter_upwards [hae] with x ⟨hx1, hx2⟩
      by_cases hxA : x ∈ A
      · simp only [indicator_of_mem hxA]
        have hlt1 : r₁ < ‖x‖ := lt_of_le_of_ne hxA.1 (Ne.symm hx1)
        have hlt2 : ‖x‖ < r₂ := lt_of_le_of_ne hxA.2 hx2
        have hev : ∀ᶠ n in atTop, ψ (seq n) ‖x‖ * divF x = divF x := by
          have hpos : 0 < min (‖x‖ - r₁) (r₂ - ‖x‖) := lt_min (by linarith) (by linarith)
          filter_upwards [hseq_tend.eventually (gt_mem_nhds hpos)] with n hn
          have h1 : 1 ≤ (‖x‖ - r₁) / seq n := by
            rw [le_div_iff₀ (hseq_pos n)]
            linarith [le_of_lt (lt_of_lt_of_le hn (min_le_left _ _))]
          have h2 : 1 ≤ (r₂ - ‖x‖) / seq n := by
            rw [le_div_iff₀ (hseq_pos n)]
            linarith [le_of_lt (lt_of_lt_of_le hn (min_le_right _ _))]
          have hp1 : hermiteStep ((‖x‖ - r₁) / seq n) = 1 := by
            simp [hermiteStep, show ¬ (‖x‖ - r₁) / seq n ≤ 0 by linarith, h1]
          have hp2 : hermiteStep ((r₂ - ‖x‖) / seq n) = 1 := by
            simp [hermiteStep, show ¬ (r₂ - ‖x‖) / seq n ≤ 0 by linarith, h2]
          simp [ψ, hp1, hp2]
        exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
      · simp only [indicator_of_notMem hxA]
        have h0 : ∀ n, ψ (seq n) ‖x‖ * divF x = 0 := fun n => by
          simp only [A, mem_ofPred_eq, not_and_or, not_le] at hxA
          rcases hxA with hlt | hgt
          · have h1 : (‖x‖ - r₁) / seq n ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (hseq_pos n).le
            simp [ψ, hermiteStep, h1]
          · have h2 : (r₂ - ‖x‖) / seq n ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (hseq_pos n).le
            simp [ψ, hermiteStep, h2]
        change Tendsto (fun n => ψ (seq n) ‖x‖ * divF x) atTop (𝓝 0)
        simp_rw [h0]; exact tendsto_const_nhds
  -- RHS converges to `Φ r₂ - Φ r₁` by continuity of `Φ` at `r₂` and `r₁`
  have hRHS1 : Tendsto (fun n => ∫ r in r₁..(r₁ + seq n),
      (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) * Φ r) atTop (𝓝 (Φ r₁)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hcont1 : ContinuousWithinAt Φ (Icc r₁ r₂) r₁ := hΦ_cont r₁ ⟨le_refl r₁, h12.le⟩
    obtain ⟨η₁, hη₁, hη₁_bound⟩ := Metric.continuousWithinAt_iff.mp hcont1 (δ / 2) (half_pos hδ)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseq_tend) (min (η₁ / 2) ε₀)
      (lt_min (half_pos hη₁) hε₀)
    refine ⟨N, fun n hn => ?_⟩
    have hsn_lt : seq n < min (η₁ / 2) ε₀ := by
      have := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_pos n)] at this; exact this
    have hsn_η : seq n < η₁ / 2 := lt_of_lt_of_le hsn_lt (min_le_left _ _)
    have hweight : ∫ r in r₁..(r₁ + seq n),
        (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) = 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := r₁) (b := r₁ + seq n)
        (f := fun r => hermiteStep ((r - r₁) / seq n))
        (f' := fun r => (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n))
        (fun r _ => by
          have hlin : HasDerivAt (fun s : ℝ => (s - r₁) / seq n) (1 / seq n) r := by
            simpa using ((hasDerivAt_id r).sub_const r₁).div_const (seq n)
          have hd : HasDerivAt (fun s : ℝ => hermiteStep ((s - r₁) / seq n))
              (hermiteStepDeriv ((r - r₁) / seq n) * (1 / seq n)) r := by
            simpa [Function.comp_def] using (hasDerivAt_hermiteStep ((r - r₁) / seq n)).comp r hlin
          convert hd using 1; ring)
        ((continuous_const.mul (continuous_hermiteStepDeriv.comp (by fun_prop))).intervalIntegrable
          r₁ (r₁ + seq n))
      rw [h]
      have h1 : (r₁ + seq n - r₁) / seq n = 1 := by field_simp [(hseq_pos n).ne']; ring
      have h0 : (r₁ - r₁) / seq n = 0 := by simp
      rw [h1, h0]; simp [hermiteStep]
    have hint_w : IntervalIntegrable
        (fun r => (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n)) volume r₁ (r₁ + seq n) :=
      (continuous_const.mul (continuous_hermiteStepDeriv.comp (by fun_prop))).intervalIntegrable _ _
    have hint_wΦ : IntervalIntegrable
        (fun r => (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) * Φ r)
        volume r₁ (r₁ + seq n) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith [hseq_pos n])]
      exact ((continuous_const.mul (continuous_hermiteStepDeriv.comp (by
        fun_prop))).continuousOn).mul
        (hΦ_cont.mono fun r hr => ⟨hr.1, by
          have hlt := hseq_lt n; dsimp only [ε₀] at hlt; linarith [hr.2]⟩)
    rw [Real.dist_eq]
    have hdiff : (∫ r in r₁..(r₁ + seq n),
        (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) * Φ r) - Φ r₁ =
        ∫ r in r₁..(r₁ + seq n),
          (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) * (Φ r - Φ r₁) := by
      have hmul : Φ r₁ = ∫ r in r₁..(r₁ + seq n),
          (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) * Φ r₁ := by
        rw [intervalIntegral.integral_mul_const, hweight, one_mul]
      conv_lhs => rw [hmul]
      rw [← intervalIntegral.integral_sub hint_wΦ (hint_w.mul_const _)]
      refine intervalIntegral.integral_congr fun r _ => by ring
    rw [hdiff]
    have hle : |∫ r in r₁..(r₁ + seq n),
        (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) * (Φ r - Φ r₁)| ≤
        ∫ r in r₁..(r₁ + seq n),
          (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) * (δ / 2) := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by linarith [hseq_pos n] : r₁ ≤ r₁ + seq n)
        (f := fun r => (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) * (Φ r - Φ r₁))
      have hint_diff : IntervalIntegrable
          (fun r => (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) * (Φ r - Φ r₁))
          volume r₁ (r₁ + seq n) := by
        convert hint_wΦ.sub (hint_w.mul_const (Φ r₁)) using 1
        ext r; ring
      refine le_trans h1 (intervalIntegral.integral_mono_on (by linarith [hseq_pos n])
        hint_diff.abs (hint_w.mul_const _) fun r hr => ?_)
      have hw_nn : 0 ≤ (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) :=
        mul_nonneg (by positivity) (hermiteStepDeriv_nonneg _)
      rw [abs_mul, abs_of_nonneg hw_nn]
      refine mul_le_mul_of_nonneg_left ?_ hw_nn
      have hrmem : r ∈ Icc r₁ r₂ := ⟨hr.1, by
        have hlt := hseq_lt n; dsimp only [ε₀] at hlt; linarith [hr.2]⟩
      have hdist : dist r r₁ < η₁ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
      exact le_of_lt (by simpa [Real.dist_eq] using hη₁_bound hrmem hdist)
    rw [intervalIntegral.integral_mul_const, hweight, one_mul] at hle
    linarith
  have hRHS2 : Tendsto (fun n => ∫ r in (r₂ - seq n)..r₂,
      (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) * Φ r) atTop (𝓝 (Φ r₂)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hcont2 : ContinuousWithinAt Φ (Icc r₁ r₂) r₂ := hΦ_cont r₂ ⟨h12.le, le_refl r₂⟩
    obtain ⟨η₂, hη₂, hη₂_bound⟩ := Metric.continuousWithinAt_iff.mp hcont2 (δ / 2) (half_pos hδ)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseq_tend) (min (η₂ / 2) ε₀)
      (lt_min (half_pos hη₂) hε₀)
    refine ⟨N, fun n hn => ?_⟩
    have hsn_lt : seq n < min (η₂ / 2) ε₀ := by
      have := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_pos n)] at this; exact this
    have hsn_η : seq n < η₂ / 2 := lt_of_lt_of_le hsn_lt (min_le_left _ _)
    have hweight : ∫ r in (r₂ - seq n)..r₂,
        (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) = 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := r₂ - seq n) (b := r₂)
        (f := fun r => -(hermiteStep ((r₂ - r) / seq n)))
        (f' := fun r => (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n))
        (fun r _ => by
          have hlin : HasDerivAt (fun s : ℝ => (r₂ - s) / seq n) ((0 - 1) / seq n) r :=
            ((hasDerivAt_const r r₂).sub (hasDerivAt_id r)).div_const (seq n)
          have hd : HasDerivAt (fun s : ℝ => hermiteStep ((r₂ - s) / seq n))
              (hermiteStepDeriv ((r₂ - r) / seq n) * ((0 - 1) / seq n)) r := by
            simpa [Function.comp_def] using (hasDerivAt_hermiteStep ((r₂ - r) / seq n)).comp r hlin
          have hneg := hd.neg
          convert hneg using 1; ring)
        ((continuous_const.mul (continuous_hermiteStepDeriv.comp (by fun_prop))).intervalIntegrable
          (r₂ - seq n) r₂)
      rw [h]
      have h0 : (r₂ - r₂) / seq n = 0 := by simp
      have h1 : (r₂ - (r₂ - seq n)) / seq n = 1 := by field_simp [(hseq_pos n).ne']; ring
      rw [h0, h1]; simp [hermiteStep]
    have hint_w : IntervalIntegrable
        (fun r => (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n)) volume (r₂ - seq n) r₂ :=
      (continuous_const.mul (continuous_hermiteStepDeriv.comp (by fun_prop))).intervalIntegrable _ _
    have hint_wΦ : IntervalIntegrable
        (fun r => (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) * Φ r)
        volume (r₂ - seq n) r₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith [hseq_pos n])]
      exact ((continuous_const.mul (continuous_hermiteStepDeriv.comp (by
        fun_prop))).continuousOn).mul
        (hΦ_cont.mono fun r hr => ⟨by
          have hlt := hseq_lt n; dsimp only [ε₀] at hlt; linarith [hr.1], hr.2⟩)
    rw [Real.dist_eq]
    have hdiff : (∫ r in (r₂ - seq n)..r₂,
        (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) * Φ r) - Φ r₂ =
        ∫ r in (r₂ - seq n)..r₂,
          (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) * (Φ r - Φ r₂) := by
      have hmul : Φ r₂ = ∫ r in (r₂ - seq n)..r₂,
          (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) * Φ r₂ := by
        rw [intervalIntegral.integral_mul_const, hweight, one_mul]
      conv_lhs => rw [hmul]
      rw [← intervalIntegral.integral_sub hint_wΦ (hint_w.mul_const _)]
      refine intervalIntegral.integral_congr fun r _ => by ring
    rw [hdiff]
    have hle : |∫ r in (r₂ - seq n)..r₂,
        (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) * (Φ r - Φ r₂)| ≤
        ∫ r in (r₂ - seq n)..r₂,
          (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) * (δ / 2) := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by linarith [hseq_pos n] : r₂ - seq n ≤ r₂)
        (f := fun r => (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) * (Φ r - Φ r₂))
      have hint_diff : IntervalIntegrable
          (fun r => (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) * (Φ r - Φ r₂))
          volume (r₂ - seq n) r₂ := by
        convert hint_wΦ.sub (hint_w.mul_const (Φ r₂)) using 1
        ext r; ring
      refine le_trans h1 (intervalIntegral.integral_mono_on (by linarith [hseq_pos n])
        hint_diff.abs (hint_w.mul_const _) fun r hr => ?_)
      have hw_nn : 0 ≤ (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) :=
        mul_nonneg (by positivity) (hermiteStepDeriv_nonneg _)
      rw [abs_mul, abs_of_nonneg hw_nn]
      refine mul_le_mul_of_nonneg_left ?_ hw_nn
      have hrmem : r ∈ Icc r₁ r₂ := ⟨by
        have hlt := hseq_lt n; dsimp only [ε₀] at hlt; linarith [hr.1], hr.2⟩
      have hdist : dist r r₂ < η₂ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]; linarith [hr.1]
      exact le_of_lt (by simpa [Real.dist_eq] using hη₂_bound hrmem hdist)
    rw [intervalIntegral.integral_mul_const, hweight, one_mul] at hle
    linarith
  have hRHS := hRHS2.sub hRHS1
  have hLHS' : Tendsto (fun n =>
      (∫ r in (r₂ - seq n)..r₂, (1 / seq n) * hermiteStepDeriv ((r₂ - r) / seq n) * Φ r) -
      (∫ r in r₁..(r₁ + seq n), (1 / seq n) * hermiteStepDeriv ((r - r₁) / seq n) * Φ r))
      atTop (𝓝 (∫ x in A, ∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i)) :=
    hLHS.congr fun n => hident (seq n) (hseq_pos n) (hseq_lt n)
  exact tendsto_nhds_unique hLHS' hRHS

/-! ### Section 4a: Harmonicity, zero spherical mean, and decay of difference `(w, q)` -/

private lemma pderiv_comm_E3 {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    fderiv ℝ (fun y : E3 => fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
    fderiv ℝ (fun y : E3 => fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1) := by
  rw [← fderiv_fderiv_apply_eq hf, ← fderiv_fderiv_apply_eq hf]
  exact hf.isSymmSndFDerivAt (by simp) _ _

private lemma laplacian_q_eq_zero {η a : ℝ} (_ : 0 < η) {w : E3 → E3} {q : E3 → ℝ}
    (hw_c : ContDiffOn ℝ ∞ w {x : E3 | a < ‖x‖})
    (hq_c : ContDiffOn ℝ ∞ q {x : E3 | a < ‖x‖})
    (hstokes : ∀ x : E3, a < ‖x‖ →
      η • Δ w x = gradient q x ∧ ∑ i : Fin 3, fderiv ℝ w x (EuclideanSpace.single i 1) i = 0)
    {x : E3} (hx : a < ‖x‖) : Δ q x = 0 := by
  have hΩ_open : IsOpen {y : E3 | a < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hΩ_nhds : {y : E3 | a < ‖y‖} ∈ 𝓝 x := hΩ_open.mem_nhds hx
  have hq_c2 : ContDiffAt ℝ 2 q x := (hq_c.contDiffAt hΩ_nhds).of_le (by decide)
  have hw_c3 : ContDiffAt ℝ 3 w x := (hw_c.contDiffAt hΩ_nhds).of_le (by decide)
  rw [laplacian_eq_sum_fderiv_pderiv hq_c2]
  -- On `Ω`, `∂_i q y = η * ∑ k, ∂_k (∂_k w_i) y`.
  have hpderiv_q : ∀ i : Fin 3,
      (fun y : E3 => fderiv ℝ q y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
      fun y : E3 => η * ∑ k : Fin 3,
        fderiv ℝ (fun z => fderiv ℝ (fun u => w u i) z (EuclideanSpace.single k 1)) y
          (EuclideanSpace.single k 1) := by
    intro i
    filter_upwards [hΩ_nhds] with y hy
    have hwy_c2 : ContDiffAt ℝ 2 w y := (hw_c.contDiffAt (hΩ_open.mem_nhds hy)).of_le (by decide)
    have hwyi_c2 : ContDiffAt ℝ 2 (fun z => w z i) y :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp y hwy_c2
    have heq := congr_arg (fun v : E3 => v i) (hstokes y hy).1
    rw [PiLp.smul_apply, smul_eq_mul, laplacian_apply_E3 hwy_c2 i, gradient_apply_E3 i,
      laplacian_eq_sum_fderiv_pderiv hwyi_c2] at heq
    exact heq.symm
  -- Differentiate wrt `e_i` and commute `∂_i` past both `∂_k`'s
  have hstep : ∀ i : Fin 3,
      fderiv ℝ (fun y : E3 => fderiv ℝ q y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) =
      η * ∑ k : Fin 3,
        fderiv ℝ (fun y : E3 => fderiv ℝ (fun z : E3 =>
          fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) y
            (EuclideanSpace.single k 1)) x (EuclideanSpace.single k 1) := by
    intro i
    rw [(hpderiv_q i).fderiv_eq]
    have hwi_c3 : ContDiffAt ℝ 3 (fun u : E3 => w u i) x :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hw_c3
    have hdk_c2 : ∀ k : Fin 3,
        ContDiffAt ℝ 2 (fun z : E3 =>
          fderiv ℝ (fun u => w u i) z (EuclideanSpace.single k 1)) x := fun k => by
      let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)
      exact ev.contDiff.contDiffAt.comp x (hwi_c3.fderiv_right (m := 2) (by decide))
    have hdkk_diff : ∀ k : Fin 3,
        DifferentiableAt ℝ (fun y : E3 =>
          fderiv ℝ (fun z => fderiv ℝ (fun u => w u i) z (EuclideanSpace.single k 1)) y
            (EuclideanSpace.single k 1)) x := fun k => by
      let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)
      exact (ev.contDiff.contDiffAt.comp x
        ((hdk_c2 k).fderiv_right (m := 1) (by decide))).differentiableAt (by decide)
    have hsum_fd : HasFDerivAt (fun y : E3 => ∑ k : Fin 3,
        fderiv ℝ (fun z => fderiv ℝ (fun u => w u i) z (EuclideanSpace.single k 1)) y
          (EuclideanSpace.single k 1))
        (∑ k : Fin 3, fderiv ℝ (fun y : E3 =>
          fderiv ℝ (fun z => fderiv ℝ (fun u => w u i) z (EuclideanSpace.single k 1)) y
            (EuclideanSpace.single k 1)) x) x := by
      simp_rw [Fin.sum_univ_three]
      exact ((hdkk_diff 0).hasFDerivAt.add (hdkk_diff 1).hasFDerivAt).add (hdkk_diff 2).hasFDerivAt
    rw [(hsum_fd.const_mul η).fderiv]
    simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    -- Commute `∂_i ∂_k (∂_k w_i) = ∂_k ∂_i (∂_k w_i) = ∂_k ∂_k (∂_i w_i)`
    rw [pderiv_comm_E3 (hdk_c2 k) i k]
    have hcomm_ev : (fun y : E3 =>
        fderiv ℝ (fun z => fderiv ℝ (fun u => w u i) z (EuclideanSpace.single k 1)) y
          (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
        fun y : E3 =>
        fderiv ℝ (fun z => fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single k 1) := by
      filter_upwards [hwi_c3.eventually (by decide : (3 : WithTop ℕ∞) ≠ ∞)] with y hy
      exact pderiv_comm_E3 (hy.of_le (by decide)) i k
    rw [hcomm_ev.fderiv_eq]
  simp_rw [hstep]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner_zero : ∀ k : Fin 3,
      ∑ i : Fin 3,
        fderiv ℝ (fun y : E3 => fderiv ℝ (fun z : E3 =>
          fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) y
            (EuclideanSpace.single k 1)) x (EuclideanSpace.single k 1) = 0 := by
    intro k
    have hdii_c2 : ∀ i : Fin 3,
        ContDiffAt ℝ 2 (fun z : E3 =>
          fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) x := fun i => by
      let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
      have hwi_c3' : ContDiffAt ℝ 3 (fun u : E3 => w u i) x :=
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hw_c3
      exact ev.contDiff.contDiffAt.comp x (hwi_c3'.fderiv_right (m := 2) (by decide))
    have hsum_zero : (fun z : E3 => ∑ i : Fin 3,
        fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hΩ_nhds] with z hz
      have hwz_diff : DifferentiableAt ℝ w z :=
        (hw_c.contDiffAt (hΩ_open.mem_nhds hz)).differentiableAt (by decide)
      have hdiv := (hstokes z hz).2
      rw [← hdiv]
      refine Finset.sum_congr rfl fun i _ => (fderiv_coord_E3 hwz_diff _ i).symm
    have hfd1_zero : (fun y : E3 => ∑ i : Fin 3,
        fderiv ℝ (fun z => fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single k 1)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hfd_sum : ∀ᶠ y in 𝓝 x,
          fderiv ℝ (fun z : E3 => ∑ i : Fin 3,
            fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) y
              (EuclideanSpace.single k 1) =
          ∑ i : Fin 3,
            fderiv ℝ (fun z => fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) y
              (EuclideanSpace.single k 1) := by
        have hdiff_all : ∀ᶠ y in 𝓝 x, ∀ i : Fin 3,
            DifferentiableAt ℝ (fun z =>
              fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) y := by
          have h0 := ((hdii_c2 0).eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono
            fun y hy => hy.differentiableAt (by decide)
          have h1 := ((hdii_c2 1).eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono
            fun y hy => hy.differentiableAt (by decide)
          have h2 := ((hdii_c2 2).eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono
            fun y hy => hy.differentiableAt (by decide)
          filter_upwards [h0, h1, h2] with y hy0 hy1 hy2 i
          fin_cases i
          · exact hy0
          · exact hy1
          · exact hy2
        filter_upwards [hdiff_all] with y hy
        have hsum_d : HasFDerivAt (fun z : E3 => ∑ i : Fin 3,
            fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1))
            (∑ i : Fin 3, fderiv ℝ (fun z =>
              fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) y) y := by
          simp_rw [Fin.sum_univ_three]
          exact ((hy 0).hasFDerivAt.add (hy 1).hasFDerivAt).add (hy 2).hasFDerivAt
        rw [hsum_d.fderiv]
        simp []
      filter_upwards [hfd_sum, hsum_zero.eventuallyEq_nhds] with y hy hy0
      rw [← hy, hy0.fderiv_eq, fderiv_const_apply]; rfl
    have hdiff_i : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : E3 =>
        fderiv ℝ (fun z => fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single k 1)) x := fun i => by
      let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)
      exact (ev.contDiff.contDiffAt.comp x
        ((hdii_c2 i).fderiv_right (m := 1) (by decide))).differentiableAt (by decide)
    have hsum_d2 : HasFDerivAt (fun y : E3 => ∑ i : Fin 3,
        fderiv ℝ (fun z => fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single k 1))
        (∑ i : Fin 3, fderiv ℝ (fun y : E3 =>
          fderiv ℝ (fun z => fderiv ℝ (fun u => w u i) z (EuclideanSpace.single i 1)) y
            (EuclideanSpace.single k 1)) x) x := by
      simp_rw [Fin.sum_univ_three]
      exact ((hdiff_i 0).hasFDerivAt.add (hdiff_i 1).hasFDerivAt).add (hdiff_i 2).hasFDerivAt
    have h0 := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1))
      (hsum_d2.fderiv.symm.trans (hfd1_zero.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))))
    simpa [FunLike.coe_sum, Finset.sum_apply] using h0
  simp [hinner_zero]

private lemma laplacian_inv_norm_E3 {x : E3} (hx : x ≠ 0) :
    Δ (fun y : E3 => (1 : ℝ) / ‖y‖) x = 0 := by
  have h := laplacian_div_norm_pow (f := fun _ : E3 => (1 : ℝ)) 1 hx contDiffAt_const
  have h1 : (fun y : E3 => (1 : ℝ) / ‖y‖ ^ 1) = fun y : E3 => (1 : ℝ) / ‖y‖ := by ext y; simp
  rw [h1] at h
  have hΔc : Δ (fun _ : E3 => (1 : ℝ)) x = 0 := by
    rw [InnerProductSpace.laplacian_const]; rfl
  have hfd : ∀ k : Fin 3, fderiv ℝ (fun _ : E3 => (1 : ℝ)) x (EuclideanSpace.single k 1) = 0 :=
    fun k => by rw [fderiv_const_apply]; rfl
  rw [h, hΔc]
  simp []

private lemma q_decay_inv_r {a : ℝ} (ha : 0 < a) {q : E3 → ℝ}
    (hq_cont : ContinuousOn q {x : E3 | a ≤ ‖x‖})
    (hq_c2 : ContDiffOn ℝ 2 q {x : E3 | a < ‖x‖})
    (hq_harm : ∀ x : E3, a < ‖x‖ → Δ q x = 0)
    (hq_inf : Tendsto q (cocompact E3) (𝓝 0)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : E3, a ≤ ‖x‖ → |q x| ≤ C₀ / ‖x‖ := by
  have hsph_comp : IsCompact (sphere (0 : E3) a) := isCompact_sphere 0 a
  have hsph_sub : sphere (0 : E3) a ⊆ {x : E3 | a ≤ ‖x‖} := fun x hx => by
    change a ≤ ‖x‖; rw [mem_sphere_zero_iff_norm.mp hx]
  obtain ⟨M, hM⟩ := hsph_comp.bddAbove_image
    ((continuous_abs.comp_continuousOn (hq_cont.mono hsph_sub)))
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hM₀_bd : ∀ x : E3, ‖x‖ = a → |q x| ≤ M₀ := fun x hx =>
    le_trans (hM ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩) (le_max_left M 0)
  refine ⟨M₀ * a, mul_nonneg hM₀_nn ha.le, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx with hxa | hxa
  · rw [← hxa, mul_div_cancel_right₀ _ ha.ne']
    exact hM₀_bd x hxa.symm
  · -- For any `ε > 0`, apply `weak_max_principle_subharmonic` on `{a < ‖y‖ < R}` for large `R`
    have hstep : ∀ ε : ℝ, 0 < ε → |q x| ≤ M₀ * a / ‖x‖ + ε := by
      intro ε hε
      have hev := hq_inf.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
      rw [Filter.Eventually, mem_cocompact] at hev
      obtain ⟨K₀, hK₀_comp, hK₀_sub⟩ := hev
      obtain ⟨R₀, hR₀⟩ := hK₀_comp.isBounded.subset_closedBall (0 : E3)
      let R : ℝ := max (max R₀ ‖x‖) a + 1
      have hRa : a < R := by dsimp only [R]; linarith [le_max_right (max R₀ ‖x‖) a]
      have hRx : ‖x‖ < R := by
        dsimp only [R]; linarith [le_trans (le_max_right R₀ ‖x‖) (le_max_left (max R₀ ‖x‖) a)]
      have hR_bd : ∀ y : E3, ‖y‖ = R → |q y| ≤ ε := fun y hy => by
        have hy_not : y ∉ K₀ := fun hyK => by
          have hle : ‖y‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hyK
          have h1 : R₀ < R := by
            dsimp only [R]; linarith [le_trans (le_max_left R₀ ‖x‖) (le_max_left (max R₀ ‖x‖) a)]
          linarith
        have hmem : q y ∈ Metric.ball (0 : ℝ) ε := hK₀_sub hy_not
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
        exact le_of_lt hmem
      let V : Set E3 := {y : E3 | a < ‖y‖ ∧ ‖y‖ < R}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hV_bdd : Bornology.IsBounded V :=
        (isBounded_ball (x := (0 : E3)) (r := R)).subset fun y hy => by
          simpa [Metric.mem_ball, dist_zero_right] using hy.2
      have hcl_sub : closure V ⊆ {y : E3 | a ≤ ‖y‖ ∧ ‖y‖ ≤ R} :=
        closure_minimal (fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
      have hfr_sub : frontier V ⊆ {y : E3 | ‖y‖ = a ∨ ‖y‖ = R} := by
        intro y hy
        have hcl := hcl_sub hy.1
        have hnotV : y ∉ V := by
          have hy2 := hy.2
          rwa [hV_open.interior_eq] at hy2
        by_contra hne
        change ¬ (‖y‖ = a ∨ ‖y‖ = R) at hne
        rw [not_or] at hne
        exact hnotV ⟨lt_of_le_of_ne hcl.1 (Ne.symm hne.1), lt_of_le_of_ne hcl.2 hne.2⟩
      have hinv_c2 : ContDiffOn ℝ 2 (fun y : E3 => (1 : ℝ) / ‖y‖) V := fun y hy =>
        (contDiffAt_const.div (contDiffAt_id.norm ℝ (norm_pos_iff.mp (lt_trans ha hy.1)))
          (ne_of_gt (lt_trans ha hy.1))).contDiffWithinAt
      have hinv_cont : ContinuousOn (fun y : E3 => (1 : ℝ) / ‖y‖) (closure V) :=
        continuousOn_const.div continuous_norm.continuousOn fun y hy =>
          ne_of_gt (lt_of_lt_of_le ha (hcl_sub hy).1)
      have hbound_sign : ∀ s : ℝ, |s| = 1 → s * q x - M₀ * a * ((1 : ℝ) / ‖x‖) ≤ ε := by
        intro s hs
        let u : E3 → ℝ := fun y => s * q y - M₀ * a * ((1 : ℝ) / ‖y‖)
        have hu_cont : ContinuousOn u (closure V) :=
          (continuousOn_const.mul (hq_cont.mono fun y hy => (hcl_sub hy).1)).sub
            (continuousOn_const.mul hinv_cont)
        have hu_c2 : ContDiffOn ℝ 2 u V :=
          (contDiffOn_const.mul (hq_c2.mono fun y (hy : y ∈ V) => hy.1)).sub
            (contDiffOn_const.mul hinv_c2)
        have hu_sub : ∀ y ∈ V, 0 ≤ Δ u y := fun y hy => by
          have hyne : y ≠ 0 := norm_pos_iff.mp (lt_trans ha hy.1)
          have hqy_c2 : ContDiffAt ℝ 2 q y :=
            hq_c2.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hy.1)
          have hinv_at : ContDiffAt ℝ 2 (fun z : E3 => (1 : ℝ) / ‖z‖) y :=
            hinv_c2.contDiffAt (hV_open.mem_nhds hy)
          have hdecomp : u = fun z => s * q z + (-(M₀ * a)) * ((1 : ℝ) / ‖z‖) := by
            ext z; dsimp only [u]; ring
          rw [hdecomp, laplacian_add_E3 (contDiffAt_const.mul hqy_c2)
            (contDiffAt_const.mul hinv_at),
            laplacian_const_mul_E3 s hqy_c2,
            laplacian_const_mul_E3 (-(M₀ * a)) hinv_at,
            hq_harm y hy.1, laplacian_inv_norm_E3 hyne]
          norm_num
        have hu_fr : ∀ y ∈ frontier V, u y ≤ ε := fun y hy => by
          rcases hfr_sub hy with hya' | hyR'
          · have hqle : s * q y ≤ M₀ := by
              have h1 : s * q y ≤ |s * q y| := le_abs_self _
              rw [abs_mul, hs, one_mul] at h1
              exact le_trans h1 (hM₀_bd y hya')
            dsimp only [u]
            rw [hya', show M₀ * a * (1 / a) = M₀ by field_simp [ha.ne']]
            linarith
          · have hqle : s * q y ≤ ε := by
              have h1 : s * q y ≤ |s * q y| := le_abs_self _
              rw [abs_mul, hs, one_mul] at h1
              exact le_trans h1 (hR_bd y hyR')
            dsimp only [u]
            have hnn : 0 ≤ M₀ * a * (1 / ‖y‖) := by positivity
            linarith
        exact weak_max_principle_subharmonic hV_open hV_bdd hu_cont hu_c2 hu_sub hu_fr x
          (subset_closure ⟨hxa, hRx⟩)
      have hpos_s := hbound_sign 1 (by norm_num)
      have hneg_s := hbound_sign (-1) (by norm_num)
      rw [abs_le]
      constructor <;> linarith [show M₀ * a * (1 / ‖x‖) = M₀ * a / ‖x‖ by ring]
    by_contra hgt
    push Not at hgt
    have := hstep ((|q x| - M₀ * a / ‖x‖) / 2) (by linarith)
    linarith

private lemma sphere_avg_q_eq_zero {η a : ℝ} (hη : 0 < η) (ha : 0 < a)
    {w : E3 → E3} {q : E3 → ℝ}
    (hw_c : ContDiffOn ℝ ∞ w {x : E3 | a < ‖x‖})
    (hq_c : ContDiffOn ℝ ∞ q {x : E3 | a < ‖x‖})
    (hstokes : ∀ x : E3, a < ‖x‖ →
      η • Δ w x = gradient q x ∧ ∑ i : Fin 3, fderiv ℝ w x (EuclideanSpace.single i 1) i = 0)
    (hq_inf : Tendsto q (cocompact E3) (𝓝 0))
    {r : ℝ} (hr : a < r) :
    ∫ θ : sphere (0 : E3) 1, q (r • (↑θ : E3)) ∂σ₁ = 0 := by
  let Ω : Set E3 := {x : E3 | a < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  -- Define `curlW` and `F(x) = curlW x ⨯₃ x` on `E3`
  let p : Fin 3 → Fin 3 → E3 → ℝ := fun j i x =>
    fderiv ℝ (fun y : E3 => w y i) x (EuclideanSpace.single j 1)
  let curlW : E3 → E3 := fun x =>
    WithLp.toLp 2 ![p 1 2 x - p 2 1 x, p 2 0 x - p 0 2 x, p 0 1 x - p 1 0 x]
  let F : E3 → E3 := fun x => WithLp.toLp 2 ((curlW x : Fin 3 → ℝ) ⨯₃ (x : Fin 3 → ℝ))
  have hp_c2 : ∀ j i : Fin 3, ContDiffOn ℝ 2 (p j i) Ω := fun j i x hx => by
    have hwi : ContDiffAt ℝ 3 (fun y : E3 => w y i) x :=
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
        ((hw_c.contDiffAt (hΩ_open.mem_nhds hx)).of_le (by decide)))
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp x
      (hwi.fderiv_right (m := 2) (by decide))).contDiffWithinAt
  have hF_c1 : ContDiffOn ℝ 1 F Ω := by
    intro x hx
    have hF_coord : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun y : E3 => F y i) x := by
      intro i
      have hp1 : ∀ j k : Fin 3, ContDiffAt ℝ 1 (p j k) x := fun j k =>
        ((hp_c2 j k).contDiffAt (hΩ_open.mem_nhds hx)).of_le (by decide)
      have hx1 : ∀ k : Fin 3, ContDiffAt ℝ 1 (fun y : E3 => y k) x := fun k =>
        (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.contDiffAt
      fin_cases i
      · change ContDiffAt ℝ 1 (fun y : E3 =>
            (p 2 0 y - p 0 2 y) * y 2 - (p 0 1 y - p 1 0 y) * y 1) x
        exact (((hp1 2 0).sub (hp1 0 2)).mul (hx1 2)).sub (((hp1 0 1).sub (hp1 1 0)).mul (hx1 1))
      · change ContDiffAt ℝ 1 (fun y : E3 =>
            (p 0 1 y - p 1 0 y) * y 0 - (p 1 2 y - p 2 1 y) * y 2) x
        exact (((hp1 0 1).sub (hp1 1 0)).mul (hx1 0)).sub (((hp1 1 2).sub (hp1 2 1)).mul (hx1 2))
      · change ContDiffAt ℝ 1 (fun y : E3 =>
            (p 1 2 y - p 2 1 y) * y 1 - (p 2 0 y - p 0 2 y) * y 0) x
        exact (((hp1 1 2).sub (hp1 2 1)).mul (hx1 1)).sub (((hp1 2 0).sub (hp1 0 2)).mul (hx1 0))
    let eL : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv
    have hpi : ContDiffAt ℝ 1 (fun y : E3 => (fun i : Fin 3 => F y i)) x :=
      contDiffAt_pi.mpr hF_coord
    exact (eL.contDiff.contDiffAt.comp x hpi).contDiffWithinAt
  -- Key identity: `div F x = -(1 / η) * inner ℝ x (gradient q x)` for all `x ∈ Ω`
  have hdivF : ∀ x ∈ Ω,
      (∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i) =
      -(1 / η) * inner ℝ x (gradient q x) := by
    intro x hx
    have hΩx : Ω ∈ 𝓝 x := hΩ_open.mem_nhds hx
    have hw_c3 : ContDiffAt ℝ 3 w x := (hw_c.contDiffAt hΩx).of_le (by decide)
    have hw_c2 : ContDiffAt ℝ 2 w x := hw_c3.of_le (by decide)
    have hF_diff : DifferentiableAt ℝ F x := (hF_c1.contDiffAt hΩx).differentiableAt (by decide)
    have hp_diff : ∀ j k : Fin 3, DifferentiableAt ℝ (p j k) x := fun j k =>
      ((hp_c2 j k).contDiffAt hΩx).differentiableAt (by decide)
    -- Compute each diagonal derivative `∂_i F_i(x)`
    have hF0 : fderiv ℝ F x (EuclideanSpace.single 0 1) 0 =
        (fderiv ℝ (p 2 0) x (EuclideanSpace.single 0 1) -
          fderiv ℝ (p 0 2) x (EuclideanSpace.single 0 1)) * x 2 -
        (fderiv ℝ (p 0 1) x (EuclideanSpace.single 0 1) -
          fderiv ℝ (p 1 0) x (EuclideanSpace.single 0 1)) * x 1 := by
      rw [fderiv_coord_E3 hF_diff]
      have h1 := (((hp_diff 2 0).hasFDerivAt.sub (hp_diff 0 2).hasFDerivAt).mul
        (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).hasFDerivAt).sub
        (((hp_diff 0 1).hasFDerivAt.sub (hp_diff 1 0).hasFDerivAt).mul
          (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).hasFDerivAt)
      have heq : (fun y : E3 => F y 0) =
          (fun y : E3 => (p 2 0 y - p 0 2 y) * y 2 - (p 0 1 y - p 1 0 y) * y 1) := by
        ext y
        simp only [F, curlW, cross_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
      rw [heq]
      have h1' : HasFDerivAt
          (fun y : E3 => (p 2 0 y - p 0 2 y) * y 2 - (p 0 1 y - p 1 0 y) * y 1) _ x := h1
      have hval := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h1'.fderiv
      simp only [sub_apply, add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
        EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, Fin.isValue,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hval
      rw [hval]; ring
    have hF1 : fderiv ℝ F x (EuclideanSpace.single 1 1) 1 =
        (fderiv ℝ (p 0 1) x (EuclideanSpace.single 1 1) -
          fderiv ℝ (p 1 0) x (EuclideanSpace.single 1 1)) * x 0 -
        (fderiv ℝ (p 1 2) x (EuclideanSpace.single 1 1) -
          fderiv ℝ (p 2 1) x (EuclideanSpace.single 1 1)) * x 2 := by
      rw [fderiv_coord_E3 hF_diff]
      have h1 := (((hp_diff 0 1).hasFDerivAt.sub (hp_diff 1 0).hasFDerivAt).mul
        (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt).sub
        (((hp_diff 1 2).hasFDerivAt.sub (hp_diff 2 1).hasFDerivAt).mul
          (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).hasFDerivAt)
      have heq : (fun y : E3 => F y 1) =
          (fun y : E3 => (p 0 1 y - p 1 0 y) * y 0 - (p 1 2 y - p 2 1 y) * y 2) := by
        ext y
        simp only [F, curlW, cross_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
      rw [heq]
      have h1' : HasFDerivAt
          (fun y : E3 => (p 0 1 y - p 1 0 y) * y 0 - (p 1 2 y - p 2 1 y) * y 2) _ x := h1
      have hval := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single 1 1)) h1'.fderiv
      simp only [sub_apply, add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
        EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, Fin.isValue,
        show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hval
      rw [hval]; ring
    have hF2 : fderiv ℝ F x (EuclideanSpace.single 2 1) 2 =
        (fderiv ℝ (p 1 2) x (EuclideanSpace.single 2 1) -
          fderiv ℝ (p 2 1) x (EuclideanSpace.single 2 1)) * x 1 -
        (fderiv ℝ (p 2 0) x (EuclideanSpace.single 2 1) -
          fderiv ℝ (p 0 2) x (EuclideanSpace.single 2 1)) * x 0 := by
      rw [fderiv_coord_E3 hF_diff]
      have h1 := (((hp_diff 1 2).hasFDerivAt.sub (hp_diff 2 1).hasFDerivAt).mul
        (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).hasFDerivAt).sub
        (((hp_diff 2 0).hasFDerivAt.sub (hp_diff 0 2).hasFDerivAt).mul
          (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt)
      have heq : (fun y : E3 => F y 2) =
          (fun y : E3 => (p 1 2 y - p 2 1 y) * y 1 - (p 2 0 y - p 0 2 y) * y 0) := by
        ext y
        simp only [F, curlW, cross_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
      rw [heq]
      have h1' : HasFDerivAt
          (fun y : E3 => (p 1 2 y - p 2 1 y) * y 1 - (p 2 0 y - p 0 2 y) * y 0) _ x := h1
      have hval := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single 2 1)) h1'.fderiv
      simp only [sub_apply, add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
        EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, Fin.isValue,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte] at hval
      rw [hval]; ring
    -- Use `∂_i (div w) = 0` and symmetry of mixed partials to simplify `div F = - x · Δ w`
    have hdiv_deriv : ∀ i : Fin 3,
        fderiv ℝ (p 0 0) x (EuclideanSpace.single i 1) +
        fderiv ℝ (p 1 1) x (EuclideanSpace.single i 1) +
        fderiv ℝ (p 2 2) x (EuclideanSpace.single i 1) = 0 := by
      intro i
      have hzero : (fun y : E3 => p 0 0 y + p 1 1 y + p 2 2 y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hΩx] with y hy
        have hwy_diff : DifferentiableAt ℝ w y :=
          (hw_c.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt (by decide)
        have hd := (hstokes y hy).2
        simp only [Fin.sum_univ_three] at hd
        simpa [p, fderiv_coord_E3 hwy_diff] using hd
      have hsum_d : HasFDerivAt (fun y : E3 => p 0 0 y + p 1 1 y + p 2 2 y)
          (fderiv ℝ (p 0 0) x + fderiv ℝ (p 1 1) x + fderiv ℝ (p 2 2) x) x :=
        ((hp_diff 0 0).hasFDerivAt.add (hp_diff 1 1).hasFDerivAt).add (hp_diff 2 2).hasFDerivAt
      have h0 := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
        (hsum_d.fderiv.symm.trans (hzero.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))))
      simpa [add_apply] using h0
    have hcomm : ∀ i j k : Fin 3,
        fderiv ℝ (p j k) x (EuclideanSpace.single i 1) =
        fderiv ℝ (p i k) x (EuclideanSpace.single j 1) := fun i j k =>
      pderiv_comm_E3 ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hw_c2) i j
    have hΔw_i : ∀ i : Fin 3,
        (Δ w x) i =
        fderiv ℝ (p 0 i) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (p 1 i) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (p 2 i) x (EuclideanSpace.single 2 1) := fun i => by
      have hwi_c2 : ContDiffAt ℝ 2 (fun y : E3 => w y i) x :=
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hw_c2
      rw [laplacian_apply_E3 hw_c2 i, laplacian_eq_sum_fderiv_pderiv hwi_c2, Fin.sum_univ_three]
    have hstokes_i : ∀ i : Fin 3, gradient q x i = η * (Δ w x) i := fun i => by
      have := congr_arg (fun v : E3 => v i) (hstokes x hx).1
      simpa [PiLp.smul_apply, smul_eq_mul] using this.symm
    rw [Fin.sum_univ_three, hF0, hF1, hF2]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, hstokes_i, hΔw_i]
    have hcancel : -(1 / η) * (η * (fderiv ℝ (p 0 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (p 1 0) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (p 2 0) x (EuclideanSpace.single 2 1)) * x 0 +
      η * (fderiv ℝ (p 0 1) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (p 1 1) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (p 2 1) x (EuclideanSpace.single 2 1)) * x 1 +
      η * (fderiv ℝ (p 0 2) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (p 1 2) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (p 2 2) x (EuclideanSpace.single 2 1)) * x 2) =
      -((fderiv ℝ (p 0 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (p 1 0) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (p 2 0) x (EuclideanSpace.single 2 1)) * x 0 +
      (fderiv ℝ (p 0 1) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (p 1 1) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (p 2 1) x (EuclideanSpace.single 2 1)) * x 1 +
      (fderiv ℝ (p 0 2) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (p 1 2) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (p 2 2) x (EuclideanSpace.single 2 1)) * x 2) := by
      field_simp [hη.ne']
    rw [hcancel]
    have h0 : (fderiv ℝ (p 0 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (p 1 1) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (p 2 2) x (EuclideanSpace.single 0 1)) * x 0 = 0 := by
      rw [hdiv_deriv 0, zero_mul]
    have h1 : (fderiv ℝ (p 0 0) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (p 1 1) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (p 2 2) x (EuclideanSpace.single 1 1)) * x 1 = 0 := by
      rw [hdiv_deriv 1, zero_mul]
    have h2 : (fderiv ℝ (p 0 0) x (EuclideanSpace.single 2 1) +
        fderiv ℝ (p 1 1) x (EuclideanSpace.single 2 1) +
        fderiv ℝ (p 2 2) x (EuclideanSpace.single 2 1)) * x 2 = 0 := by
      rw [hdiv_deriv 2, zero_mul]
    have c011 : fderiv ℝ (p 1 1) x (EuclideanSpace.single 0 1) * x 0 =
        fderiv ℝ (p 0 1) x (EuclideanSpace.single 1 1) * x 0 := by rw [hcomm 0 1 1]
    have c022 : fderiv ℝ (p 2 2) x (EuclideanSpace.single 0 1) * x 0 =
        fderiv ℝ (p 0 2) x (EuclideanSpace.single 2 1) * x 0 := by rw [hcomm 0 2 2]
    have c100 : fderiv ℝ (p 0 0) x (EuclideanSpace.single 1 1) * x 1 =
        fderiv ℝ (p 1 0) x (EuclideanSpace.single 0 1) * x 1 := by rw [hcomm 1 0 0]
    have c122 : fderiv ℝ (p 2 2) x (EuclideanSpace.single 1 1) * x 1 =
        fderiv ℝ (p 1 2) x (EuclideanSpace.single 2 1) * x 1 := by rw [hcomm 1 2 2]
    have c200 : fderiv ℝ (p 0 0) x (EuclideanSpace.single 2 1) * x 2 =
        fderiv ℝ (p 2 0) x (EuclideanSpace.single 0 1) * x 2 := by rw [hcomm 2 0 0]
    have c211 : fderiv ℝ (p 1 1) x (EuclideanSpace.single 2 1) * x 2 =
        fderiv ℝ (p 2 1) x (EuclideanSpace.single 1 1) * x 2 := by rw [hcomm 2 1 1]
    linarith
  -- `F(s • θ) ⊥ θ` on every sphere, so `annulus_divergence_theorem` gives `∫_{r₁≤‖x‖≤r₂} x · ∇q =
  -- 0`
  have hF_orth : ∀ (s : ℝ) (θ : sphere (0 : E3) 1), inner ℝ (F (s • (↑θ : E3))) (↑θ : E3) = 0 := by
    intro s θ
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, F, cross_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  -- Let `g(s) = ∫ θ, q (s • θ) ∂σ₁`; show `g' = 0` on `(a, ∞)`
  let g : ℝ → ℝ := fun s => ∫ θ : sphere (0 : E3) 1, q (s • (↑θ : E3)) ∂σ₁
  let g' : ℝ → ℝ := fun s =>
    ∫ θ : sphere (0 : E3) 1, inner ℝ (gradient q (s • (↑θ : E3))) (↑θ : E3) ∂σ₁
  have hg'_cont : ContinuousOn g' (Ioi a) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ => ?_
    have hε : 0 < (s - a) / 2 := by change a < s at hs; linarith
    let K_s : Set E3 := {y : E3 | (s + a) / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ s + (s - a) / 2}
    have hKs_comp : IsCompact K_s :=
      (isCompact_closedBall (0 : E3) (s + (s - a) / 2)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun y hy => by
            simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
    have hKs_sub : K_s ⊆ Ω := fun y hy => by
      change a < ‖y‖; change a < s at hs; linarith [hy.1]
    have hgrad_cont : ContinuousOn (gradient q) Ω := fun y hy => by
      have hfd : ContinuousAt (fderiv ℝ q) y :=
        (hq_c.contDiffAt (hΩ_open.mem_nhds hy)).continuousAt_fderiv (by decide)
      exact ((InnerProductSpace.toDual ℝ E3).symm.continuous.continuousAt.comp
        hfd).continuousWithinAt
    obtain ⟨M, hM⟩ := hKs_comp.bddAbove_image
      (continuous_norm.comp_continuousOn (hgrad_cont.mono hKs_sub))
    have hnhds : {t : Ioi a | (s + a) / 2 ≤ t.1 ∧ t.1 ≤ s + (s - a) / 2} ∈ 𝓝 (⟨s, hs⟩ : Ioi a) := by
      have hopen : IsOpen {t : Ioi a | (s + a) / 2 < t.1 ∧ t.1 < s + (s - a) / 2} :=
        (isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)
      refine Filter.mem_of_superset (hopen.mem_nhds ?_) (fun t ht => ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      change a < s at hs; exact ⟨by linarith, by linarith⟩
    refine continuousAt_of_dominated (bound := fun _ : sphere (0 : E3) 1 => max M 0) ?_ ?_ ?_ ?_
    · filter_upwards with t
      have hcont_t : Continuous (fun θ : sphere (0 : E3) 1 =>
          inner ℝ (gradient q (t.1 • (↑θ : E3))) (↑θ : E3)) := by
        refine Continuous.inner ?_ continuous_subtype_val
        refine hgrad_cont.comp_continuous (by fun_prop) fun θ => ?_
        have hθ : ‖(↑θ : E3)‖ = 1 := by simp
        have ht0 : 0 ≤ t.1 := le_trans ha.le (le_of_lt t.2)
        change a < ‖t.1 • (↑θ : E3)‖
        rw [norm_smul, Real.norm_of_nonneg ht0, hθ, mul_one]; exact t.2
      exact hcont_t.aestronglyMeasurable
    · filter_upwards [hnhds] with t ht
      refine Eventually.of_forall fun θ => ?_
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have ht0 : 0 ≤ t.1 := le_trans ha.le (le_of_lt t.2)
      have hmem : t.1 • (↑θ : E3) ∈ K_s := by
        change (s + a) / 2 ≤ ‖t.1 • (↑θ : E3)‖ ∧ ‖t.1 • (↑θ : E3)‖ ≤ s + (s - a) / 2
        rw [norm_smul, Real.norm_of_nonneg ht0, hθ, mul_one]; exact ht
      calc ‖inner ℝ (gradient q (t.1 • (↑θ : E3))) (↑θ : E3)‖
          ≤ ‖gradient q (t.1 • (↑θ : E3))‖ * ‖(↑θ : E3)‖ := norm_inner_le_norm _ _
        _ = ‖gradient q (t.1 • (↑θ : E3))‖ := by rw [hθ, mul_one]
        _ ≤ M := hM ⟨_, hmem, rfl⟩
        _ ≤ max M 0 := le_max_left _ _
    · exact integrable_const _
    · refine Eventually.of_forall fun θ => ?_
      have hcont_θ : Continuous (fun t : Ioi a =>
          inner ℝ (gradient q (t.1 • (↑θ : E3))) (↑θ : E3)) := by
        refine Continuous.inner ?_ continuous_const
        refine hgrad_cont.comp_continuous (by fun_prop) fun t => ?_
        have hθ : ‖(↑θ : E3)‖ = 1 := by simp
        have ht0 : 0 ≤ t.1 := le_trans ha.le (le_of_lt t.2)
        change a < ‖t.1 • (↑θ : E3)‖
        rw [norm_smul, Real.norm_of_nonneg ht0, hθ, mul_one]; exact t.2
      exact hcont_θ.continuousAt
  -- For any `a < r₁ < r₂`, `∫ s in r₁..r₂, s ^ 3 * g' s = 0`
  have hint_zero : ∀ r₁ r₂ : ℝ, a < r₁ → r₁ < r₂ → ∫ s in r₁..r₂, s ^ 3 * g' s = 0 := by
    intro r₁ r₂ hr₁ h12
    have hsub : {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} ⊆ Ω := fun x hx => lt_of_lt_of_le hr₁ hx.1
    have hdiv := annulus_divergence_theorem (lt_trans ha hr₁) h12 hΩ_open hsub hF_c1
    simp_rw [hF_orth, integral_zero, mul_zero, sub_self] at hdiv
    let A : Set E3 := {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
    have hA_meas : MeasurableSet A :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hA_comp : IsCompact A :=
      (isCompact_closedBall (0 : E3) r₂).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun x hx => by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hcongr : ∫ x in A, (∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i) =
        -(1 / η) * ∫ x in A, inner ℝ x (gradient q x) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hA_meas fun x hx => hdivF x (hsub hx)
    rw [hcongr] at hdiv
    have hinner0 : ∫ x in A, inner ℝ x (gradient q x) = 0 := by
      have hne : -(1 / η) ≠ 0 := neg_ne_zero.mpr (div_ne_zero one_ne_zero hη.ne')
      exact (mul_eq_zero.mp hdiv).resolve_left hne
    -- Rewrite `∫ x in A, inner ℝ x (gradient q x)` in polar coordinates
    have hgrad_cont : ContinuousOn (gradient q) A := fun y hy => by
      have hfd : ContinuousAt (fderiv ℝ q) y :=
        (hq_c.contDiffAt (hΩ_open.mem_nhds (hsub hy))).continuousAt_fderiv (by decide)
      exact ((InnerProductSpace.toDual ℝ E3).symm.continuous.continuousAt.comp
        hfd).continuousWithinAt
    have hint_A : Integrable (A.indicator fun x : E3 => inner ℝ x (gradient q x)) volume :=
      ((continuousOn_id.inner hgrad_cont).integrableOn_compact hA_comp).integrable_indicator hA_meas
    rw [← integral_indicator hA_meas, integral_polar_E3 hint_A] at hinner0
    have hpolar_eq : ∀ s ∈ Ioi (0 : ℝ),
        s ^ 2 * (∫ θ : sphere (0 : E3) 1,
          A.indicator (fun x : E3 => inner ℝ x (gradient q x)) (s • (↑θ : E3)) ∂σ₁) =
        (Icc r₁ r₂).indicator (fun t => t ^ 3 * g' t) s := by
      intro s (hs : 0 < s)
      by_cases hsA : r₁ ≤ s ∧ s ≤ r₂
      · have hmem : ∀ θ : sphere (0 : E3) 1, s • (↑θ : E3) ∈ A := fun θ => by
          have hθ : ‖(↑θ : E3)‖ = 1 := by simp
          change r₁ ≤ ‖s • (↑θ : E3)‖ ∧ ‖s • (↑θ : E3)‖ ≤ r₂
          rw [norm_smul, Real.norm_of_nonneg hs.le, hθ, mul_one]; exact hsA
        have hind : ∀ θ : sphere (0 : E3) 1,
            A.indicator (fun x : E3 => inner ℝ x (gradient q x)) (s • (↑θ : E3)) =
            s * inner ℝ (gradient q (s • (↑θ : E3))) (↑θ : E3) := fun θ => by
          rw [indicator_of_mem (hmem θ), inner_smul_left, conj_trivial, real_inner_comm]
        simp_rw [hind]
        rw [integral_const_mul, indicator_of_mem hsA]
        dsimp only [g']; ring
      · have hnot : ∀ θ : sphere (0 : E3) 1, s • (↑θ : E3) ∉ A := fun θ h => by
          have hθ : ‖(↑θ : E3)‖ = 1 := by simp
          have h1 := h.1; have h2 := h.2
          rw [norm_smul, Real.norm_of_nonneg hs.le, hθ, mul_one] at h1 h2
          exact hsA ⟨h1, h2⟩
        simp_rw [indicator_of_notMem (hnot _)]
        simp [indicator_of_notMem (show s ∉ Icc r₁ r₂ from hsA)]
    rw [setIntegral_congr_fun measurableSet_Ioi hpolar_eq, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (fun s (hs : s ∈ Icc r₁ r₂) => lt_of_lt_of_le (lt_trans ha hr₁) hs.1),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h12.le] at hinner0
    exact hinner0
  -- Hence `g' s = 0` for all `s > a`
  have hg'_zero : ∀ s : ℝ, a < s → g' s = 0 := by
    intro s hs
    by_contra hne
    have hcont_s : ContinuousAt (fun t : ℝ => t ^ 3 * g' t) s :=
      ((continuous_pow 3).continuousAt).mul (hg'_cont.continuousAt (isOpen_Ioi.mem_nhds hs))
    have hs3 : s ^ 3 * g' s ≠ 0 := mul_ne_zero (pow_ne_zero 3 (lt_trans ha hs).ne') hne
    rcases lt_or_gt_of_ne hs3 with hneg | hpos
    · have hev : ∀ᶠ t in 𝓝 s, t ^ 3 * g' t < 0 := hcont_s.eventually (gt_mem_nhds hneg)
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp hev
      have hpos_int : 0 < ∫ t in s..(s + δ / 2), (-(t ^ 3 * g' t)) := by
        refine intervalIntegral.integral_pos (by linarith) ?_ ?_ ⟨s, ⟨le_refl s, by linarith⟩,
          by linarith⟩
        · refine (ContinuousOn.neg ?_)
          exact (continuous_pow 3).continuousOn.mul
            (hg'_cont.mono fun t ht => lt_of_lt_of_le hs ht.1)
        · intro t ht
          have hdist : dist t s < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
          linarith [hδ_lt hdist]
      rw [intervalIntegral.integral_neg, hint_zero s (s + δ / 2) hs (by linarith),
        neg_zero] at hpos_int
      exact lt_irrefl 0 hpos_int
    · have hev : ∀ᶠ t in 𝓝 s, 0 < t ^ 3 * g' t := hcont_s.eventually (lt_mem_nhds hpos)
      obtain ⟨δ, hδ, hδ_gt⟩ := Metric.eventually_nhds_iff.mp hev
      have hpos_int : 0 < ∫ t in s..(s + δ / 2), t ^ 3 * g' t := by
        refine intervalIntegral.integral_pos (by linarith) ?_ ?_ ⟨s, ⟨le_refl s, by linarith⟩, hpos⟩
        · exact (continuous_pow 3).continuousOn.mul
            (hg'_cont.mono fun t ht => lt_of_lt_of_le hs ht.1)
        · intro t ht
          have hdist : dist t s < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
          exact le_of_lt (hδ_gt hdist)
      rw [hint_zero s (s + δ / 2) hs (by linarith)] at hpos_int
      exact lt_irrefl 0 hpos_int
  -- Show `HasDerivAt g (g' s) s` for all `s > a`, so `g` is constant on `(a, ∞)`
  have hg_deriv : ∀ s : ℝ, a < s → HasDerivAt g (g' s) s := by
    intro s hs
    let δ : ℝ := (s - a) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let K_s : Set E3 := {y : E3 | (s + a) / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ s + δ}
    have hKs_comp : IsCompact K_s :=
      (isCompact_closedBall (0 : E3) (s + δ)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun y hy => by
            simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
    have hKs_sub : K_s ⊆ Ω := fun y hy => by change a < ‖y‖; linarith [hy.1]
    have hgrad_cont : ContinuousOn (gradient q) Ω := fun y hy => by
      have hfd : ContinuousAt (fderiv ℝ q) y :=
        (hq_c.contDiffAt (hΩ_open.mem_nhds hy)).continuousAt_fderiv (by decide)
      exact ((InnerProductSpace.toDual ℝ E3).symm.continuous.continuousAt.comp
        hfd).continuousWithinAt
    obtain ⟨M, hM⟩ := hKs_comp.bddAbove_image
      (continuous_norm.comp_continuousOn (hgrad_cont.mono hKs_sub))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t (θ : sphere (0 : E3) 1) => q (t • (↑θ : E3)))
      (F' := fun t (θ : sphere (0 : E3) 1) => inner ℝ (gradient q (t • (↑θ : E3))) (↑θ : E3))
      (s := Metric.ball s δ) (Metric.ball_mem_nhds s hδ)
      (bound := fun _ : sphere (0 : E3) 1 => max M 0) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
      have hta : a < t := by
        rw [Metric.mem_ball, Real.dist_eq] at ht; dsimp only [δ] at ht; linarith [(abs_lt.mp ht).1]
      have hcont_t : Continuous (fun θ : sphere (0 : E3) 1 => q (t • (↑θ : E3))) :=
        hq_c.continuousOn.comp_continuous (by fun_prop) fun θ => by
          have hθ : ‖(↑θ : E3)‖ = 1 := by simp
          change a < ‖t • (↑θ : E3)‖
          rw [norm_smul, Real.norm_of_nonneg (lt_trans ha hta).le, hθ, mul_one]; exact hta
      exact hcont_t.aestronglyMeasurable
    · have hcont_s : Continuous (fun θ : sphere (0 : E3) 1 => q (s • (↑θ : E3))) :=
        hq_c.continuousOn.comp_continuous (by fun_prop) fun θ => by
          have hθ : ‖(↑θ : E3)‖ = 1 := by simp
          change a < ‖s • (↑θ : E3)‖
          rw [norm_smul, Real.norm_of_nonneg (lt_trans ha hs).le, hθ, mul_one]; exact hs
      exact hcont_s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have hcont_s' : Continuous (fun θ : sphere (0 : E3) 1 =>
          inner ℝ (gradient q (s • (↑θ : E3))) (↑θ : E3)) :=
        Continuous.inner (hgrad_cont.comp_continuous (by fun_prop) fun θ => by
          have hθ : ‖(↑θ : E3)‖ = 1 := by simp
          change a < ‖s • (↑θ : E3)‖
          rw [norm_smul, Real.norm_of_nonneg (lt_trans ha hs).le, hθ, mul_one]; exact hs)
          continuous_subtype_val
      exact hcont_s'.aestronglyMeasurable
    · refine Eventually.of_forall fun θ t ht => ?_
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hbounds := abs_lt.mp ht
      have hta : (s + a) / 2 ≤ t ∧ t ≤ s + δ := ⟨by dsimp only [δ] at hbounds; linarith,
        by linarith [hbounds.2]⟩
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hmem : t • (↑θ : E3) ∈ K_s := by
        change (s + a) / 2 ≤ ‖t • (↑θ : E3)‖ ∧ ‖t • (↑θ : E3)‖ ≤ s + δ
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hta.1]), hθ, mul_one]; exact hta
      calc ‖inner ℝ (gradient q (t • (↑θ : E3))) (↑θ : E3)‖
          ≤ ‖gradient q (t • (↑θ : E3))‖ * ‖(↑θ : E3)‖ := norm_inner_le_norm _ _
        _ = ‖gradient q (t • (↑θ : E3))‖ := by rw [hθ, mul_one]
        _ ≤ M := hM ⟨_, hmem, rfl⟩
        _ ≤ max M 0 := le_max_left _ _
    · exact integrable_const _
    · refine Eventually.of_forall fun θ t ht => ?_
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hta : a < t := by dsimp only [δ] at ht; linarith [(abs_lt.mp ht).1]
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hmem : t • (↑θ : E3) ∈ Ω := by
        change a < ‖t • (↑θ : E3)‖
        rw [norm_smul, Real.norm_of_nonneg (lt_trans ha hta).le, hθ, mul_one]; exact hta
      have hq_diff : HasFDerivAt q (fderiv ℝ q (t • (↑θ : E3))) (t • (↑θ : E3)) :=
        ((hq_c.contDiffAt (hΩ_open.mem_nhds hmem)).differentiableAt (by decide)).hasFDerivAt
      have hline : HasDerivAt (fun u : ℝ => u • (↑θ : E3)) (↑θ : E3) t := by
        simpa using (hasDerivAt_id t).smul_const (↑θ : E3)
      have hcomp := hq_diff.comp_hasDerivAt t hline
      rw [← inner_gradient_left] at hcomp
      exact hcomp
  have hg_const : ∀ s : ℝ, a < s → g s = g r := fun s hs => by
    have hmvt : ∀ u v : ℝ, a < u → u < v → g u = g v := fun u v hu huv => by
      have hcont : ContinuousOn g (Icc u v) := fun t ht =>
        (hg_deriv t (lt_of_lt_of_le hu ht.1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (Ioo u v) := fun t ht =>
        (hg_deriv t (lt_trans hu ht.1)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g huv hcont hdiff
      have hc0 : deriv g c = 0 :=
        by rw [(hg_deriv c (lt_trans hu hc.1)).deriv, hg'_zero c (lt_trans hu hc.1)]
      rw [hc0] at hslope
      have hnum : g v - g u = 0 :=
        (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr huv.ne')
      linarith
    rcases lt_trichotomy s r with hlt | rfl | hgt
    · exact hmvt s r hs hlt
    · rfl
    · exact (hmvt r s hr hgt).symm
  -- Since `q → 0` along `cocompact`, `g s → 0` as `s → ∞`, forcing `g r = 0`
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε / (4 * π + 1) := div_pos hε (by positivity)
    have hev := hq_inf.eventually (Metric.ball_mem_nhds (0 : ℝ) hε')
    rw [Filter.Eventually, mem_cocompact] at hev
    obtain ⟨K₀, hK₀_comp, hK₀_sub⟩ := hev
    obtain ⟨R₀, hR₀⟩ := hK₀_comp.isBounded.subset_closedBall (0 : E3)
    refine ⟨max R₀ 0 + 1, fun s hs => ?_⟩
    have hspos : 0 < s := by linarith [le_max_right R₀ 0]
    rw [Real.dist_eq, sub_zero]
    have hbd : ∀ θ : sphere (0 : E3) 1, ‖q (s • (↑θ : E3))‖ ≤ ε / (4 * π + 1) := fun θ => by
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hnot : s • (↑θ : E3) ∉ K₀ := fun hmem => by
        have hle : ‖s • (↑θ : E3)‖ ≤ R₀ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hmem
        rw [norm_smul, Real.norm_of_nonneg hspos.le, hθ, mul_one] at hle
        linarith [le_max_left R₀ 0]
      have hqmem : q (s • (↑θ : E3)) ∈ Metric.ball (0 : ℝ) (ε / (4 * π + 1)) := hK₀_sub hnot
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hqmem
      exact le_of_lt hqmem
    have hint_le : ‖g s‖ ≤ (ε / (4 * π + 1)) * σ₁.real univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall hbd)
    rw [Real.norm_eq_abs, toSphere_real_univ] at hint_le
    have hlt : (ε / (4 * π + 1)) * (4 * π) < ε := by
      have hden : 0 < 4 * π + 1 := by positivity
      calc (ε / (4 * π + 1)) * (4 * π) = ε * ((4 * π) / (4 * π + 1)) := by ring
        _ < ε * 1 := by
          apply mul_lt_mul_of_pos_left _ hε
          rw [div_lt_one hden]; linarith
        _ = ε := mul_one _
    linarith
  have hg_const_tend : Tendsto g atTop (𝓝 (g r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop a] with s hs
    exact (hg_const s hs).symm
  exact tendsto_nhds_unique hg_const_tend hg_tend

/-! ### Section 4a(2): Kelvin transform, 3D Poisson integral,
  and `O(r⁻²)` / `O(r⁻³)` / `O(r⁻³ᐟ⁴)` decay -/

/-- Householder reflection across `v ≠ 0` in `E3`, a linear isometry equivalence. -/
private noncomputable def householderIsometry {v : E3} (hv : v ≠ 0) : E3 ≃ₗᵢ[ℝ] E3 :=
  have hvsq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hmap_norm : ∀ x : E3, ‖x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v‖ = ‖x‖ := by
    intro x
    have hsq : ‖x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [hvsq]
      ring
    nlinarith [norm_nonneg (x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v), norm_nonneg x]
  have hinv : ∀ x : E3,
      (x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v) -
        (2 * inner ℝ (x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v) v / ‖v‖ ^ 2) • v = x := by
    intro x
    have hinner : inner ℝ (x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v) v = -inner ℝ x v := by
      rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hvsq]; ring
    rw [hinner]
    have hneg : 2 * -inner ℝ x v / ‖v‖ ^ 2 = -(2 * inner ℝ x v / ‖v‖ ^ 2) := by ring
    rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  LinearIsometryEquiv.ofBounds
    { toFun := fun x => x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v
      invFun := fun x => x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v
      map_add' := fun x y => by
        rw [inner_add_left]
        have : 2 * (inner ℝ x v + inner ℝ y v) / ‖v‖ ^ 2 =
            2 * inner ℝ x v / ‖v‖ ^ 2 + 2 * inner ℝ y v / ‖v‖ ^ 2 := by ring
        rw [this, add_smul]; abel
      map_smul' := fun c x => by
        rw [inner_smul_left, conj_trivial]
        have : 2 * (c * inner ℝ x v) / ‖v‖ ^ 2 = c * (2 * inner ℝ x v / ‖v‖ ^ 2) := by ring
        rw [this, RingHom.id_apply, smul_sub, mul_smul]
      left_inv := hinv
      right_inv := hinv }
    (fun x => by simp [hmap_norm])
    (fun x => by simp [hmap_norm])

private lemma householderIsometry_map_eq {y₁ y₂ : E3} (hnorm : ‖y₁‖ = ‖y₂‖) (hne : y₁ ≠ y₂) :
    householderIsometry (sub_ne_zero.mpr hne) y₁ = y₂ := by
  have hv : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
  have hvsq : ‖y₁ - y₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hinner : 2 * inner ℝ y₁ (y₁ - y₂) = ‖y₁ - y₂‖ ^ 2 := by
    have h := norm_sub_sq_real y₁ y₂
    rw [hnorm] at h
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hnorm]
    linarith
  change y₁ - (2 * inner ℝ y₁ (y₁ - y₂) / ‖y₁ - y₂‖ ^ 2) • (y₁ - y₂) = y₂
  rw [hinner, div_self hvsq, one_smul, sub_sub_cancel]

/-- 3D Poisson kernel on `ball 0 R₀` with respect to unit-sphere measure `σ₁`. -/
private noncomputable def poissonKernel (R₀ : ℝ) (y : E3) (θ : sphere (0 : E3) 1) : ℝ :=
  (R₀ / (4 * π)) * ((R₀ ^ 2 - ‖y‖ ^ 2) / ‖y - R₀ • (↑θ : E3)‖ ^ 3)

private lemma poissonKernel_nonneg {R₀ : ℝ} (hR₀ : 0 < R₀) {y : E3} (hy : ‖y‖ < R₀)
    (θ : sphere (0 : E3) 1) : 0 ≤ poissonKernel R₀ y θ := by
  unfold poissonKernel
  have hnum : 0 ≤ R₀ ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hden : 0 ≤ ‖y - R₀ • (↑θ : E3)‖ ^ 3 := by positivity
  have hpi : 0 < 4 * π := by positivity
  exact mul_nonneg (div_nonneg hR₀.le hpi.le) (div_nonneg hnum hden)

private lemma norm_sub_R_theta_pos {R₀ : ℝ} (hR₀ : 0 < R₀) {y : E3} (hy : ‖y‖ < R₀)
    (θ : sphere (0 : E3) 1) : 0 < ‖y - R₀ • (↑θ : E3)‖ := by
  have hθ : ‖(↑θ : E3)‖ = 1 := by simp
  have hRθ : ‖R₀ • (↑θ : E3)‖ = R₀ := by
    rw [norm_smul, Real.norm_of_nonneg hR₀.le, hθ, mul_one]
  have hle := norm_sub_norm_le (R₀ • (↑θ : E3)) y
  rw [norm_sub_rev, hRθ] at hle
  linarith

private lemma laplacian_translate_E3 {f : E3 → ℝ} {x z : E3} (hf : ContDiffAt ℝ 2 f (x - z)) :
    Δ (fun y : E3 => f (y - z)) x = Δ f (x - z) := by
  have htr : ContDiffAt ℝ 2 (fun y : E3 => f (y - z)) x :=
    hf.comp x (contDiffAt_id.sub contDiffAt_const)
  rw [laplacian_eq_sum_fderiv_pderiv htr, laplacian_eq_sum_fderiv_pderiv hf]
  refine Finset.sum_congr rfl fun k _ => ?_
  let ek : E3 := EuclideanSpace.single k 1
  have h1 : (fun y : E3 => fderiv ℝ (fun u => f (u - z)) y ek) =ᶠ[𝓝 x]
      fun y : E3 => fderiv ℝ f (y - z) ek := by
    have hdiff_ev : ∀ᶠ u in 𝓝 (x - z), DifferentiableAt ℝ f u :=
      (hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun u hu =>
        hu.differentiableAt (by decide)
    have htend : Tendsto (fun y : E3 => y - z) (𝓝 x) (𝓝 (x - z)) :=
      (continuous_id.sub continuous_const).continuousAt
    filter_upwards [htend.eventually hdiff_ev] with y hy
    have hsub : HasFDerivAt (fun u : E3 => u - z) (ContinuousLinearMap.id ℝ E3) y :=
      (hasFDerivAt_id y).sub_const z
    have hcomp := hy.hasFDerivAt.comp y hsub
    simpa [Function.comp_def] using congr_arg (fun L : E3 →L[ℝ] ℝ => L ek) hcomp.fderiv
  rw [h1.fderiv_eq]
  have hfd : DifferentiableAt ℝ (fun u : E3 => fderiv ℝ f u ek) (x - z) :=
    (ContinuousLinearMap.apply ℝ ℝ ek).differentiableAt.comp (x - z)
      ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
  have hsub : HasFDerivAt (fun u : E3 => u - z) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).sub_const z
  have hcomp := hfd.hasFDerivAt.comp x hsub
  simpa [Function.comp_def] using congr_arg (fun L : E3 →L[ℝ] ℝ => L ek) hcomp.fderiv

private lemma laplacian_poissonKernel_eq_zero {R₀ : ℝ} (hR₀ : 0 < R₀) (θ : sphere (0 : E3) 1)
    {y : E3} (hy : ‖y‖ < R₀) :
    Δ (fun u : E3 => poissonKernel R₀ u θ) y = 0 := by
  let z : E3 := R₀ • (↑θ : E3)
  have hz_norm : ‖z‖ = R₀ := by
    have hθ : ‖(↑θ : E3)‖ = 1 := by simp
    dsimp only [z]; rw [norm_smul, Real.norm_of_nonneg hR₀.le, hθ, mul_one]
  have hv_ne : y - z ≠ 0 := norm_pos_iff.mp (norm_sub_R_theta_pos hR₀ hy θ)
  -- Algebraic identity: `(R₀² - ‖u‖²) / ‖u - z‖³ = -1 / ‖u - z‖ - 2 ⟨u - z, z⟩ / ‖u - z‖³`
  have hdecomp : ∀ u : E3, u ≠ z →
      (R₀ ^ 2 - ‖u‖ ^ 2) / ‖u - z‖ ^ 3 =
      -((1 : ℝ) / ‖u - z‖) + (-2) * (inner ℝ (u - z) z / ‖u - z‖ ^ 3) := by
    intro u huz
    have hne : ‖u - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huz)
    have hsq : ‖u‖ ^ 2 = ‖u - z‖ ^ 2 + 2 * inner ℝ (u - z) z + R₀ ^ 2 := by
      have hu : u = (u - z) + z := by abel
      conv_lhs => rw [hu]
      rw [norm_add_sq_real, hz_norm]
    rw [hsq]
    field_simp [hne]; ring
  let g : E3 → ℝ := fun v => -((1 : ℝ) / ‖v‖) + (-2) * (inner ℝ v z / ‖v‖ ^ 3)
  have h1_c2 : ContDiffAt ℝ 2 (fun v : E3 => (1 : ℝ) / ‖v‖) (y - z) :=
    contDiffAt_const.div (contDiffAt_id.norm ℝ hv_ne) (norm_ne_zero_iff.mpr hv_ne)
  have hlin_c2 : ContDiffAt ℝ 2 (fun v : E3 => inner ℝ v z) (y - z) :=
    (innerSL ℝ z).contDiff.contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun v => by simp [real_inner_comm])
  have h2_c2 : ContDiffAt ℝ 2 (fun v : E3 => inner ℝ v z / ‖v‖ ^ 3) (y - z) :=
    hlin_c2.div ((contDiffAt_id.norm ℝ hv_ne).pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hv_ne))
  have hg_c2 : ContDiffAt ℝ 2 g (y - z) := h1_c2.neg.add (contDiffAt_const.mul h2_c2)
  have hev : (fun u : E3 => poissonKernel R₀ u θ) =ᶠ[𝓝 y] fun u : E3 =>
      (R₀ / (4 * π)) * g (u - z) := by
    have hopen : IsOpen {u : E3 | u ≠ z} := isOpen_ne
    filter_upwards [hopen.mem_nhds (sub_ne_zero.mp hv_ne)] with u hu
    simp only [poissonKernel, g, z]
    rw [hdecomp u hu]
  have hg_comp : ContDiffAt ℝ 2 (fun u : E3 => g (u - z)) y :=
    hg_c2.comp y (contDiffAt_id.sub contDiffAt_const)
  rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
    laplacian_const_mul_E3 (R₀ / (4 * π)) hg_comp,
    laplacian_translate_E3 hg_c2]
  -- Compute `Δ g (y - z) = 0`
  have hΔ2 : Δ (fun v : E3 => inner ℝ v z / ‖v‖ ^ 3) (y - z) = 0 := by
    have h := laplacian_div_norm_pow (f := fun v : E3 => inner ℝ v z) 3 hv_ne hlin_c2
    have hL : (fun v : E3 => inner ℝ v z) = fun v => innerSL ℝ z v := by
      ext v; simp [real_inner_comm]
    have hΔlin : Δ (fun v : E3 => inner ℝ v z) (y - z) = 0 := by
      rw [hL]; exact laplacian_linear_E3 (innerSL ℝ z) (y - z)
    have heuler : ∑ k : Fin 3,
        fderiv ℝ (fun v : E3 => inner ℝ v z) (y - z) (EuclideanSpace.single k 1) * (y - z) k =
        inner ℝ (y - z) z := by
      have hterm : ∀ k : Fin 3,
          fderiv ℝ (fun v : E3 => inner ℝ v z) (y - z) (EuclideanSpace.single k 1) * (y - z) k =
          z k * (y - z) k := by
        intro k
        rw [hL, (innerSL ℝ z).fderiv, innerSL_apply_apply, inner_single_E3]
      simp_rw [hterm]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
    rw [h, hΔlin, heuler]; norm_num
  have hΔ1 : Δ (fun v : E3 => -((1 : ℝ) / ‖v‖)) (y - z) = 0 := by
    have heq : (fun v : E3 => -((1 : ℝ) / ‖v‖)) = fun v => (-1 : ℝ) * ((1 : ℝ) / ‖v‖) := by
      ext v; ring
    rw [heq, laplacian_const_mul_E3 (-1) h1_c2, laplacian_inv_norm_E3 hv_ne, mul_zero]
  change (R₀ / (4 * π)) * Δ (fun v : E3 => -((1 : ℝ) / ‖v‖) +
    (-2 : ℝ) * (inner ℝ v z / ‖v‖ ^ 3)) (y - z) = 0
  rw [laplacian_add_E3 h1_c2.neg (contDiffAt_const.mul h2_c2),
    laplacian_const_mul_E3 (-2) h2_c2, hΔ1, hΔ2]
  ring

private noncomputable def poissonP1 (R₀ : ℝ) (u : E3) (θ : sphere (0 : E3) 1) : E3 →L[ℝ] ℝ :=
  (R₀ / (4 * π)) • (
    ((-2 : ℝ) / ‖u - R₀ • (↑θ : E3)‖ ^ 3) • innerSL ℝ u +
    ((-3 : ℝ) * (R₀ ^ 2 - ‖u‖ ^ 2) / ‖u - R₀ • (↑θ : E3)‖ ^ 5) •
      innerSL ℝ (u - R₀ • (↑θ : E3)))

private noncomputable def poissonP2 (R₀ : ℝ) (k : Fin 3) (u : E3) (θ : sphere (0 : E3) 1) :
    E3 →L[ℝ] ℝ :=
  let v : E3 := u - R₀ • (↑θ : E3)
  (R₀ / (4 * π)) • (
    ((-2 : ℝ) / ‖v‖ ^ 3) • (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) +
    ((6 : ℝ) * u k / ‖v‖ ^ 5) • innerSL ℝ v +
    ((-3 : ℝ) * (R₀ ^ 2 - ‖u‖ ^ 2) / ‖v‖ ^ 5) • (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) +
    ((6 : ℝ) * v k / ‖v‖ ^ 5) • innerSL ℝ u +
    ((15 : ℝ) * (R₀ ^ 2 - ‖u‖ ^ 2) * v k / ‖v‖ ^ 7) • innerSL ℝ v)

private lemma hasFDerivAt_poissonKernel {R₀ : ℝ} (hR₀ : 0 < R₀) {u : E3} (hu : ‖u‖ < R₀)
    (θ : sphere (0 : E3) 1) :
    HasFDerivAt (fun w : E3 => poissonKernel R₀ w θ) (poissonP1 R₀ u θ) u := by
  have hne : u - R₀ • (↑θ : E3) ≠ 0 := norm_pos_iff.mp (norm_sub_R_theta_pos hR₀ hu θ)
  have hnum : HasFDerivAt (fun w : E3 => R₀ ^ 2 - ‖w‖ ^ 2) ((-2 : ℝ) • innerSL ℝ u) u := by
    have h : HasFDerivAt (fun w : E3 => R₀ ^ 2 - ‖w‖ ^ 2) _ u :=
      (hasFDerivAt_const (R₀ ^ 2) u).sub (hasFDerivAt_norm_sq_E3 u)
    convert h using 1; ext v; simp [smul_apply, smul_eq_mul]
  have hsub : HasFDerivAt (fun w : E3 => w - R₀ • (↑θ : E3)) (ContinuousLinearMap.id ℝ E3) u :=
    (hasFDerivAt_id u).sub_const _
  have hinv : HasFDerivAt (fun w : E3 => (1 : ℝ) / ‖w - R₀ • (↑θ : E3)‖ ^ 3)
      (((-3 : ℝ) / ‖u - R₀ • (↑θ : E3)‖ ^ 5) • innerSL ℝ (u - R₀ • (↑θ : E3))) u := by
    have h := (hasFDerivAt_inv_norm_pow_E3 3 hne).comp u hsub
    change HasFDerivAt ((fun y : E3 => (1 : ℝ) / ‖y‖ ^ 3) ∘
      fun w : E3 => w - R₀ • (↑θ : E3)) _ u
    convert h using 1; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, Nat.cast_ofNat]
  have hprod : HasFDerivAt (fun w : E3 => (R₀ / (4 * π)) * ((R₀ ^ 2 - ‖w‖ ^ 2) *
      (1 / ‖w - R₀ • (↑θ : E3)‖ ^ 3))) _ u := (hnum.mul hinv).const_mul (R₀ / (4 * π))
  have heq : (fun w : E3 => (R₀ / (4 * π)) * ((R₀ ^ 2 - ‖w‖ ^ 2) *
      (1 / ‖w - R₀ • (↑θ : E3)‖ ^ 3))) = fun w => poissonKernel R₀ w θ := by
    ext w; simp only [poissonKernel]; ring
  rw [heq] at hprod
  convert hprod using 1
  ext v
  simp only [poissonP1, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_poissonP1 {R₀ : ℝ} (hR₀ : 0 < R₀) (k : Fin 3) {u : E3} (hu : ‖u‖ < R₀)
    (θ : sphere (0 : E3) 1) :
    HasFDerivAt (fun w : E3 => poissonP1 R₀ w θ (EuclideanSpace.single k 1))
      (poissonP2 R₀ k u θ) u := by
  let z : E3 := R₀ • (↑θ : E3)
  have hne : u - z ≠ 0 := norm_pos_iff.mp (norm_sub_R_theta_pos hR₀ hu θ)
  have hsub : HasFDerivAt (fun w : E3 => w - z) (ContinuousLinearMap.id ℝ E3) u :=
    (hasFDerivAt_id u).sub_const z
  have hinv3 : HasFDerivAt (fun w : E3 => (1 : ℝ) / ‖w - z‖ ^ 3)
      (((-3 : ℝ) / ‖u - z‖ ^ 5) • innerSL ℝ (u - z)) u := by
    have h := (hasFDerivAt_inv_norm_pow_E3 3 hne).comp u hsub
    change HasFDerivAt ((fun y : E3 => (1 : ℝ) / ‖y‖ ^ 3) ∘ fun w : E3 => w - z) _ u
    convert h using 1; ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, Nat.cast_ofNat]
  have hinv5 : HasFDerivAt (fun w : E3 => (1 : ℝ) / ‖w - z‖ ^ 5)
      (((-5 : ℝ) / ‖u - z‖ ^ 7) • innerSL ℝ (u - z)) u := by
    have h := (hasFDerivAt_inv_norm_pow_E3 5 hne).comp u hsub
    change HasFDerivAt ((fun y : E3 => (1 : ℝ) / ‖y‖ ^ 5) ∘ fun w : E3 => w - z) _ u
    convert h using 1; ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, Nat.cast_ofNat]
  have hnum : HasFDerivAt (fun w : E3 => R₀ ^ 2 - ‖w‖ ^ 2) ((-2 : ℝ) • innerSL ℝ u) u := by
    have h : HasFDerivAt (fun w : E3 => R₀ ^ 2 - ‖w‖ ^ 2) _ u :=
      (hasFDerivAt_const (R₀ ^ 2) u).sub (hasFDerivAt_norm_sq_E3 u)
    convert h using 1; ext w; simp [smul_apply, smul_eq_mul]
  have huk : HasFDerivAt (fun w : E3 => w k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) u :=
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
  have hvk : HasFDerivAt (fun w : E3 => (w - z) k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) u := by
    have h := (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp u hsub
    simpa [Function.comp_def] using h
  have hA := (huk.const_mul (-2 : ℝ)).mul hinv3
  have hB := ((hnum.const_mul (-3 : ℝ)).mul hvk).mul hinv5
  have hfull : HasFDerivAt (fun w : E3 => (R₀ / (4 * π)) *
      ((-2 * w k) * (1 / ‖w - z‖ ^ 3) +
        (-3 * (R₀ ^ 2 - ‖w‖ ^ 2)) * (w - z) k * (1 / ‖w - z‖ ^ 5))) _ u :=
    (hA.add hB).const_mul (R₀ / (4 * π))
  have heq : (fun w : E3 => (R₀ / (4 * π)) *
      ((-2 * w k) * (1 / ‖w - z‖ ^ 3) +
        (-3 * (R₀ ^ 2 - ‖w‖ ^ 2)) * (w - z) k * (1 / ‖w - z‖ ^ 5))) =
      fun w : E3 => poissonP1 R₀ w θ (EuclideanSpace.single k 1) := by
    ext w
    simp only [poissonP1, z, add_apply, smul_apply, innerSL_apply_apply, inner_single_E3,
      smul_eq_mul]
    ring
  rw [heq] at hfull
  convert hfull using 1
  ext w
  simp only [poissonP2, z, add_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.proj,
    PiLp.proj_apply, smul_eq_mul, Pi.mul_apply]
  ring

private lemma continuous_poissonP1 {R₀ : ℝ} (hR₀ : 0 < R₀) {u : E3} (hu : ‖u‖ < R₀) :
    Continuous (fun θ : sphere (0 : E3) 1 => poissonP1 R₀ u θ) := by
  have hv : Continuous (fun θ : sphere (0 : E3) 1 => u - R₀ • (↑θ : E3)) := by fun_prop
  have hne3 : ∀ θ : sphere (0 : E3) 1, ‖u - R₀ • (↑θ : E3)‖ ^ 3 ≠ 0 := fun θ =>
    pow_ne_zero 3 (norm_sub_R_theta_pos hR₀ hu θ).ne'
  have hne5 : ∀ θ : sphere (0 : E3) 1, ‖u - R₀ • (↑θ : E3)‖ ^ 5 ≠ 0 := fun θ =>
    pow_ne_zero 5 (norm_sub_R_theta_pos hR₀ hu θ).ne'
  unfold poissonP1
  refine Continuous.smul (continuous_const (y := R₀ / (4 * π))) (Continuous.add ?_ ?_)
  · exact Continuous.smul (Continuous.div (continuous_const (y := (-2 : ℝ))) (hv.norm.pow 3) hne3)
      (continuous_const (y := innerSL ℝ u))
  · exact Continuous.smul
      (Continuous.div (continuous_const (y := (-3 : ℝ) * (R₀ ^ 2 - ‖u‖ ^ 2))) (hv.norm.pow 5) hne5)
      ((innerSL ℝ).continuous.comp hv)

private lemma continuous_poissonP2 {R₀ : ℝ} (hR₀ : 0 < R₀) (k : Fin 3) {u : E3} (hu : ‖u‖ < R₀) :
    Continuous (fun θ : sphere (0 : E3) 1 => poissonP2 R₀ k u θ) := by
  have hv : Continuous (fun θ : sphere (0 : E3) 1 => u - R₀ • (↑θ : E3)) := by fun_prop
  have hne3 : ∀ θ : sphere (0 : E3) 1, ‖u - R₀ • (↑θ : E3)‖ ^ 3 ≠ 0 := fun θ =>
    pow_ne_zero 3 (norm_sub_R_theta_pos hR₀ hu θ).ne'
  have hne5 : ∀ θ : sphere (0 : E3) 1, ‖u - R₀ • (↑θ : E3)‖ ^ 5 ≠ 0 := fun θ =>
    pow_ne_zero 5 (norm_sub_R_theta_pos hR₀ hu θ).ne'
  have hne7 : ∀ θ : sphere (0 : E3) 1, ‖u - R₀ • (↑θ : E3)‖ ^ 7 ≠ 0 := fun θ =>
    pow_ne_zero 7 (norm_sub_R_theta_pos hR₀ hu θ).ne'
  have hvk : Continuous (fun θ : sphere (0 : E3) 1 => (u - R₀ • (↑θ : E3)) k) :=
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.comp hv
  have hc1 : Continuous (fun θ : sphere (0 : E3) 1 =>
      ((-2 : ℝ) / ‖u - R₀ • (↑θ : E3)‖ ^ 3) • (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)) :=
    Continuous.smul (Continuous.div continuous_const (hv.norm.pow 3) hne3) continuous_const
  have hc2 : Continuous (fun θ : sphere (0 : E3) 1 =>
      ((6 : ℝ) * u k / ‖u - R₀ • (↑θ : E3)‖ ^ 5) • innerSL ℝ (u - R₀ • (↑θ : E3))) :=
    Continuous.smul (Continuous.div continuous_const (hv.norm.pow 5) hne5)
      ((innerSL ℝ).continuous.comp hv)
  have hc3 : Continuous (fun θ : sphere (0 : E3) 1 =>
      ((-3 : ℝ) * (R₀ ^ 2 - ‖u‖ ^ 2) / ‖u - R₀ • (↑θ : E3)‖ ^ 5) •
        (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)) :=
    Continuous.smul (Continuous.div continuous_const (hv.norm.pow 5) hne5) continuous_const
  have hc4 : Continuous (fun θ : sphere (0 : E3) 1 =>
      ((6 : ℝ) * (u - R₀ • (↑θ : E3)) k / ‖u - R₀ • (↑θ : E3)‖ ^ 5) • innerSL ℝ u) :=
    Continuous.smul (Continuous.div (continuous_const.mul hvk) (hv.norm.pow 5) hne5)
      continuous_const
  have hc5 : Continuous (fun θ : sphere (0 : E3) 1 =>
      ((15 : ℝ) * (R₀ ^ 2 - ‖u‖ ^ 2) * (u - R₀ • (↑θ : E3)) k / ‖u - R₀ • (↑θ : E3)‖ ^ 7) •
        innerSL ℝ (u - R₀ • (↑θ : E3))) :=
    Continuous.smul (Continuous.div (continuous_const.mul hvk) (hv.norm.pow 7) hne7)
      ((innerSL ℝ).continuous.comp hv)
  unfold poissonP2
  exact Continuous.smul (continuous_const (y :=
    R₀ / (4 * π))) ((((hc1.add hc2).add hc3).add hc4).add hc5)

private lemma norm_poissonP1_le {R₀ δ : ℝ} (hR₀ : 0 < R₀) (hδ : 0 < δ) {u : E3} (hu : ‖u‖ < R₀)
    {θ : sphere (0 : E3) 1} (hd : δ ≤ ‖u - R₀ • (↑θ : E3)‖) :
    ‖poissonP1 R₀ u θ‖ ≤
      (R₀ / (4 * π)) * (2 / δ ^ 3 * R₀ + 3 * R₀ ^ 2 / δ ^ 5 * (2 * R₀)) := by
  let v : E3 := u - R₀ • (↑θ : E3)
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hδ hd
  have hθ : ‖(↑θ : E3)‖ = 1 := by simp
  have hv_le : ‖v‖ ≤ 2 * R₀ := by
    calc ‖v‖ ≤ ‖u‖ + ‖R₀ • (↑θ : E3)‖ := norm_sub_le _ _
      _ = ‖u‖ + R₀ := by rw [norm_smul, Real.norm_of_nonneg hR₀.le, hθ, mul_one]
      _ ≤ 2 * R₀ := by linarith
  have h1 : ‖((-2 : ℝ) / ‖v‖ ^ 3) • innerSL ℝ u‖ ≤ 2 / δ ^ 3 * R₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (pow_pos hv_pos 3), innerSL_apply_norm]
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (pow_pos hδ 3)
      (pow_le_pow_left₀ hδ.le hd 3)) hu.le (norm_nonneg u) (by positivity)
  have h2 : ‖((-3 : ℝ) * (R₀ ^ 2 - ‖u‖ ^ 2) / ‖v‖ ^ 5) • innerSL ℝ v‖ ≤
      3 * R₀ ^ 2 / δ ^ 5 * (2 * R₀) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (by nlinarith [norm_nonneg u] : 0 ≤ R₀ ^ 2 - ‖u‖ ^ 2),
      abs_of_pos (pow_pos hv_pos 5), innerSL_apply_norm]
    exact mul_le_mul (div_le_div₀ (by positivity) (by nlinarith [sq_nonneg ‖u‖])
      (pow_pos hδ 5) (pow_le_pow_left₀ hδ.le hd 5)) hv_le (norm_nonneg v) (by positivity)
  unfold poissonP1
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R₀ / (4 * π))]
  exact mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _) (add_le_add h1 h2)) (by positivity)

private lemma norm_poissonP2_le {R₀ δ : ℝ} (hR₀ : 0 < R₀) (hδ : 0 < δ) (k : Fin 3) {u : E3}
    (hu : ‖u‖ < R₀) {θ : sphere (0 : E3) 1} (hd : δ ≤ ‖u - R₀ • (↑θ : E3)‖) :
    ‖poissonP2 R₀ k u θ‖ ≤
      (R₀ / (4 * π)) *
        (2 / δ ^ 3 + 6 * R₀ / δ ^ 5 * (2 * R₀) + 3 * R₀ ^ 2 / δ ^ 5 +
          6 * (2 * R₀) / δ ^ 5 * R₀ + 15 * R₀ ^ 2 * (2 * R₀) / δ ^ 7 * (2 * R₀)) := by
  let v : E3 := u - R₀ • (↑θ : E3)
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hδ hd
  have hθ : ‖(↑θ : E3)‖ = 1 := by simp
  have hv_le : ‖v‖ ≤ 2 * R₀ := by
    calc ‖v‖ ≤ ‖u‖ + ‖R₀ • (↑θ : E3)‖ := norm_sub_le _ _
      _ = ‖u‖ + R₀ := by rw [norm_smul, Real.norm_of_nonneg hR₀.le, hθ, mul_one]
      _ ≤ 2 * R₀ := by linarith
  have huk_le : |u k| ≤ R₀ :=
    le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u k) hu.le
  have hvk_le : |v k| ≤ 2 * R₀ :=
    le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k) hv_le
  have hproj_le : ‖(EuclideanSpace.proj k : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simpa using PiLp.norm_apply_le w k
  have ht1 : ‖((-2 : ℝ) / ‖v‖ ^ 3) • (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)‖ ≤ 2 / δ ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (pow_pos hv_pos 3)]
    calc 2 / ‖v‖ ^ 3 * ‖(EuclideanSpace.proj k : E3 →L[ℝ] ℝ)‖
        ≤ 2 / δ ^ 3 * 1 := mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (pow_pos hδ 3)
          (pow_le_pow_left₀ hδ.le hd 3)) hproj_le (norm_nonneg _) (by positivity)
      _ = 2 / δ ^ 3 := mul_one _
  have ht2 : ‖((6 : ℝ) * u k / ‖v‖ ^ 5) • innerSL ℝ v‖ ≤ 6 * R₀ / δ ^ 5 * (2 * R₀) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos (pow_pos hv_pos 5), innerSL_apply_norm]
    exact mul_le_mul (div_le_div₀ (by positivity) (by nlinarith) (pow_pos hδ 5)
      (pow_le_pow_left₀ hδ.le hd 5)) hv_le (norm_nonneg _) (by positivity)
  have ht3 : ‖((-3 : ℝ) * (R₀ ^ 2 - ‖u‖ ^ 2) / ‖v‖ ^ 5) •
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)‖ ≤ 3 * R₀ ^ 2 / δ ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (by nlinarith [norm_nonneg u] : 0 ≤ R₀ ^ 2 - ‖u‖ ^ 2),
      abs_of_pos (pow_pos hv_pos 5)]
    calc 3 * (R₀ ^ 2 - ‖u‖ ^ 2) / ‖v‖ ^ 5 * ‖(EuclideanSpace.proj k : E3 →L[ℝ] ℝ)‖
        ≤ 3 * R₀ ^ 2 / δ ^ 5 * 1 := mul_le_mul
          (div_le_div₀ (by positivity) (by nlinarith [sq_nonneg ‖u‖]) (pow_pos hδ 5)
            (pow_le_pow_left₀ hδ.le hd 5)) hproj_le (norm_nonneg _) (by positivity)
      _ = 3 * R₀ ^ 2 / δ ^ 5 := mul_one _
  have ht4 : ‖((6 : ℝ) * v k / ‖v‖ ^ 5) • innerSL ℝ u‖ ≤ 6 * (2 * R₀) / δ ^ 5 * R₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos (pow_pos hv_pos 5), innerSL_apply_norm]
    exact mul_le_mul (div_le_div₀ (by positivity) (by nlinarith) (pow_pos hδ 5)
      (pow_le_pow_left₀ hδ.le hd 5)) hu.le (norm_nonneg _) (by positivity)
  have ht5 : ‖((15 : ℝ) * (R₀ ^ 2 - ‖u‖ ^ 2) * v k / ‖v‖ ^ 7) • innerSL ℝ v‖ ≤
      15 * R₀ ^ 2 * (2 * R₀) / δ ^ 7 * (2 * R₀) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 15),
      abs_of_nonneg (by nlinarith [norm_nonneg u] : 0 ≤ R₀ ^ 2 - ‖u‖ ^ 2),
      abs_of_pos (pow_pos hv_pos 7), innerSL_apply_norm]
    have hnum : 15 * (R₀ ^ 2 - ‖u‖ ^ 2) * |v k| ≤ 15 * R₀ ^ 2 * (2 * R₀) :=
      mul_le_mul (by nlinarith [sq_nonneg ‖u‖]) hvk_le (abs_nonneg _) (by positivity)
    exact mul_le_mul (div_le_div₀ (by positivity) hnum (pow_pos hδ 7)
      (pow_le_pow_left₀ hδ.le hd 7)) hv_le (norm_nonneg _) (by positivity)
  unfold poissonP2
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R₀ / (4 * π))]
  have h12 := le_trans (norm_add_le _ _) (add_le_add ht1 ht2)
  have h123 := le_trans (norm_add_le _ _) (add_le_add h12 ht3)
  have h1234 := le_trans (norm_add_le _ _) (add_le_add h123 ht4)
  exact mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _) (add_le_add h1234 ht5)) (by
    positivity)

private lemma contDiffOn_poissonIntegral {R₀ : ℝ} (hR₀ : 0 < R₀)
    {f : sphere (0 : E3) 1 → ℝ} (hf : Continuous f) :
    ContDiffOn ℝ 2 (fun y : E3 => ∫ θ : sphere (0 : E3) 1, poissonKernel R₀ y θ * f θ ∂σ₁)
      (Metric.ball 0 R₀) ∧
    ∀ y ∈ Metric.ball (0 : E3) R₀,
      Δ (fun u : E3 => ∫ θ : sphere (0 : E3) 1, poissonKernel R₀ u θ * f θ ∂σ₁) y = 0 := by
  have hf_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : sphere (0 : E3) 1, |f θ| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (continuous_abs.comp hf).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun θ => le_trans (hM ⟨θ, mem_univ _, rfl⟩) (le_max_left _ _)⟩
  obtain ⟨Mf, hMf_nn, hMf⟩ := hf_bd
  let h : E3 → ℝ := fun y => ∫ θ : sphere (0 : E3) 1, poissonKernel R₀ y θ * f θ ∂σ₁
  have hh_fderiv : ∀ y ∈ Metric.ball (0 : E3) R₀,
      HasFDerivAt h (∫ θ : sphere (0 : E3) 1, f θ • poissonP1 R₀ y θ ∂σ₁) y := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    let δ : ℝ := (R₀ - ‖y‖) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hball_sub : ∀ u ∈ Metric.ball y δ, ‖u‖ ≤ ‖y‖ + δ := fun u hu => by
      rw [Metric.mem_ball, dist_eq_norm] at hu
      calc ‖u‖ = ‖(u - y) + y‖ := by abel_nf
        _ ≤ ‖u - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ δ + ‖y‖ := by linarith
        _ = ‖y‖ + δ := add_comm _ _
    have hden_ge : ∀ u ∈ Metric.ball y δ, ∀ θ : sphere (0 : E3) 1,
        δ ≤ ‖u - R₀ • (↑θ : E3)‖ := fun u hu θ => by
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hRθ : ‖R₀ • (↑θ : E3)‖ = R₀ := by
        rw [norm_smul, Real.norm_of_nonneg hR₀.le, hθ, mul_one]
      have hle := norm_sub_norm_le (R₀ • (↑θ : E3)) u
      rw [norm_sub_rev, hRθ] at hle
      have hu_le := hball_sub u hu
      dsimp only [δ] at hu_le ⊢; linarith
    let C1 : ℝ := Mf * ((R₀ / (4 * π)) * (2 / δ ^ 3 * R₀ + 3 * R₀ ^ 2 / δ ^ 5 * (2 * R₀)))
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun u (θ : sphere (0 : E3) 1) => poissonKernel R₀ u θ * f θ)
      (F' := fun u (θ : sphere (0 : E3) 1) => f θ • poissonP1 R₀ u θ)
      (s := Metric.ball y δ) (Metric.ball_mem_nhds y hδ)
      (bound := fun _ : sphere (0 : E3) 1 => C1) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [Metric.ball_mem_nhds y hδ] with u hu
      have hu_lt : ‖u‖ < R₀ := by have := hball_sub u hu; dsimp only [δ] at this; linarith
      have hcont : Continuous (fun θ : sphere (0 : E3) 1 => poissonKernel R₀ u θ * f θ) := by
        have hv : Continuous (fun θ : sphere (0 : E3) 1 => u - R₀ • (↑θ : E3)) := by fun_prop
        exact (continuous_const.mul (continuous_const.div (hv.norm.pow 3)
          fun θ => pow_ne_zero 3 (norm_sub_R_theta_pos hR₀ hu_lt θ).ne')).mul hf
      exact hcont.aestronglyMeasurable
    · have hcont : Continuous (fun θ : sphere (0 : E3) 1 => poissonKernel R₀ y θ * f θ) := by
        have hv : Continuous (fun θ : sphere (0 : E3) 1 => y - R₀ • (↑θ : E3)) := by fun_prop
        exact (continuous_const.mul (continuous_const.div (hv.norm.pow 3)
          fun θ => pow_ne_zero 3 (norm_sub_R_theta_pos hR₀ hy θ).ne')).mul hf
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (hf.smul (continuous_poissonP1 hR₀ hy)).aestronglyMeasurable
    · refine Eventually.of_forall fun θ u hu => ?_
      have hu_lt : ‖u‖ < R₀ := by have := hball_sub u hu; dsimp only [δ] at this; linarith
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hMf θ) (norm_poissonP1_le hR₀ hδ hu_lt (hden_ge u hu θ))
        (norm_nonneg _) hMf_nn
    · exact integrable_const _
    · refine Eventually.of_forall fun θ u hu => ?_
      have hu_lt : ‖u‖ < R₀ := by have := hball_sub u hu; dsimp only [δ] at this; linarith
      have h1 := (hasFDerivAt_poissonKernel hR₀ hu_lt θ).mul_const (f θ)
      convert h1 using 1
  have hh_fderiv2 : ∀ k : Fin 3, ∀ y ∈ Metric.ball (0 : E3) R₀,
      HasFDerivAt (fun u : E3 => fderiv ℝ h u (EuclideanSpace.single k 1))
        (∫ θ : sphere (0 : E3) 1, f θ • poissonP2 R₀ k y θ ∂σ₁) y := by
    intro k y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    let δ : ℝ := (R₀ - ‖y‖) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hball_sub : ∀ u ∈ Metric.ball y δ, ‖u‖ ≤ ‖y‖ + δ := fun u hu => by
      rw [Metric.mem_ball, dist_eq_norm] at hu
      calc ‖u‖ = ‖(u - y) + y‖ := by abel_nf
        _ ≤ ‖u - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ δ + ‖y‖ := by linarith
        _ = ‖y‖ + δ := add_comm _ _
    have hden_ge : ∀ u ∈ Metric.ball y δ, ∀ θ : sphere (0 : E3) 1,
        δ ≤ ‖u - R₀ • (↑θ : E3)‖ := fun u hu θ => by
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hRθ : ‖R₀ • (↑θ : E3)‖ = R₀ := by
        rw [norm_smul, Real.norm_of_nonneg hR₀.le, hθ, mul_one]
      have hle := norm_sub_norm_le (R₀ • (↑θ : E3)) u
      rw [norm_sub_rev, hRθ] at hle
      have hu_le := hball_sub u hu
      dsimp only [δ] at hu_le ⊢; linarith
    have hev_fderiv : (fun u : E3 => fderiv ℝ h u (EuclideanSpace.single k 1)) =ᶠ[𝓝 y]
        fun u : E3 =>
          ∫ θ : sphere (0 : E3) 1, poissonP1 R₀ u θ (EuclideanSpace.single k 1) * f θ ∂σ₁ := by
      filter_upwards [Metric.ball_mem_nhds y hδ] with u hu
      have hu_lt : ‖u‖ < R₀ := by have := hball_sub u hu; dsimp only [δ] at this; linarith
      have hu_mem : u ∈ Metric.ball (0 : E3) R₀ := by simpa [Metric.mem_ball, dist_zero_right]
      rw [(hh_fderiv u hu_mem).fderiv]
      have hint : Integrable (fun θ : sphere (0 : E3) 1 => f θ • poissonP1 R₀ u θ) σ₁ :=
        (hf.smul (continuous_poissonP1 hR₀ hu_lt)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcomm :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).integral_comp_comm hint
      change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1))
        (∫ θ : sphere (0 : E3) 1, f θ • poissonP1 R₀ u θ ∂σ₁) = _
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      simp [smul_eq_mul, mul_comm]
    let C2 : ℝ := Mf * ((R₀ / (4 * π)) *
      (2 / δ ^ 3 + 6 * R₀ / δ ^ 5 * (2 * R₀) + 3 * R₀ ^ 2 / δ ^ 5 +
        6 * (2 * R₀) / δ ^ 5 * R₀ + 15 * R₀ ^ 2 * (2 * R₀) / δ ^ 7 * (2 * R₀)))
    have hmain : HasFDerivAt
        (fun u : E3 =>
          ∫ θ : sphere (0 : E3) 1, poissonP1 R₀ u θ (EuclideanSpace.single k 1) * f θ ∂σ₁)
        (∫ θ : sphere (0 : E3) 1, f θ • poissonP2 R₀ k y θ ∂σ₁) y := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun u (θ : sphere (0 : E3) 1) => poissonP1 R₀ u θ (EuclideanSpace.single k 1) * f θ)
        (F' := fun u (θ : sphere (0 : E3) 1) => f θ • poissonP2 R₀ k u θ)
        (s := Metric.ball y δ) (Metric.ball_mem_nhds y hδ)
        (bound := fun _ : sphere (0 : E3) 1 => C2) ?_ ?_ ?_ ?_ ?_ ?_
      · filter_upwards [Metric.ball_mem_nhds y hδ] with u hu
        have hu_lt : ‖u‖ < R₀ := by have := hball_sub u hu; dsimp only [δ] at this; linarith
        exact (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp
          (continuous_poissonP1 hR₀ hu_lt)).mul hf).aestronglyMeasurable
      · exact (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp
          (continuous_poissonP1 hR₀ hy)).mul hf).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      · exact (hf.smul (continuous_poissonP2 hR₀ k hy)).aestronglyMeasurable
      · refine Eventually.of_forall fun θ u hu => ?_
        have hu_lt : ‖u‖ < R₀ := by have := hball_sub u hu; dsimp only [δ] at this; linarith
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hMf θ) (norm_poissonP2_le hR₀ hδ k hu_lt (hden_ge u hu θ))
          (norm_nonneg _) hMf_nn
      · exact integrable_const _
      · refine Eventually.of_forall fun θ u hu => ?_
        have hu_lt : ‖u‖ < R₀ := by have := hball_sub u hu; dsimp only [δ] at this; linarith
        have h1 := (hasFDerivAt_poissonP1 hR₀ k hu_lt θ).mul_const (f θ)
        convert h1 using 1
    exact hmain.congr_of_eventuallyEq hev_fderiv
  have hh_c2 : ContDiffOn ℝ 2 h (Metric.ball 0 R₀) := by
    intro y hy
    have hball_nhds : Metric.ball (0 : E3) R₀ ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hy
    have hfd_eq : fderiv ℝ h =ᶠ[𝓝 y] fun u =>
        ∑ k : Fin 3, (fderiv ℝ h u (EuclideanSpace.single k 1)) •
          (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) := by
      filter_upwards [hball_nhds] with u _
      ext v
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
      have hv : v = ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
        ext i
        simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply]
        fin_cases i <;> simp
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hcoord_c1 : ∀ k : Fin 3,
        ContDiffAt ℝ 1 (fun u : E3 => fderiv ℝ h u (EuclideanSpace.single k 1)) y := by
      intro k
      rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
        contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun u => ∫ θ : sphere (0 : E3) 1, f θ • poissonP2 R₀ k u θ ∂σ₁,
        ⟨Metric.ball 0 R₀, hball_nhds, fun u hu => hh_fderiv2 k u hu⟩, ?_⟩
      rw [Nat.cast_zero, contDiffAt_zero]
      refine ⟨Metric.ball 0 R₀, hball_nhds, Metric.isOpen_ball.continuousOn_iff.mpr
        fun y₀ hy₀ => ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hy₀
      let δ : ℝ := (R₀ - ‖y₀‖) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hball_sub : ∀ u ∈ Metric.ball y₀ δ, ‖u‖ ≤ ‖y₀‖ + δ := fun u hu => by
        rw [Metric.mem_ball, dist_eq_norm] at hu
        calc ‖u‖ = ‖(u - y₀) + y₀‖ := by abel_nf
          _ ≤ ‖u - y₀‖ + ‖y₀‖ := norm_add_le _ _
          _ ≤ δ + ‖y₀‖ := by linarith
          _ = ‖y₀‖ + δ := add_comm _ _
      have hden_ge : ∀ u ∈ Metric.ball y₀ δ, ∀ θ : sphere (0 : E3) 1,
          δ ≤ ‖u - R₀ • (↑θ : E3)‖ := fun u hu θ => by
        have hθ : ‖(↑θ : E3)‖ = 1 := by simp
        have hRθ : ‖R₀ • (↑θ : E3)‖ = R₀ := by
          rw [norm_smul, Real.norm_of_nonneg hR₀.le, hθ, mul_one]
        have hle := norm_sub_norm_le (R₀ • (↑θ : E3)) u
        rw [norm_sub_rev, hRθ] at hle
        have hu_le := hball_sub u hu
        dsimp only [δ] at hu_le ⊢; linarith
      let C2 : ℝ := Mf * ((R₀ / (4 * π)) *
        (2 / δ ^ 3 + 6 * R₀ / δ ^ 5 * (2 * R₀) + 3 * R₀ ^ 2 / δ ^ 5 +
          6 * (2 * R₀) / δ ^ 5 * R₀ + 15 * R₀ ^ 2 * (2 * R₀) / δ ^ 7 * (2 * R₀)))
      refine continuousAt_of_dominated
        (F := fun u (θ : sphere (0 : E3) 1) => f θ • poissonP2 R₀ k u θ)
        (bound := fun _ : sphere (0 : E3) 1 => C2) ?_ ?_ ?_ ?_
      · filter_upwards [Metric.ball_mem_nhds y₀ hδ] with u hu
        have hu_lt : ‖u‖ < R₀ := by have := hball_sub u hu; dsimp only [δ] at this; linarith
        exact (hf.smul (continuous_poissonP2 hR₀ k hu_lt)).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds y₀ hδ] with u hu
        refine Eventually.of_forall fun θ => ?_
        have hu_lt : ‖u‖ < R₀ := by have := hball_sub u hu; dsimp only [δ] at this; linarith
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hMf θ) (norm_poissonP2_le hR₀ hδ k hu_lt (hden_ge u hu θ))
          (norm_nonneg _) hMf_nn
      · exact integrable_const _
      · refine Eventually.of_forall fun θ => ?_
        have hne_y : ‖y₀ - R₀ • (↑θ : E3)‖ ≠ 0 := (norm_sub_R_theta_pos hR₀ hy₀ θ).ne'
        have hv_cont : ContinuousAt (fun u : E3 => u - R₀ • (↑θ : E3)) y₀ :=
          continuousAt_id.sub continuousAt_const
        have huk_cont : ContinuousAt (fun u : E3 => u k) y₀ :=
          (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.continuousAt
        have hvk_cont : ContinuousAt (fun u : E3 => (u - R₀ • (↑θ : E3)) k) y₀ :=
          (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.continuousAt.comp hv_cont
        have hnum_cont : ContinuousAt (fun u : E3 => R₀ ^ 2 - ‖u‖ ^ 2) y₀ :=
          continuousAt_const.sub (continuous_norm.pow 2).continuousAt
        have hc1 : ContinuousAt (fun u : E3 =>
            ((-2 : ℝ) / ‖u - R₀ • (↑θ : E3)‖ ^ 3) • (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)) y₀ :=
          ContinuousAt.smul (ContinuousAt.div continuousAt_const (hv_cont.norm.pow 3)
            (pow_ne_zero 3 hne_y)) continuousAt_const
        have hc2 : ContinuousAt (fun u : E3 =>
            ((6 : ℝ) * u k / ‖u - R₀ • (↑θ : E3)‖ ^ 5) • innerSL ℝ (u - R₀ • (↑θ : E3))) y₀ :=
          ContinuousAt.smul (ContinuousAt.div (continuousAt_const.mul huk_cont)
            (hv_cont.norm.pow 5) (pow_ne_zero 5 hne_y))
            ((innerSL ℝ).continuous.continuousAt.comp hv_cont)
        have hc3 : ContinuousAt (fun u : E3 =>
            ((-3 : ℝ) * (R₀ ^ 2 - ‖u‖ ^ 2) / ‖u - R₀ • (↑θ : E3)‖ ^ 5) •
              (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)) y₀ :=
          ContinuousAt.smul (ContinuousAt.div (continuousAt_const.mul hnum_cont)
            (hv_cont.norm.pow 5) (pow_ne_zero 5 hne_y)) continuousAt_const
        have hc4 : ContinuousAt (fun u : E3 =>
            ((6 : ℝ) * (u - R₀ • (↑θ : E3)) k / ‖u - R₀ • (↑θ : E3)‖ ^ 5) • innerSL ℝ u) y₀ :=
          ContinuousAt.smul (ContinuousAt.div (continuousAt_const.mul hvk_cont)
            (hv_cont.norm.pow 5) (pow_ne_zero 5 hne_y)) (innerSL ℝ).continuous.continuousAt
        have hc5 : ContinuousAt (fun u : E3 =>
            ((15 : ℝ) * (R₀ ^ 2 - ‖u‖ ^ 2) * (u - R₀ • (↑θ : E3)) k / ‖u - R₀ • (↑θ : E3)‖ ^ 7) •
              innerSL ℝ (u - R₀ • (↑θ : E3))) y₀ :=
          ContinuousAt.smul (ContinuousAt.div ((continuousAt_const.mul hnum_cont).mul hvk_cont)
            (hv_cont.norm.pow 7) (pow_ne_zero 7 hne_y))
            ((innerSL ℝ).continuous.continuousAt.comp hv_cont)
        unfold poissonP2
        exact ContinuousAt.smul (continuousAt_const (y := f θ))
          (ContinuousAt.smul (continuousAt_const (y := R₀ / (4 * π)))
            ((((hc1.add hc2).add hc3).add hc4).add hc5))
    have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ h) y := by
      have hsum_c1 : ContDiffAt ℝ 1 (fun u =>
          ∑ k : Fin 3, (fderiv ℝ h u (EuclideanSpace.single k 1)) •
            (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)) y := by
        simp_rw [Fin.sum_univ_three]
        exact (((hcoord_c1 0).smul contDiffAt_const).add ((hcoord_c1 1).smul contDiffAt_const)).add
          ((hcoord_c1 2).smul contDiffAt_const)
      exact hsum_c1.congr_of_eventuallyEq hfd_eq
    have hh_c2_at : ContDiffAt ℝ 2 h y := by
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
        contDiffAt_succ_iff_hasFDerivAt]
      exact ⟨fderiv ℝ h, ⟨Metric.ball 0 R₀, hball_nhds, fun u hu =>
        (hh_fderiv u hu).differentiableAt.hasFDerivAt⟩, hfd_c1⟩
    exact hh_c2_at.contDiffWithinAt
  refine ⟨hh_c2, fun y hy => ?_⟩
  have hy_lt : ‖y‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hy
  rw [laplacian_eq_sum_fderiv_pderiv (hh_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hy))]
  have hterm : ∀ k : Fin 3,
      fderiv ℝ (fun u : E3 => fderiv ℝ h u (EuclideanSpace.single k 1)) y
        (EuclideanSpace.single k 1) =
      ∫ θ : sphere (0 : E3) 1,
        f θ * poissonP2 R₀ k y θ (EuclideanSpace.single k 1) ∂σ₁ := by
    intro k
    rw [(hh_fderiv2 k y hy).fderiv]
    have hint : Integrable (fun θ : sphere (0 : E3) 1 => f θ • poissonP2 R₀ k y θ) σ₁ :=
      (hf.smul (continuous_poissonP2 hR₀ k hy_lt)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomm :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).integral_comp_comm hint
    change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1))
      (∫ θ : sphere (0 : E3) 1, f θ • poissonP2 R₀ k y θ ∂σ₁) = _
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp [smul_eq_mul]
  simp_rw [hterm]
  rw [← integral_fin3_sum]
  · have hsum0 : ∀ θ : sphere (0 : E3) 1,
        (∑ k : Fin 3, f θ * poissonP2 R₀ k y θ (EuclideanSpace.single k 1)) = 0 := fun θ => by
      rw [← Finset.mul_sum]
      have hΔ0 := laplacian_poissonKernel_eq_zero hR₀ θ hy_lt
      have hP_c2 : ContDiffAt ℝ 2 (fun u : E3 => poissonKernel R₀ u θ) y := by
        have hne : y - R₀ • (↑θ : E3) ≠ 0 := norm_pos_iff.mp (norm_sub_R_theta_pos hR₀ hy_lt θ)
        have hnum : ContDiffAt ℝ 2 (fun u : E3 => R₀ ^ 2 - ‖u‖ ^ 2) y := by
          have heq : (fun u : E3 => R₀ ^ 2 - ‖u‖ ^ 2) = fun u => R₀ ^ 2 - inner ℝ u u := by
            ext u; rw [real_inner_self_eq_norm_sq]
          rw [heq]; exact contDiffAt_const.sub (contDiff_id.inner ℝ contDiff_id).contDiffAt
        have hden : ContDiffAt ℝ 2 (fun u : E3 => ‖u - R₀ • (↑θ : E3)‖ ^ 3) y :=
          ((contDiffAt_id.norm ℝ hne).comp y (contDiffAt_id.sub contDiffAt_const)).pow 3
        exact contDiffAt_const.mul (hnum.div hden (pow_ne_zero 3 (norm_ne_zero_iff.mpr hne)))
      rw [laplacian_eq_sum_fderiv_pderiv hP_c2] at hΔ0
      have hmatch : ∀ k : Fin 3,
          poissonP2 R₀ k y θ (EuclideanSpace.single k 1) =
          fderiv ℝ (fun u : E3 => fderiv ℝ (fun w => poissonKernel R₀ w θ) u
            (EuclideanSpace.single k 1)) y (EuclideanSpace.single k 1) := fun k => by
        have hev : (fun u : E3 => fderiv ℝ (fun w => poissonKernel R₀ w θ) u
            (EuclideanSpace.single k 1)) =ᶠ[𝓝 y]
            fun u : E3 => poissonP1 R₀ u θ (EuclideanSpace.single k 1) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hy] with u hu
          have hu_lt : ‖u‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hu
          rw [(hasFDerivAt_poissonKernel hR₀ hu_lt θ).fderiv]
        rw [hev.fderiv_eq, (hasFDerivAt_poissonP1 hR₀ k hy_lt θ).fderiv]
      simp_rw [hmatch]
      rw [hΔ0, mul_zero]
    simp_rw [hsum0, integral_zero]
  · intro k
    exact (hf.mul ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp
      (continuous_poissonP2 hR₀ k hy_lt))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

private lemma integral_poissonKernel_eq_one {R₀ : ℝ} (hR₀ : 0 < R₀) {y : E3} (hy : ‖y‖ < R₀) :
    ∫ θ : sphere (0 : E3) 1, poissonKernel R₀ y θ ∂σ₁ = 1 := by
  let I : E3 → ℝ := fun u => ∫ θ : sphere (0 : E3) 1, poissonKernel R₀ u θ * (1 : ℝ) ∂σ₁
  have hI_eq : ∀ u : E3, ∫ θ : sphere (0 : E3) 1, poissonKernel R₀ u θ ∂σ₁ = I u := fun u => by
    simp [I]
  rw [hI_eq]
  have hI0 : I 0 = 1 := by
    dsimp only [I, poissonKernel]
    have hval : ∀ θ : sphere (0 : E3) 1,
        R₀ / (4 * π) * ((R₀ ^ 2 - ‖(0 : E3)‖ ^ 2) / ‖(0 : E3) - R₀ • (↑θ : E3)‖ ^ 3) * 1 =
        1 / (4 * π) := fun θ => by
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      rw [norm_zero, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hR₀.le, hθ, mul_one]
      have hpi : (4 : ℝ) * π ≠ 0 := by positivity
      field_simp [hR₀.ne', hpi]
      ring
    simp_rw [hval]
    rw [integral_const, smul_eq_mul, toSphere_real_univ]
    have hpi : (4 : ℝ) * π ≠ 0 := by positivity
    field_simp [hpi]
  by_cases hy0 : y = 0
  · rw [hy0, hI0]
  -- Rotational invariance: `I (T u) = I u` for any linear isometry `T : E3 ≃ₗᵢ[ℝ] E3`
  have hI_rot : ∀ (T : E3 ≃ₗᵢ[ℝ] E3) (u : E3), I (T u) = I u := fun T u => by
    dsimp only [I]
    have hstep : ∀ θ : sphere (0 : E3) 1,
        poissonKernel R₀ (T u) θ * 1 =
        (R₀ / (4 * π)) * ((R₀ ^ 2 - ‖u‖ ^ 2) / ‖u - R₀ • T.symm (↑θ : E3)‖ ^ 3) * 1 := fun θ => by
      simp only [poissonKernel, T.norm_map, mul_one]
      congr 2
      have hnorm_eq : ‖T u - R₀ • (↑θ : E3)‖ = ‖u - R₀ • T.symm (↑θ : E3)‖ := by
        calc ‖T u - R₀ • (↑θ : E3)‖
            = ‖T.symm (T u - R₀ • (↑θ : E3))‖ := (T.symm.norm_map _).symm
          _ = ‖u - R₀ • T.symm (↑θ : E3)‖ := by rw [map_sub, map_smul, T.symm_apply_apply]
      rw [hnorm_eq]
    simp_rw [hstep]
    exact integral_sphere_comp_linearIsometryEquiv T.symm
      (fun v : E3 => (R₀ / (4 * π)) * ((R₀ ^ 2 - ‖u‖ ^ 2) / ‖u - R₀ • v‖ ^ 3) * 1)
  -- Choose `r` with `‖y‖ < r < R₀`; `I` is constant on `sphere 0 r`, hence constant on `closedBall
  -- 0 r`
  let r : ℝ := (‖y‖ + R₀) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg y]
  have hr_lt : r < R₀ := by dsimp only [r]; linarith
  have hy_le : ‖y‖ ≤ r := by dsimp only [r]; linarith
  let z₀ : E3 := r • EuclideanSpace.single 0 1
  have hz₀_norm : ‖z₀‖ = r := by
    dsimp only [z₀]
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one]
  have hI_sph : ∀ z : E3, ‖z‖ = r → I z = I z₀ := fun z hz => by
    by_cases hzeq : z = z₀
    · rw [hzeq]
    · have hmap := householderIsometry_map_eq (hz.trans hz₀_norm.symm) hzeq
      rw [← hmap, hI_rot]
  have ⟨hI_c2, hI_harm⟩ := contDiffOn_poissonIntegral hR₀ (continuous_const (y := (1 : ℝ)))
  have hsub_ball : closedBall (0 : E3) r ⊆ Metric.ball (0 : E3) R₀ := fun u hu => by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hcl_ball : closure (Metric.ball (0 : E3) r) ⊆ closedBall (0 : E3) r :=
    closure_ball_subset_closedBall
  have hfr_ball : frontier (Metric.ball (0 : E3) r) ⊆ sphere (0 : E3) r :=
    frontier_ball_subset_sphere
  have hI_le : ∀ u ∈ closedBall (0 : E3) r, I u ≤ I z₀ := fun u hu => by
    have hmem : u ∈ closure (Metric.ball (0 : E3) r) := by
      rw [closure_ball (0 : E3) hr_pos.ne']; exact hu
    exact weak_max_principle_subharmonic Metric.isOpen_ball isBounded_ball
      (hI_c2.continuousOn.mono (hcl_ball.trans hsub_ball))
      (hI_c2.mono (Metric.ball_subset_closedBall.trans hsub_ball))
      (fun v hv => by rw [hI_harm v (hsub_ball (Metric.ball_subset_closedBall hv))])
      (fun v hv => le_of_eq (hI_sph v (mem_sphere_zero_iff_norm.mp (hfr_ball hv)))) u hmem
  have hI_ge : ∀ u ∈ closedBall (0 : E3) r, I z₀ ≤ I u := fun u hu => by
    have hmem : u ∈ closure (Metric.ball (0 : E3) r) := by
      rw [closure_ball (0 : E3) hr_pos.ne']; exact hu
    have hneg := weak_max_principle_subharmonic Metric.isOpen_ball isBounded_ball
      (hI_c2.continuousOn.neg.mono (hcl_ball.trans hsub_ball))
      (hI_c2.neg.mono (Metric.ball_subset_closedBall.trans hsub_ball))
      (fun v hv => by
        have hv' : v ∈ Metric.ball (0 : E3) R₀ := hsub_ball (Metric.ball_subset_closedBall hv)
        have hc2 : ContDiffAt ℝ 2 I v := hI_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hv')
        change 0 ≤ Δ (fun w => -I w) v
        have heq : (fun w => -I w) = fun w => (-1 : ℝ) * I w := by ext w; ring
        rw [heq, laplacian_const_mul_E3 (-1) hc2, hI_harm v hv', mul_zero])
      (fun v hv => by
        change -I v ≤ -I z₀
        have := hI_sph v (mem_sphere_zero_iff_norm.mp (hfr_ball hv))
        linarith) u hmem
    change -I u ≤ -I z₀ at hneg
    linarith
  have h0_mem : (0 : E3) ∈ closedBall (0 : E3) r := by
    rw [Metric.mem_closedBall, dist_self]; exact hr_pos.le
  have hy_mem : y ∈ closedBall (0 : E3) r := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hy_le
  have hIz0 : I z₀ = 1 := le_antisymm (by linarith [hI_ge 0 h0_mem, hI0])
    (by linarith [hI_le 0 h0_mem, hI0])
  exact le_antisymm (by linarith [hI_le y hy_mem, hIz0]) (by linarith [hI_ge y hy_mem, hIz0])

private lemma poissonIntegral_tendsto_bdry {R₀ : ℝ} (hR₀ : 0 < R₀)
    {f : sphere (0 : E3) 1 → ℝ} (hf : Continuous f) (θ₀ : sphere (0 : E3) 1) :
    Tendsto (fun y : E3 => ∫ θ : sphere (0 : E3) 1, poissonKernel R₀ y θ * f θ ∂σ₁)
      (𝓝[Metric.ball 0 R₀] (R₀ • (↑θ₀ : E3))) (𝓝 (f θ₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨Mf, hMf_nn, hMf⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : sphere (0 : E3) 1, |f θ| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (continuous_abs.comp hf).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun θ => le_trans (hM ⟨θ, mem_univ _, rfl⟩) (le_max_left _ _)⟩
  -- Pick `η > 0` so that `‖θ - θ₀‖ < η → |f θ - f θ₀| < ε / 2`
  obtain ⟨η, hη, hη_bd⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
  -- Pick `δ > 0` small enough that on `‖y - R₀ θ₀‖ < δ` and `‖θ - θ₀‖ ≥ η`,
  -- `‖y - R₀ θ‖ ≥ R₀ η / 2` and `R₀² - ‖y‖²` makes the tail `< ε / 2`.
  let K : ℝ := (2 * Mf + 1) * (R₀ / (4 * π)) * (2 * R₀ / (R₀ * η / 2) ^ 3) * (4 * π)
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := min (R₀ * η / 2) (ε / (4 * K))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun y hy_ball hy_dist => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hy_ball
  rw [dist_eq_norm] at hy_dist
  have hint_P : Integrable (fun θ : sphere (0 : E3) 1 => poissonKernel R₀ y θ) σ₁ := by
    have hv : Continuous (fun θ : sphere (0 : E3) 1 => y - R₀ • (↑θ : E3)) := by fun_prop
    exact (continuous_const.mul (continuous_const.div (hv.norm.pow 3)
      fun θ => pow_ne_zero 3 (norm_sub_R_theta_pos hR₀ hy_ball
        θ).ne')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_Pf : Integrable (fun θ : sphere (0 : E3) 1 => poissonKernel R₀ y θ * f θ) σ₁ := by
    have hv : Continuous (fun θ : sphere (0 : E3) 1 => y - R₀ • (↑θ : E3)) := by fun_prop
    exact ((continuous_const.mul (continuous_const.div (hv.norm.pow 3)
      fun θ => pow_ne_zero 3 (norm_sub_R_theta_pos hR₀ hy_ball θ).ne')).mul
        hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : (∫ θ : sphere (0 : E3) 1, poissonKernel R₀ y θ * f θ ∂σ₁) - f θ₀ =
      ∫ θ : sphere (0 : E3) 1, poissonKernel R₀ y θ * (f θ - f θ₀) ∂σ₁ := by
    have hf0 : f θ₀ = ∫ θ : sphere (0 : E3) 1, poissonKernel R₀ y θ * f θ₀ ∂σ₁ := by
      rw [integral_mul_const, integral_poissonKernel_eq_one hR₀ hy_ball, one_mul]
    conv_lhs => rw [hf0]
    rw [← integral_sub hint_Pf (hint_P.mul_const (f θ₀))]
    refine integral_congr_ae (Eventually.of_forall fun θ => by ring)
  rw [Real.dist_eq, hdiff]
  -- Pointwise bound: `|P(y, θ) * (f θ - f θ₀)| ≤ (ε / 2) * P(y, θ) + tail_const`
  have hR_sub : R₀ - ‖y‖ < δ := by
    have hθ₀ : ‖(↑θ₀ : E3)‖ = 1 := by simp
    have hRθ₀ : ‖R₀ • (↑θ₀ : E3)‖ = R₀ := by
      rw [norm_smul, Real.norm_of_nonneg hR₀.le, hθ₀, mul_one]
    have h1 := norm_sub_norm_le (R₀ • (↑θ₀ : E3)) y
    rw [norm_sub_rev, hRθ₀] at h1
    linarith
  have hRsq_sub : R₀ ^ 2 - ‖y‖ ^ 2 ≤ 2 * R₀ * δ := by
    have h1 : R₀ ^ 2 - ‖y‖ ^ 2 = (R₀ + ‖y‖) * (R₀ - ‖y‖) := by ring
    rw [h1]
    nlinarith [norm_nonneg y]
  have hpt : ∀ θ : sphere (0 : E3) 1,
      ‖poissonKernel R₀ y θ * (f θ - f θ₀)‖ ≤
      (ε / 2) * poissonKernel R₀ y θ +
      (2 * Mf + 1) * (R₀ / (4 * π)) * (2 * R₀ * δ / (R₀ * η / 2) ^ 3) := by
    intro θ
    have hPnn : 0 ≤ poissonKernel R₀ y θ := poissonKernel_nonneg hR₀ hy_ball θ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hPnn]
    by_cases hnear : dist θ θ₀ < η
    · have hf_near : |f θ - f θ₀| < ε / 2 := by simpa [Real.dist_eq] using hη_bd hnear
      have h1 : poissonKernel R₀ y θ * |f θ - f θ₀| ≤ (ε / 2) * poissonKernel R₀ y θ := by
        nlinarith
      have h2 : 0 ≤ (2 * Mf + 1) * (R₀ / (4 * π)) * (2 * R₀ * δ / (R₀ * η / 2) ^ 3) := by
        positivity
      linarith
    · push Not at hnear
      have hθ_dist : R₀ * η ≤ ‖R₀ • (↑θ : E3) - R₀ • (↑θ₀ : E3)‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR₀.le]
        have hdist_eq : dist θ θ₀ = ‖(↑θ : E3) - (↑θ₀ : E3)‖ := rfl
        rw [hdist_eq] at hnear
        exact mul_le_mul_of_nonneg_left hnear hR₀.le
      have hden : R₀ * η / 2 ≤ ‖y - R₀ • (↑θ : E3)‖ := by
        have htri : ‖R₀ • (↑θ : E3) - R₀ • (↑θ₀ : E3)‖ ≤
            ‖R₀ • (↑θ : E3) - y‖ + ‖y - R₀ • (↑θ₀ : E3)‖ := by
          have : R₀ • (↑θ : E3) - R₀ • (↑θ₀ : E3) =
              (R₀ • (↑θ : E3) - y) + (y - R₀ • (↑θ₀ : E3)) := by abel
          rw [this]; exact norm_add_le _ _
        rw [norm_sub_rev (R₀ • (↑θ : E3)) y] at htri
        have hδ_le : δ ≤ R₀ * η / 2 := min_le_left _ _
        linarith
      have hP_bd : poissonKernel R₀ y θ ≤
          (R₀ / (4 * π)) * (2 * R₀ * δ / (R₀ * η / 2) ^ 3) := by
        unfold poissonKernel
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div₀ (by positivity) hRsq_sub (by positivity)
          (pow_le_pow_left₀ (by positivity) hden 3)
      have hf_bd : |f θ - f θ₀| ≤ 2 * Mf + 1 := by
        calc |f θ - f θ₀| ≤ |f θ| + |f θ₀| := abs_sub _ _
          _ ≤ Mf + Mf := add_le_add (hMf θ) (hMf θ₀)
          _ ≤ 2 * Mf + 1 := by linarith
      have hprod : poissonKernel R₀ y θ * |f θ - f θ₀| ≤
          (2 * Mf + 1) * ((R₀ / (4 * π)) * (2 * R₀ * δ / (R₀ * η / 2) ^ 3)) := by
        calc poissonKernel R₀ y θ * |f θ - f θ₀|
            ≤ ((R₀ / (4 * π)) * (2 * R₀ * δ / (R₀ * η / 2) ^ 3)) * (2 * Mf + 1) :=
              mul_le_mul hP_bd hf_bd (abs_nonneg _) (by positivity)
          _ = _ := mul_comm _ _
      have h1 : 0 ≤ (ε / 2) * poissonKernel R₀ y θ := mul_nonneg (half_pos hε).le hPnn
      linarith [show (2 * Mf + 1) * (R₀ / (4 * π)) * (2 * R₀ * δ / (R₀ * η / 2) ^ 3) =
        (2 * Mf + 1) * ((R₀ / (4 * π)) * (2 * R₀ * δ / (R₀ * η / 2) ^ 3)) by ring]
  have hint_sub : Integrable (fun θ : sphere (0 : E3) 1 =>
      poissonKernel R₀ y θ * (f θ - f θ₀)) σ₁ :=
    (hint_Pf.sub (hint_P.mul_const (f θ₀))).congr
      (Eventually.of_forall fun θ => by dsimp only [Pi.sub_apply]; ring)
  have hdom : Integrable (fun θ : sphere (0 : E3) 1 =>
      (ε / 2) * poissonKernel R₀ y θ +
      (2 * Mf + 1) * (R₀ / (4 * π)) * (2 * R₀ * δ / (R₀ * η / 2) ^ 3)) σ₁ :=
    (hint_P.const_mul (ε / 2)).add (integrable_const _)
  have hnorm_le : |∫ θ : sphere (0 : E3) 1, poissonKernel R₀ y θ * (f θ - f θ₀) ∂σ₁| ≤
      ∫ θ : sphere (0 : E3) 1,
        ((ε / 2) * poissonKernel R₀ y θ +
          (2 * Mf + 1) * (R₀ / (4 * π)) * (2 * R₀ * δ / (R₀ * η / 2) ^ 3)) ∂σ₁ := by
    calc |∫ θ : sphere (0 : E3) 1, poissonKernel R₀ y θ * (f θ - f θ₀) ∂σ₁|
        = ‖∫ θ : sphere (0 : E3) 1, poissonKernel R₀ y θ * (f θ - f θ₀) ∂σ₁‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ : sphere (0 : E3) 1, ‖poissonKernel R₀ y θ * (f θ - f θ₀)‖ ∂σ₁ :=
          norm_integral_le_integral_norm _
      _ ≤ _ := integral_mono hint_sub.norm hdom hpt
  rw [integral_add (hint_P.const_mul (ε / 2)) (integrable_const _),
    integral_const_mul, integral_poissonKernel_eq_one hR₀ hy_ball, mul_one,
    integral_const, smul_eq_mul, toSphere_real_univ] at hnorm_le
  have htail : (4 * π) * ((2 * Mf + 1) * (R₀ / (4 * π)) * (2 * R₀ * δ / (R₀ * η / 2) ^ 3)) ≤
      ε / 4 := by
    have hK_eq : (4 * π) * ((2 * Mf + 1) * (R₀ / (4 * π)) * (2 * R₀ * δ / (R₀ * η / 2) ^ 3)) =
        K * δ := by dsimp only [K]; ring
    rw [hK_eq]
    have hδ_le : δ ≤ ε / (4 * K) := min_le_right _ _
    calc K * δ ≤ K * (ε / (4 * K)) := mul_le_mul_of_nonneg_left hδ_le hK_pos.le
      _ = ε / 4 := by field_simp [hK_pos.ne']
  linarith [hnorm_le, htail]

/-- 3D Kelvin transform preserves harmonicity: if `Δ f (‖y‖⁻² • y) = 0`, then
`Δ (fun z => ‖z‖⁻¹ * f (‖z‖⁻² • z)) y = 0`. -/
private lemma laplacian_kelvin_eq_zero {f : E3 → ℝ} {y : E3} (hy : y ≠ 0)
    (hf : ContDiffAt ℝ 2 f ((1 / ‖y‖ ^ 2) • y)) (hΔ : Δ f ((1 / ‖y‖ ^ 2) • y) = 0) :
    Δ (fun z : E3 => (1 / ‖z‖) * f ((1 / ‖z‖ ^ 2) • z)) y = 0 := by
  let ι : E3 → E3 := fun z => (1 / ‖z‖ ^ 2) • z
  have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hι_c2 : ContDiffAt ℝ 2 ι y := by
    have hr2 : ContDiffAt ℝ 2 (fun z : E3 => (1 : ℝ) / ‖z‖ ^ 2) y :=
      contDiffAt_const.div ((contDiffAt_id.norm ℝ hy).pow 2) (pow_ne_zero 2 hy_norm)
    exact hr2.smul contDiffAt_id
  have hfι_c2 : ContDiffAt ℝ 2 (f ∘ ι) y := by
    have hf' : ContDiffAt ℝ 2 f (ι y) := hf
    exact hf'.comp y hι_c2
  -- Jacobian of `ι` at any `z ≠ 0`: `(Dι z e_k)_m = δ_{km} / ‖z‖² - 2 z_k z_m / ‖z‖⁴`
  have hι_fd : ∀ z : E3, z ≠ 0 →
      HasFDerivAt ι (((1 : ℝ) / ‖z‖ ^ 2) • ContinuousLinearMap.id ℝ E3 +
        (((-2 : ℝ) / ‖z‖ ^ 4) • innerSL ℝ z).smulRight z) z := fun z hz => by
    have h1 : HasFDerivAt ι _ z := (hasFDerivAt_inv_norm_pow_E3 2 hz).smul (hasFDerivAt_id z)
    convert h1 using 1
  -- Apply `laplacian_div_norm_pow 1` to `f ∘ ι`
  have hkelvin_eq : (fun z : E3 => (1 / ‖z‖) * f ((1 / ‖z‖ ^ 2) • z)) =
      fun z : E3 => (f ∘ ι) z / ‖z‖ ^ 1 := by ext z; simp [ι, div_eq_mul_inv, mul_comm]
  rw [hkelvin_eq, laplacian_div_norm_pow 1 hy hfι_c2]
  -- Compute `∑ k, ∂_k (f ∘ ι) y * y_k = -(1 / ‖y‖²) * ∑ m, (∂_m f)(ι y) * y_m`
  have heuler_fι : ∑ k : Fin 3, fderiv ℝ (f ∘ ι) y (EuclideanSpace.single k 1) * y k =
      -(1 / ‖y‖ ^ 2) * ∑ m : Fin 3, fderiv ℝ f (ι y) (EuclideanSpace.single m 1) * y m := by
    have hf_d : HasFDerivAt f (fderiv ℝ f (ι y)) (ι y) :=
      (hf.differentiableAt (by decide)).hasFDerivAt
    have hcomp := hf_d.comp y (hι_fd y hy)
    have hterm : ∀ k : Fin 3,
        fderiv ℝ (f ∘ ι) y (EuclideanSpace.single k 1) * y k =
        (1 / ‖y‖ ^ 2) * fderiv ℝ f (ι y) (EuclideanSpace.single k 1) * y k -
        (2 / ‖y‖ ^ 4) * y k ^ 2 * fderiv ℝ f (ι y) y := fun k => by
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_single_E3, map_add, map_smul, smul_eq_mul]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    have hnorm_sq : ∑ k : Fin 3, y k ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
    have hfy : fderiv ℝ f (ι y) y = ∑ m : Fin 3,
      fderiv ℝ f (ι y) (EuclideanSpace.single m 1) * y m := by
      have hy_exp : y = ∑ m : Fin 3, y m • EuclideanSpace.single m (1 : ℝ) := by
        ext i; simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply]; fin_cases i <;> simp
      conv_lhs => arg 2; rw [hy_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [map_smul]; simp [smul_eq_mul]; ring
    have h1 : ∑ k : Fin 3, (1 / ‖y‖ ^ 2) * fderiv ℝ f (ι y) (EuclideanSpace.single k 1) * y k =
        (1 / ‖y‖ ^ 2) * ∑ m : Fin 3, fderiv ℝ f (ι y) (EuclideanSpace.single m 1) * y m := by
      simp only [mul_assoc, ← Finset.mul_sum]
    have h2 : ∑ k : Fin 3, (2 / ‖y‖ ^ 4) * y k ^ 2 * fderiv ℝ f (ι y) y =
        (2 / ‖y‖ ^ 4) * (∑ k : Fin 3, y k ^ 2) * fderiv ℝ f (ι y) y := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [h1, h2, hnorm_sq, hfy]
    generalize (∑ m : Fin 3, fderiv ℝ f (ι y) (EuclideanSpace.single m 1) * y m) = S
    field_simp [hy_norm]; ring
  -- Compute `Δ (f ∘ ι) y = (1 / ‖y‖⁴) * Δ f (ι y) - (2 / ‖y‖⁴) * ∑ m, (∂_m f)(ι y) * y_m`
  have hΔfι : Δ (f ∘ ι) y =
      (1 / ‖y‖ ^ 4) * Δ f (ι y) -
      (2 / ‖y‖ ^ 4) * ∑ m : Fin 3, fderiv ℝ f (ι y) (EuclideanSpace.single m 1) * y m := by
    rw [laplacian_eq_sum_fderiv_pderiv hfι_c2, laplacian_eq_sum_fderiv_pderiv hf]
    -- Express `∂_k (f ∘ ι) z = ∑ m, (∂_m f)(ι z) * (∂_k ι_m z)` near `y`
    let g : Fin 3 → E3 → ℝ := fun m u => fderiv ℝ f u (EuclideanSpace.single m 1)
    let J : Fin 3 → Fin 3 → E3 → ℝ := fun k m z =>
      (if k = m then 1 else 0) / ‖z‖ ^ 2 - 2 * z k * z m / ‖z‖ ^ 4
    have hfirst : ∀ k : Fin 3,
        (fun z : E3 => fderiv ℝ (f ∘ ι) z (EuclideanSpace.single k 1)) =ᶠ[𝓝 y]
        fun z : E3 => ∑ m : Fin 3, g m (ι z) * J k m z := fun k => by
      have hdiff_ev : ∀ᶠ u in 𝓝 (ι y), DifferentiableAt ℝ f u :=
        (hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun u hu =>
          hu.differentiableAt (by decide)
      have hne_ev : ∀ᶠ z in 𝓝 y, z ≠ 0 := isOpen_ne.mem_nhds hy
      filter_upwards [hne_ev, hι_c2.continuousAt.eventually hdiff_ev] with z hz hfz
      have hcomp := hfz.hasFDerivAt.comp z (hι_fd z hz)
      rw [hcomp.fderiv]
      let ek : E3 := EuclideanSpace.single k 1
      have hvec : (((1 : ℝ) / ‖z‖ ^ 2) • ContinuousLinearMap.id ℝ E3 +
          (((-2 : ℝ) / ‖z‖ ^ 4) • innerSL ℝ z).smulRight z) ek =
          ∑ m : Fin 3, J k m z • EuclideanSpace.single m (1 : ℝ) := by
        ext m
        simp only [Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ek, inner_single_E3,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, J]
        fin_cases m <;> fin_cases k <;> simp <;> ring
      simp only [ContinuousLinearMap.comp_apply]
      rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [map_smul]; simp [smul_eq_mul]; ring
    -- Differentiate `∑ m, g m (ι z) * J k m z` at `y` along `e_k`
    have hg_diff : ∀ m : Fin 3, DifferentiableAt ℝ (g m) (ι y) := fun m => by
      let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single m 1)
      have hf' : ContDiffAt ℝ 2 f (ι y) := hf
      exact ev.differentiableAt.comp (ι y)
        ((hf'.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    have hJ_fd : ∀ k m : Fin 3,
        fderiv ℝ (J k m) y (EuclideanSpace.single k 1) =
        -2 * (if k = m then 1 else 0) * y k / ‖y‖ ^ 4 -
        2 * (y m + (if k = m then y k else 0)) / ‖y‖ ^ 4 +
        8 * y k ^ 2 * y m / ‖y‖ ^ 6 := fun k m => by
      have hr2 := (hasFDerivAt_inv_norm_pow_E3 2 hy).const_mul (if k = m then (1 : ℝ) else 0)
      have hzk := (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)
      have hzm := (EuclideanSpace.proj m : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)
      have hr4 := hasFDerivAt_inv_norm_pow_E3 4 hy
      have h2 := ((hzk.mul hzm).mul hr4).const_mul (2 : ℝ)
      have hsub' : HasFDerivAt (fun z : E3 => (if k = m then (1 : ℝ) else 0) * (1 / ‖z‖ ^ 2) -
          2 * (z k * z m * (1 / ‖z‖ ^ 4))) _ y := hr2.sub h2
      have heq : (fun z : E3 => (if k = m then (1 : ℝ) else 0) * (1 / ‖z‖ ^ 2) -
          2 * (z k * z m * (1 / ‖z‖ ^ 4))) = J k m := by ext z; simp only [J]; ring
      rw [heq] at hsub'
      have hval := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) hsub'.fderiv
      simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply, inner_single_E3,
        EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply,
        smul_eq_mul, Pi.mul_apply, Nat.cast_ofNat] at hval
      rw [hval]
      by_cases hkm : k = m
      · subst hkm; simp only [↓reduceIte]; ring
      · simp only [hkm, Ne.symm hkm, ↓reduceIte]; ring
    have hterm_k : ∀ k : Fin 3,
        fderiv ℝ (fun z : E3 => fderiv ℝ (f ∘ ι) z (EuclideanSpace.single k 1)) y
          (EuclideanSpace.single k 1) =
        ∑ m : Fin 3, (∑ n : Fin 3, fderiv ℝ (g m) (ι y) (EuclideanSpace.single n 1) *
          J k n y * J k m y) +
        ∑ m : Fin 3, g m (ι y) * fderiv ℝ (J k m) y (EuclideanSpace.single k 1) := fun k => by
      rw [(hfirst k).fderiv_eq, ← Finset.sum_add_distrib]
      have hterm_m : ∀ m : Fin 3,
          HasFDerivAt (fun z : E3 => g m (ι z) * J k m z) _ y := fun m => by
        have hgm : DifferentiableAt ℝ (fun z => g m (ι z)) y :=
          (hg_diff m).comp y (hι_fd y hy).differentiableAt
        have hJm : DifferentiableAt ℝ (J k m) y := by
          have hr2 := (hasFDerivAt_inv_norm_pow_E3 2 hy).const_mul (if k = m then (1 : ℝ) else 0)
          have hzk := (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)
          have hzm := (EuclideanSpace.proj m : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)
          have h2 := ((hzk.mul hzm).mul (hasFDerivAt_inv_norm_pow_E3 4 hy)).const_mul (2 : ℝ)
          have heq : (fun z : E3 => (if k = m then (1 : ℝ) else 0) * (1 / ‖z‖ ^ 2) -
              2 * (z k * z m * (1 / ‖z‖ ^ 4))) = J k m := by ext z; simp only [J]; ring
          rw [← heq]; exact (hr2.sub h2).differentiableAt
        exact hgm.hasFDerivAt.mul hJm.hasFDerivAt
      have hsum_fd : HasFDerivAt (fun z : E3 => ∑ m : Fin 3, g m (ι z) * J k m z)
          (∑ m : Fin 3, fderiv ℝ (fun z => g m (ι z) * J k m z) y) y := by
        simp_rw [Fin.sum_univ_three]
        exact (((hterm_m 0).differentiableAt.hasFDerivAt.add
          (hterm_m 1).differentiableAt.hasFDerivAt).add (hterm_m 2).differentiableAt.hasFDerivAt)
      rw [hsum_fd.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hgm_d : DifferentiableAt ℝ (fun z => g m (ι z)) y :=
        (hg_diff m).comp y (hι_fd y hy).differentiableAt
      have hJm_d : DifferentiableAt ℝ (J k m) y := by
        have hr2 := (hasFDerivAt_inv_norm_pow_E3 2 hy).const_mul (if k = m then (1 : ℝ) else 0)
        have hzk := (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)
        have hzm := (EuclideanSpace.proj m : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)
        have h2 := ((hzk.mul hzm).mul (hasFDerivAt_inv_norm_pow_E3 4 hy)).const_mul (2 : ℝ)
        have heq : (fun z : E3 => (if k = m then (1 : ℝ) else 0) * (1 / ‖z‖ ^ 2) -
            2 * (z k * z m * (1 / ‖z‖ ^ 4))) = J k m := by ext z; simp only [J]; ring
        rw [← heq]; exact (hr2.sub h2).differentiableAt
      have hprod_m : HasFDerivAt (fun z : E3 => g m (ι z) * J k m z) _ y :=
        hgm_d.hasFDerivAt.mul hJm_d.hasFDerivAt
      rw [hprod_m.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hchain : fderiv ℝ (fun z => g m (ι z)) y (EuclideanSpace.single k 1) =
          ∑ n : Fin 3, fderiv ℝ (g m) (ι y) (EuclideanSpace.single n 1) * J k n y := by
        have hcomp := (hg_diff m).hasFDerivAt.comp y (hι_fd y hy)
        change fderiv ℝ (g m ∘ ι) y (EuclideanSpace.single k 1) = _
        rw [hcomp.fderiv]
        have hvec : (((1 : ℝ) / ‖y‖ ^ 2) • ContinuousLinearMap.id ℝ E3 +
            (((-2 : ℝ) / ‖y‖ ^ 4) • innerSL ℝ y).smulRight y) (EuclideanSpace.single k 1) =
            ∑ n : Fin 3, J k n y • EuclideanSpace.single n (1 : ℝ) := by
          ext n
          simp only [Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_single_E3,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
              PiLp.single_apply, J]
          fin_cases n <;> fin_cases k <;> simp <;> ring
        simp only [ContinuousLinearMap.comp_apply]
        rw [hvec, map_sum]
        refine Finset.sum_congr rfl fun n _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hchain, add_comm, mul_comm (J k m y), Finset.sum_mul]
    simp_rw [hterm_k]
    rw [Finset.sum_add_distrib]
    have hnorm_sq : ∑ k : Fin 3, y k ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
    -- Orthogonality of `J`: `∑ k, J k n y * J k m y = (if n = m then 1 / ‖y‖⁴ else 0)`
    have hJ_orth : ∀ n m : Fin 3, ∑ k : Fin 3, J k n y * J k m y =
        if n = m then 1 / ‖y‖ ^ 4 else 0 := fun n m => by
      have hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = ‖y‖ ^ 2 := by
        simpa [Fin.sum_univ_three] using hnorm_sq
      have h2 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := hsq.symm
      have h4 : ‖y‖ ^ 4 = (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 2 := by rw [← h2]; ring
      have h6 : ‖y‖ ^ 6 = (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 3 := by rw [← h2]; ring
      have h8 : ‖y‖ ^ 8 = (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 4 := by rw [← h2]; ring
      fin_cases n <;> fin_cases m <;>
      · simp [Fin.sum_univ_three, J]
        field_simp [hy_norm]
        try rw [h8]
        try rw [h4]
        rw [h2]
        ring
    -- Divergence of `J`: `∑ k, ∂_k (J k m) y = -2 * y m / ‖y‖⁴`
    have hJ_div : ∀ m : Fin 3, ∑ k : Fin 3, fderiv ℝ (J k m) y (EuclideanSpace.single k 1) =
        -2 * y m / ‖y‖ ^ 4 := fun m => by
      simp_rw [hJ_fd]
      have hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = ‖y‖ ^ 2 := by
        simpa [Fin.sum_univ_three] using hnorm_sq
      have h2 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := hsq.symm
      have h4 : ‖y‖ ^ 4 = (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 2 := by rw [← h2]; ring
      have h6 : ‖y‖ ^ 6 = (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 3 := by rw [← h2]; ring
      fin_cases m <;>
      · simp [Fin.sum_univ_three]
        field_simp [hy_norm]
        rw [h2]
        ring
    have hpart1 : ∑ k : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
        fderiv ℝ (g m) (ι y) (EuclideanSpace.single n 1) * J k n y * J k m y =
        (1 / ‖y‖ ^ 4) * ∑ m : Fin 3, fderiv ℝ (g m) (ι y) (EuclideanSpace.single m 1) := by
      rw [Finset.sum_comm]
      have h1 : ∀ m : Fin 3, ∑ k : Fin 3, ∑ n : Fin 3,
          fderiv ℝ (g m) (ι y) (EuclideanSpace.single n 1) * J k n y * J k m y =
          (1 / ‖y‖ ^ 4) * fderiv ℝ (g m) (ι y) (EuclideanSpace.single m 1) := fun m => by
        rw [Finset.sum_comm]
        have hinner : ∀ n : Fin 3, ∑ k : Fin 3,
            fderiv ℝ (g m) (ι y) (EuclideanSpace.single n 1) * J k n y * J k m y =
            fderiv ℝ (g m) (ι y) (EuclideanSpace.single n 1) *
              (if n = m then 1 / ‖y‖ ^ 4 else 0) := fun n => by
          rw [← hJ_orth n m, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hinner]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      simp_rw [h1, ← Finset.mul_sum]
    have hpart2 : ∑ k : Fin 3, ∑ m : Fin 3,
        g m (ι y) * fderiv ℝ (J k m) y (EuclideanSpace.single k 1) =
        -(2 / ‖y‖ ^ 4) * ∑ m : Fin 3, g m (ι y) * y m := by
      rw [Finset.sum_comm]
      have h1 : ∀ m : Fin 3, ∑ k : Fin 3,
          g m (ι y) * fderiv ℝ (J k m) y (EuclideanSpace.single k 1) =
          -(2 / ‖y‖ ^ 4) * (g m (ι y) * y m) := fun m => by
        rw [← Finset.mul_sum, hJ_div m]; ring
      simp_rw [h1, ← Finset.mul_sum]
    rw [hpart1, hpart2]; ring
  rw [hΔfι, hΔ, heuler_fι]
  field_simp [hy_norm]; ring

private lemma q_kelvin_poisson_decay {η a : ℝ} (hη : 0 < η) (ha : 0 < a)
    {w : E3 → E3} {q : E3 → ℝ}
    (hw_c : ContDiffOn ℝ ∞ w {x : E3 | a ≤ ‖x‖})
    (hq_c : ContDiffOn ℝ ∞ q {x : E3 | a ≤ ‖x‖})
    (hstokes : ∀ x : E3, a < ‖x‖ →
      η • Δ w x = gradient q x ∧ ∑ i : Fin 3, fderiv ℝ w x (EuclideanSpace.single i 1) i = 0)
    (hq_inf : Tendsto q (cocompact E3) (𝓝 0)) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ x : E3, 4 * a ≤ ‖x‖ →
      |q x| ≤ C₁ / ‖x‖ ^ 2 ∧ ‖gradient q x‖ ≤ C₂ / ‖x‖ ^ 3 := by
  let Ω : Set E3 := {x : E3 | a < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hw_Ω : ContDiffOn ℝ ∞ w Ω := hw_c.mono fun x (hx : a < ‖x‖) => le_of_lt hx
  have hq_Ω : ContDiffOn ℝ ∞ q Ω := hq_c.mono fun x (hx : a < ‖x‖) => le_of_lt hx
  have hq_harm : ∀ x : E3, a < ‖x‖ → Δ q x = 0 := fun x hx =>
    laplacian_q_eq_zero hη hw_Ω hq_Ω hstokes hx
  obtain ⟨C₀, hC₀_nn, hq_inv⟩ := q_decay_inv_r ha hq_c.continuousOn
    (hq_Ω.of_le (by decide)) hq_harm hq_inf
  -- Kelvin transform on `0 < ‖y‖ ≤ R₀ := 1 / (2 * a)`
  let R₀ : ℝ := 1 / (2 * a)
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  let qstar : E3 → ℝ := fun y => (1 / ‖y‖) * q ((1 / ‖y‖ ^ 2) • y)
  have hinv_norm : ∀ y : E3, y ≠ 0 → ‖(1 / ‖y‖ ^ 2) • y‖ = 1 / ‖y‖ := fun y hy => by
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ‖y‖ ^ 2)]
    field_simp [hyn.ne']
  have hqstar_bd : ∀ y : E3, y ≠ 0 → ‖y‖ ≤ R₀ → |qstar y| ≤ C₀ := fun y hy hle => by
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hge : a ≤ ‖(1 / ‖y‖ ^ 2) • y‖ := by
      rw [hinv_norm y hy, le_div_iff₀ hyn]
      have : ‖y‖ ≤ 1 / (2 * a) := hle
      rw [le_div_iff₀ (by positivity : 0 < 2 * a)] at this
      linarith
    have hbd := hq_inv _ hge
    rw [hinv_norm y hy] at hbd
    dsimp only [qstar]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ‖y‖)]
    calc 1 / ‖y‖ * |q ((1 / ‖y‖ ^ 2) • y)| ≤ 1 / ‖y‖ * (C₀ / (1 / ‖y‖)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C₀ := by field_simp [hyn.ne']
  let f : sphere (0 : E3) 1 → ℝ := fun θ => qstar (R₀ • (↑θ : E3))
  have hf_cont : Continuous f := by
    have hmap : Continuous (fun θ : sphere (0 : E3) 1 => (1 / R₀) • (↑θ : E3)) := by fun_prop
    have hf_eq : f = fun θ : sphere (0 : E3) 1 => (1 / R₀) * q ((1 / R₀) • (↑θ : E3)) := by
      ext θ
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hnr : ‖R₀ • (↑θ : E3)‖ = R₀ := by
        rw [norm_smul, Real.norm_of_nonneg hR₀.le, hθ, mul_one]
      simp only [f, qstar, hnr, smul_smul]
      congr 2; field_simp [hR₀.ne']
    rw [hf_eq]
    refine continuous_const.mul (hq_c.continuousOn.comp_continuous hmap fun θ => ?_)
    have hθ : ‖(↑θ : E3)‖ = 1 := by simp
    change a ≤ ‖(1 / R₀) • (↑θ : E3)‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / R₀), hθ, mul_one]
    dsimp only [R₀]; field_simp [ha.ne']; linarith
  -- Poisson integral `h` on `ball 0 R₀`
  let h : E3 → ℝ := fun y => ∫ θ : sphere (0 : E3) 1, poissonKernel R₀ y θ * f θ ∂σ₁
  have ⟨hh_c2, hh_harm⟩ := contDiffOn_poissonIntegral hR₀ hf_cont
  have hh_bd : ∀ y ∈ Metric.ball (0 : E3) R₀, |h y| ≤ C₀ := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hle : ∀ θ : sphere (0 : E3) 1, ‖poissonKernel R₀ y θ * f θ‖ ≤ C₀ * poissonKernel R₀ y θ :=
      fun θ => by
        have hPnn := poissonKernel_nonneg hR₀ hy θ
        have hθ : ‖(↑θ : E3)‖ = 1 := by simp
        have hnr : ‖R₀ • (↑θ : E3)‖ = R₀ := by
          rw [norm_smul, Real.norm_of_nonneg hR₀.le, hθ, mul_one]
        have hne : R₀ • (↑θ : E3) ≠ 0 := by intro h0; rw [h0, norm_zero] at hnr; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hPnn, mul_comm]
        exact mul_le_mul_of_nonneg_right (hqstar_bd _ hne hnr.le) hPnn
    have hint_P : Integrable (fun θ : sphere (0 : E3) 1 => poissonKernel R₀ y θ) σ₁ := by
      have hv : Continuous (fun θ : sphere (0 : E3) 1 => y - R₀ • (↑θ : E3)) := by fun_prop
      exact (continuous_const.mul (continuous_const.div (hv.norm.pow 3)
        fun θ => pow_ne_zero 3 (norm_sub_R_theta_pos hR₀ hy θ).ne')).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hint_Pf : Integrable (fun θ : sphere (0 : E3) 1 => poissonKernel R₀ y θ * f θ) σ₁ := by
      have hv : Continuous (fun θ : sphere (0 : E3) 1 => y - R₀ • (↑θ : E3)) := by fun_prop
      exact ((continuous_const.mul (continuous_const.div (hv.norm.pow 3)
        fun θ => pow_ne_zero 3 (norm_sub_R_theta_pos hR₀ hy θ).ne')).mul
          hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc |h y| = ‖h y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ : sphere (0 : E3) 1, ‖poissonKernel R₀ y θ * f θ‖ ∂σ₁ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ θ : sphere (0 : E3) 1, C₀ * poissonKernel R₀ y θ ∂σ₁ :=
          integral_mono hint_Pf.norm (hint_P.const_mul C₀) hle
      _ = C₀ := by rw [integral_const_mul, integral_poissonKernel_eq_one hR₀ hy, mul_one]
  -- Prove `qstar y = h y` for all `0 < ‖y‖ < R₀` by `weak_max_principle_subharmonic` on `{ε < ‖z‖ <
  -- R₀}`
  have hqstar_eq_h : ∀ y : E3, 0 < ‖y‖ → ‖y‖ < R₀ → qstar y = h y := by
    intro y hy_pos hy_lt
    let hExt : E3 → ℝ := fun z => if ‖z‖ < R₀ then h z else qstar z
    have hExt_cont : ∀ ε : ℝ, 0 < ε → ε < R₀ →
        ContinuousOn hExt {z : E3 | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R₀} := by
      intro ε hε hεR z hz
      by_cases hz_lt : ‖z‖ < R₀
      · have hopen : IsOpen (Metric.ball (0 : E3) R₀) := Metric.isOpen_ball
        have hz_mem : z ∈ Metric.ball (0 : E3) R₀ := by simpa [Metric.mem_ball, dist_zero_right]
        have hev : hExt =ᶠ[𝓝 z] h :=
          Filter.eventually_of_mem (hopen.mem_nhds hz_mem) fun u hu => by
            have hu' : ‖u‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hu
            simp [hExt, hu']
        exact ((hh_c2.continuousOn.continuousAt (hopen.mem_nhds hz_mem)).congr
          hev.symm).continuousWithinAt
      · have hz_eq : ‖z‖ = R₀ := le_antisymm hz.2 (not_lt.mp hz_lt)
        let θ₀ : sphere (0 : E3) 1 := ⟨(1 / R₀) • z, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / R₀),
            hz_eq]; field_simp [hR₀.ne']⟩
        have hz_rep : z = R₀ • (↑θ₀ : E3) := by
          dsimp only [θ₀]; rw [smul_smul, mul_one_div_cancel hR₀.ne', one_smul]
        have hval : hExt z = f θ₀ := by
          simp only [hExt, not_lt.mpr hz_eq.ge, ↓reduceIte, f, ← hz_rep]
        rw [ContinuousWithinAt, hval, Metric.tendsto_nhdsWithin_nhds]
        intro δ hδ
        have ht1 :=
          Metric.tendsto_nhdsWithin_nhds.mp (poissonIntegral_tendsto_bdry hR₀ hf_cont θ₀) δ hδ
        obtain ⟨r₁, hr₁, hr₁_bd⟩ := ht1
        have hqstar_cont_z : ContinuousAt qstar z := by
          have hzne : z ≠ 0 := norm_pos_iff.mp (by rw [hz_eq]; exact hR₀)
          have hιz : ‖(1 / ‖z‖ ^ 2) • z‖ = 2 * a := by
            rw [hinv_norm z hzne, hz_eq]; dsimp only [R₀]; field_simp [ha.ne']
          have hιz_Ω : (1 / ‖z‖ ^ 2) • z ∈ Ω := by change a < _; rw [hιz]; linarith
          have hq_at : ContinuousAt q ((fun u : E3 => (1 / ‖u‖ ^ 2) • u) z) :=
            hq_Ω.continuousOn.continuousAt (hΩ_open.mem_nhds hιz_Ω)
          have hr1_at : ContinuousAt (fun u : E3 => (1 : ℝ) / ‖u‖) z :=
            continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hzne)
          have hι_at : ContinuousAt (fun u : E3 => (1 / ‖u‖ ^ 2) • u) z :=
            (continuousAt_const.div (continuous_norm.pow 2).continuousAt
              (pow_ne_zero 2 (norm_ne_zero_iff.mpr hzne))).smul continuousAt_id
          have hqι_at : ContinuousAt (fun u : E3 => q ((1 / ‖u‖ ^ 2) • u)) z :=
            ContinuousAt.comp (f := fun u : E3 => (1 / ‖u‖ ^ 2) • u) (g := q) hq_at hι_at
          exact hr1_at.mul hqι_at
        obtain ⟨r₂, hr₂, hr₂_bd⟩ := Metric.continuousAt_iff.mp hqstar_cont_z δ hδ
        refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun u hu hdist => ?_⟩
        by_cases hu_lt : ‖u‖ < R₀
        · have hu_ball : u ∈ Metric.ball (0 : E3) R₀ := by simpa [Metric.mem_ball, dist_zero_right]
          have h1 : dist u (R₀ • (↑θ₀ : E3)) < r₁ := by
            rw [← hz_rep]; exact lt_of_lt_of_le hdist (min_le_left _ _)
          simpa [hExt, hu_lt] using hr₁_bd hu_ball h1
        · have h2 : dist u z < r₂ := lt_of_lt_of_le hdist (min_le_right _ _)
          simpa [hExt, hu_lt, f, ← hz_rep] using hr₂_bd h2
    have hstep : ∀ ε : ℝ, 0 < ε → ε < ‖y‖ → |qstar y - h y| ≤ 2 * C₀ * ε / ‖y‖ := by
      intro ε hε hεy
      let V : Set E3 := {z : E3 | ε < ‖z‖ ∧ ‖z‖ < R₀}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hV_bdd : Bornology.IsBounded V :=
        (isBounded_ball (x := (0 : E3)) (r := R₀)).subset fun z hz => by
          simpa [Metric.mem_ball, dist_zero_right] using hz.2
      have hcl_sub : closure V ⊆ {z : E3 | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R₀} :=
        closure_minimal (fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
      have hfr_sub : frontier V ⊆ {z : E3 | ‖z‖ = ε ∨ ‖z‖ = R₀} := by
        intro z hz
        have hcl := hcl_sub hz.1
        have hnotV : z ∉ V := by have hz2 := hz.2; rwa [hV_open.interior_eq] at hz2
        by_contra hne
        change ¬ (‖z‖ = ε ∨ ‖z‖ = R₀) at hne
        rw [not_or] at hne
        exact hnotV ⟨lt_of_le_of_ne hcl.1 (Ne.symm hne.1), lt_of_le_of_ne hcl.2 hne.2⟩
      have hqstar_c2 : ContDiffOn ℝ 2 qstar V := fun z hz => by
        have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans hε hz.1)
        have hιz_Ω : (1 / ‖z‖ ^ 2) • z ∈ Ω := by
          change a < ‖(1 / ‖z‖ ^ 2) • z‖
          rw [hinv_norm z hzne, lt_div_iff₀ (lt_trans hε hz.1)]
          have hz_lt : ‖z‖ < 1 / (2 * a) := hz.2
          rw [lt_div_iff₀ (by positivity : 0 < 2 * a)] at hz_lt; linarith
        have hr1 : ContDiffAt ℝ 2 (fun u : E3 => (1 : ℝ) / ‖u‖) z :=
          contDiffAt_const.div (contDiffAt_id.norm ℝ hzne) (norm_ne_zero_iff.mpr hzne)
        have hι : ContDiffAt ℝ 2 (fun u : E3 => (1 / ‖u‖ ^ 2) • u) z :=
          (contDiffAt_const.div ((contDiffAt_id.norm ℝ hzne).pow 2)
            (pow_ne_zero 2 (norm_ne_zero_iff.mpr hzne))).smul contDiffAt_id
        have hq_at : ContDiffAt ℝ 2 q ((fun u : E3 => (1 / ‖u‖ ^ 2) • u) z) :=
          (hq_Ω.contDiffAt (hΩ_open.mem_nhds hιz_Ω)).of_le (by decide)
        have hqι : ContDiffAt ℝ 2 (fun u : E3 => q ((1 / ‖u‖ ^ 2) • u)) z :=
          ContDiffAt.comp (f := fun u : E3 => (1 / ‖u‖ ^ 2) • u) (g := q) z hq_at hι
        exact (hr1.mul hqι).contDiffWithinAt
      have hqstar_cont_cl : ContinuousOn qstar (closure V) := fun z hz => by
        have hcl := hcl_sub hz
        have hzne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε hcl.1)
        have hιz_Ω : (1 / ‖z‖ ^ 2) • z ∈ Ω := by
          change a < ‖(1 / ‖z‖ ^ 2) • z‖
          rw [hinv_norm z hzne, lt_div_iff₀ (lt_of_lt_of_le hε hcl.1)]
          have hz_le : ‖z‖ ≤ 1 / (2 * a) := hcl.2
          rw [le_div_iff₀ (by positivity : 0 < 2 * a)] at hz_le; linarith
        have hr1 : ContinuousAt (fun u : E3 => (1 : ℝ) / ‖u‖) z :=
          continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hzne)
        have hι : ContinuousAt (fun u : E3 => (1 / ‖u‖ ^ 2) • u) z :=
          (continuousAt_const.div (continuous_norm.pow 2).continuousAt
            (pow_ne_zero 2 (norm_ne_zero_iff.mpr hzne))).smul continuousAt_id
        have hq_at : ContinuousAt q ((fun u : E3 => (1 / ‖u‖ ^ 2) • u) z) :=
          hq_Ω.continuousOn.continuousAt (hΩ_open.mem_nhds hιz_Ω)
        have hqι : ContinuousAt (fun u : E3 => q ((1 / ‖u‖ ^ 2) • u)) z :=
          ContinuousAt.comp (f := fun u : E3 => (1 / ‖u‖ ^ 2) • u) (g := q) hq_at hι
        exact (hr1.mul hqι).continuousWithinAt
      have hinv_c2 : ContDiffOn ℝ 2 (fun z : E3 => (1 : ℝ) / ‖z‖) V := fun z hz =>
        (contDiffAt_const.div (contDiffAt_id.norm ℝ (norm_pos_iff.mp (lt_trans hε hz.1)))
          (ne_of_gt (lt_trans hε hz.1))).contDiffWithinAt
      have hinv_cont : ContinuousOn (fun z : E3 => (1 : ℝ) / ‖z‖) (closure V) :=
        continuousOn_const.div continuous_norm.continuousOn fun z hz =>
          ne_of_gt (lt_of_lt_of_le hε (hcl_sub hz).1)
      have hsign : ∀ s : ℝ, |s| = 1 → s * (qstar y - h y) - 2 * C₀ * ε * (1 / ‖y‖) ≤ 0 := by
        intro s hs
        let u : E3 → ℝ := fun z => s * (qstar z - hExt z) - 2 * C₀ * ε * (1 / ‖z‖)
        have hu_cont : ContinuousOn u (closure V) :=
          (continuousOn_const.mul (hqstar_cont_cl.sub
            ((hExt_cont ε hε (lt_trans hεy hy_lt)).mono hcl_sub))).sub
            (continuousOn_const.mul hinv_cont)
        have hu_c2 : ContDiffOn ℝ 2 u V := fun z hz => by
          have hz_ball : z ∈ Metric.ball (0 : E3) R₀ :=
            by simpa [Metric.mem_ball, dist_zero_right] using hz.2
          have hev : u =ᶠ[𝓝 z] fun w => s * (qstar w - h w) - 2 * C₀ * ε * (1 / ‖w‖) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw
            have hw' : ‖w‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hw
            simp [u, hExt, hw']
          have hc2_rhs : ContDiffAt ℝ 2 (fun w => s * (qstar w - h w) - 2 * C₀ * ε * (1 / ‖w‖)) z :=
            (contDiffAt_const.mul ((hqstar_c2.contDiffAt (hV_open.mem_nhds hz)).sub
              (hh_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hz_ball)))).sub
              (contDiffAt_const.mul (hinv_c2.contDiffAt (hV_open.mem_nhds hz)))
          exact (hc2_rhs.congr_of_eventuallyEq hev).contDiffWithinAt
        have hu_sub : ∀ z ∈ V, 0 ≤ Δ u z := fun z hz => by
          have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans hε hz.1)
          have hz_ball : z ∈ Metric.ball (0 : E3) R₀ :=
            by simpa [Metric.mem_ball, dist_zero_right] using hz.2
          have hιz_Ω : (1 / ‖z‖ ^ 2) • z ∈ Ω := by
            change a < ‖(1 / ‖z‖ ^ 2) • z‖
            rw [hinv_norm z hzne, lt_div_iff₀ (lt_trans hε hz.1)]
            have hz_lt : ‖z‖ < 1 / (2 * a) := hz.2
            rw [lt_div_iff₀ (by positivity : 0 < 2 * a)] at hz_lt; linarith
          have hev : u =ᶠ[𝓝 z] fun w =>
              s * (qstar w + (-1 : ℝ) * h w) + (-(2 * C₀ * ε)) * (1 / ‖w‖) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw
            have hw' : ‖w‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hw
            simp only [u, hExt, hw', ↓reduceIte]; ring
          have hqstar_at : ContDiffAt ℝ 2 qstar z := hqstar_c2.contDiffAt (hV_open.mem_nhds hz)
          have hh_at : ContDiffAt ℝ 2 h z := hh_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hz_ball)
          have hinv_at : ContDiffAt ℝ 2 (fun w : E3 => (1 : ℝ) / ‖w‖) z :=
            hinv_c2.contDiffAt (hV_open.mem_nhds hz)
          rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
            laplacian_add_E3 (contDiffAt_const.mul (hqstar_at.add (contDiffAt_const.mul hh_at)))
              (contDiffAt_const.mul hinv_at),
            laplacian_const_mul_E3 s (hqstar_at.add (contDiffAt_const.mul hh_at)),
            laplacian_add_E3 hqstar_at (contDiffAt_const.mul hh_at),
            laplacian_const_mul_E3 (-1) hh_at,
            laplacian_const_mul_E3 (-(2 * C₀ * ε)) hinv_at,
            laplacian_kelvin_eq_zero hzne
              ((hq_Ω.contDiffAt (hΩ_open.mem_nhds hιz_Ω)).of_le (by decide))
              (hq_harm _ hιz_Ω),
            hh_harm z hz_ball, laplacian_inv_norm_E3 hzne]
          norm_num
        have hu_fr : ∀ z ∈ frontier V, u z ≤ 0 := fun z hz => by
          rcases hfr_sub hz with hzε | hzR
          · have hzne : z ≠ 0 := norm_pos_iff.mp (by rw [hzε]; exact hε)
            have hz_lt : ‖z‖ < R₀ := by rw [hzε]; exact lt_trans hεy hy_lt
            have hz_ball : z ∈ Metric.ball (0 : E3) R₀ :=
              by simpa [Metric.mem_ball, dist_zero_right]
            have h1 : |qstar z - hExt z| ≤ 2 * C₀ := by
              simp only [hExt, hz_lt, ↓reduceIte]
              calc |qstar z - h z| ≤ |qstar z| + |h z| := abs_sub _ _
                _ ≤ C₀ + C₀ := add_le_add (hqstar_bd z hzne hz_lt.le) (hh_bd z hz_ball)
                _ = 2 * C₀ := by ring
            have h2 : s * (qstar z - hExt z) ≤ 2 * C₀ := by
              have := le_abs_self (s * (qstar z - hExt z))
              rw [abs_mul, hs, one_mul] at this
              exact le_trans this h1
            dsimp only [u]
            rw [hzε, show 2 * C₀ * ε * (1 / ε) = 2 * C₀ by field_simp [hε.ne']]
            linarith
          · have hnotlt : ¬ ‖z‖ < R₀ := by rw [hzR]; exact lt_irrefl _
            dsimp only [u, hExt]
            simp only [hnotlt, ↓reduceIte, sub_self, mul_zero, zero_sub]
            have hnn : 0 ≤ 2 * C₀ * ε * (1 / ‖z‖) := by positivity
            linarith
        have hres := weak_max_principle_subharmonic hV_open hV_bdd hu_cont hu_c2 hu_sub hu_fr y
          (subset_closure ⟨hεy, hy_lt⟩)
        simpa [u, hExt, hy_lt] using hres
      have hpos := hsign 1 (by norm_num)
      have hneg := hsign (-1) (by norm_num)
      rw [abs_le]
      constructor <;> linarith [show 2 * C₀ * ε * (1 / ‖y‖) = 2 * C₀ * ε / ‖y‖ by ring]
    have hzero : |qstar y - h y| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      by_contra hpos
      push Not at hpos
      let ε : ℝ := min (‖y‖ / 2) (|qstar y - h y| * ‖y‖ / (4 * (C₀ + 1)))
      have hε : 0 < ε := lt_min (half_pos hy_pos) (div_pos (mul_pos hpos hy_pos) (by positivity))
      have hεy : ε < ‖y‖ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hy_pos)
      have hle := hstep ε hε hεy
      have hlt : 2 * C₀ * ε / ‖y‖ < |qstar y - h y| := by
        have hε2 : ε ≤ |qstar y - h y| * ‖y‖ / (4 * (C₀ + 1)) := min_le_right _ _
        have h1 : 2 * C₀ * ε / ‖y‖ ≤ 2 * C₀ * (|qstar y - h y| * ‖y‖ / (4 * (C₀ + 1))) / ‖y‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε2 (by positivity)) hy_pos.le
        have h2 : 2 * C₀ * (|qstar y - h y| * ‖y‖ / (4 * (C₀ + 1))) / ‖y‖ =
            |qstar y - h y| * (C₀ / (2 * (C₀ + 1))) := by
          have hc1 : C₀ + 1 ≠ 0 := by positivity
          field_simp [hy_pos.ne', hc1]; ring
        have h3 : C₀ / (2 * (C₀ + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  -- `h 0 = 0` by `sphere_avg_q_eq_zero`!
  have hh0 : h 0 = 0 := by
    dsimp only [h, poissonKernel]
    have hstep : ∀ θ : sphere (0 : E3) 1,
        (R₀ / (4 * π)) * ((R₀ ^ 2 - ‖(0 : E3)‖ ^ 2) / ‖(0 : E3) - R₀ • (↑θ : E3)‖ ^ 3) * f θ =
        (1 / (4 * π * R₀)) * q ((1 / R₀) • (↑θ : E3)) := fun θ => by
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hnr : ‖R₀ • (↑θ : E3)‖ = R₀ := by
        rw [norm_smul, Real.norm_of_nonneg hR₀.le, hθ, mul_one]
      rw [norm_zero, zero_sub, norm_neg, hnr]
      simp only [f, qstar, hnr, smul_smul]
      have hmul : 1 / R₀ ^ 2 * R₀ = 1 / R₀ := by field_simp [hR₀.ne']
      rw [hmul]
      have hpi : (4 : ℝ) * π ≠ 0 := by positivity
      field_simp [hR₀.ne', hpi]; ring
    simp_rw [hstep]
    rw [integral_const_mul]
    have hr_gt : a < 1 / R₀ := by dsimp only [R₀]; field_simp [ha.ne']; linarith
    rw [sphere_avg_q_eq_zero hη ha hw_Ω hq_Ω hstokes hq_inf hr_gt, mul_zero]
  -- Bound `‖fderiv ℝ h‖ ≤ M₁` on compact `closedBall 0 (R₀ / 2)`, giving `|h y| ≤ M₁ ‖y‖`
  have hsub_half : closedBall (0 : E3) (R₀ / 2) ⊆ Metric.ball (0 : E3) R₀ := fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hfd_cont : ContinuousOn (fderiv ℝ h) (closedBall 0 (R₀ / 2)) := fun y hy =>
    ((hh_c2.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_half hy))).continuousAt_fderiv
      (by decide)).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) (R₀ / 2)).bddAbove_image
    (continuous_norm.comp_continuousOn hfd_cont)
  let M₁ : ℝ := max M 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right M 0
  have hM₁_bd : ∀ y ∈ closedBall (0 : E3) (R₀ / 2), ‖fderiv ℝ h y‖ ≤ M₁ := fun y hy =>
    le_trans (hM ⟨y, hy, rfl⟩) (le_max_left M 0)
  have hh_lip : ∀ y ∈ closedBall (0 : E3) (R₀ / 2), |h y| ≤ M₁ * ‖y‖ := fun y hy => by
    have h0_mem : (0 : E3) ∈ closedBall (0 : E3) (R₀ / 2) := by
      rw [Metric.mem_closedBall, dist_self]; positivity
    have hdiff : ∀ z ∈ closedBall (0 : E3) (R₀ / 2), DifferentiableWithinAt ℝ h
        (closedBall (0 : E3) (R₀ / 2)) z := fun z hz =>
      ((hh_c2.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_half hz))).differentiableAt
        (by decide)).differentiableWithinAt
    have hfd_bd : ∀ z ∈ closedBall (0 : E3) (R₀ / 2),
        ‖fderivWithin ℝ h (closedBall (0 : E3) (R₀ / 2)) z‖ ≤ M₁ := fun z hz => by
      have hud : UniqueDiffWithinAt ℝ (closedBall (0 : E3) (R₀ / 2)) z :=
        uniqueDiffOn_convex (convex_closedBall 0 (R₀ / 2))
          ⟨0, by rw [interior_closedBall 0 (half_pos hR₀).ne']; simp [half_pos hR₀]⟩ z hz
      rw [fderivWithin_eq_fderiv hud ((hh_c2.contDiffAt
        (Metric.isOpen_ball.mem_nhds (hsub_half hz))).differentiableAt (by decide))]
      exact hM₁_bd z hz
    have hmv := (convex_closedBall (0 : E3) (R₀ / 2)).norm_image_sub_le_of_norm_fderivWithin_le
      hdiff hfd_bd h0_mem hy
    simpa [hh0, Real.norm_eq_abs] using hmv
  -- Finally, for `‖x‖ ≥ 4 * a`, `q x = ‖x‖⁻¹ * h (‖x‖⁻² • x)` gives `|q x| ≤ M₁ / ‖x‖²`
  -- and `‖gradient q x‖ ≤ (4 * M₁) / ‖x‖³`!
  refine ⟨M₁, 4 * M₁, hM₁_nn, by positivity, fun x hx => ?_⟩
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  let y : E3 := (1 / ‖x‖ ^ 2) • x
  have hy_norm : ‖y‖ = 1 / ‖x‖ := hinv_norm x hx_ne
  have hy_pos : 0 < ‖y‖ := by rw [hy_norm]; positivity
  have hy_half : y ∈ closedBall (0 : E3) (R₀ / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, hy_norm, div_le_iff₀ hx_pos]
    dsimp only [R₀]; field_simp [ha.ne']; linarith
  have hy_lt : ‖y‖ < R₀ := by
    have : ‖y‖ ≤ R₀ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy_half
    linarith
  -- Local representation `q u = (1 / ‖u‖) * h ((1 / ‖u‖²) • u)` near `x`
  have hq_rep : ∀ u : E3, 3 * a < ‖u‖ → q u = (1 / ‖u‖) * h ((1 / ‖u‖ ^ 2) • u) := fun u hu => by
    have hu_pos : 0 < ‖u‖ := by linarith
    have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
    let v : E3 := (1 / ‖u‖ ^ 2) • u
    have hv_norm : ‖v‖ = 1 / ‖u‖ := hinv_norm u hu_ne
    have hv_pos : 0 < ‖v‖ := by rw [hv_norm]; positivity
    have hv_lt : ‖v‖ < R₀ := by
      rw [hv_norm, div_lt_iff₀ hu_pos]; dsimp only [R₀]; field_simp [ha.ne']; linarith
    have heq := hqstar_eq_h v hv_pos hv_lt
    have hv_inv : (1 / ‖v‖ ^ 2) • v = u := by
      dsimp only [v]; rw [hv_norm, smul_smul]; field_simp [hu_pos.ne']; simp
    dsimp only [qstar] at heq
    rw [hv_inv, hv_norm] at heq
    have h1 : q u = (1 / ‖u‖) * h v := by
      have : (1 / (1 / ‖u‖)) * q u = h v := heq
      have h2 : 1 / (1 / ‖u‖) = ‖u‖ := by field_simp [hu_pos.ne']
      rw [h2] at this
      field_simp [hu_pos.ne']; linarith
    exact h1
  constructor
  · rw [hq_rep x (by linarith)]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ‖x‖)]
    calc 1 / ‖x‖ * |h y| ≤ 1 / ‖x‖ * (M₁ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (hh_lip y hy_half) (by positivity)
      _ = M₁ / ‖x‖ ^ 2 := by rw [hy_norm]; field_simp [hx_pos.ne']
  · -- Compute `fderiv ℝ q x` from `q u = (1 / ‖u‖) * h ((1 / ‖u‖²) • u)`
    have hev : q =ᶠ[𝓝 x] fun u : E3 => (1 / ‖u‖) * h ((1 / ‖u‖ ^ 2) • u) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
        (by change 3 * a < ‖x‖; linarith)) fun u hu => hq_rep u hu
    have hr1_fd : HasFDerivAt (fun u : E3 => (1 : ℝ) / ‖u‖)
        (((-1 : ℝ) / ‖x‖ ^ 3) • innerSL ℝ x) x := by
      have h1 := hasFDerivAt_inv_norm_pow_E3 1 hx_ne
      simpa using h1
    have hι_fd : HasFDerivAt (fun u : E3 => (1 / ‖u‖ ^ 2) • u)
        (((1 : ℝ) / ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E3 +
          (((-2 : ℝ) / ‖x‖ ^ 4) • innerSL ℝ x).smulRight x) x := by
      have h1 : HasFDerivAt (fun u : E3 => (1 / ‖u‖ ^ 2) • u) _ x :=
        (hasFDerivAt_inv_norm_pow_E3 2 hx_ne).smul (hasFDerivAt_id x)
      convert h1 using 1
    have hh_fd : HasFDerivAt h (fderiv ℝ h y) y :=
      ((hh_c2.contDiffAt (Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hy_lt))).differentiableAt
          (by decide)).hasFDerivAt
    have hhι_fd : HasFDerivAt (fun u : E3 => h ((1 / ‖u‖ ^ 2) • u))
        ((fderiv ℝ h y).comp (((1 : ℝ) / ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E3 +
          (((-2 : ℝ) / ‖x‖ ^ 4) • innerSL ℝ x).smulRight x)) x :=
      HasFDerivAt.comp (f := fun u : E3 => (1 / ‖u‖ ^ 2) • u) (g := h) x hh_fd hι_fd
    have hprod_fd : HasFDerivAt (fun u : E3 => (1 / ‖u‖) * h ((1 / ‖u‖ ^ 2) • u)) _ x :=
      hr1_fd.mul hhι_fd
    rw [gradient, LinearIsometryEquiv.norm_map, hev.fderiv_eq, hprod_fd.fderiv]
    -- Bound each term in operator norm
    have hι_op : ‖((1 : ℝ) / ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E3 +
        (((-2 : ℝ) / ‖x‖ ^ 4) • innerSL ℝ x).smulRight x‖ ≤ 3 / ‖x‖ ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      calc ‖(1 / ‖x‖ ^ 2) • v + ((-2 / ‖x‖ ^ 4) * inner ℝ x v) • x‖
          ≤ ‖(1 / ‖x‖ ^ 2) • v‖ + ‖((-2 / ‖x‖ ^ 4) * inner ℝ x v) • x‖ := norm_add_le _ _
        _ = 1 / ‖x‖ ^ 2 * ‖v‖ + 2 / ‖x‖ ^ 4 * |inner ℝ x v| * ‖x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
              abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (pow_pos hx_pos 4)]
        _ ≤ 1 / ‖x‖ ^ 2 * ‖v‖ + 2 / ‖x‖ ^ 4 * (‖x‖ * ‖v‖) * ‖x‖ := by
            have hcs : |inner ℝ x v| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
            gcongr
        _ = 3 / ‖x‖ ^ 2 * ‖v‖ := by field_simp [hx_pos.ne']; ring
    have hterm1 : ‖(1 / ‖x‖) • ((fderiv ℝ h y).comp (((1 : ℝ) / ‖x‖ ^ 2) •
        ContinuousLinearMap.id ℝ E3 + (((-2 : ℝ) / ‖x‖ ^ 4) • innerSL ℝ x).smulRight x))‖ ≤
        3 * M₁ / ‖x‖ ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 1 / ‖x‖ * ‖(fderiv ℝ h y).comp _‖
          ≤ 1 / ‖x‖ * (‖fderiv ℝ h y‖ * ‖((1 : ℝ) / ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E3 +
              (((-2 : ℝ) / ‖x‖ ^ 4) • innerSL ℝ x).smulRight x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ ≤ 1 / ‖x‖ * (M₁ * (3 / ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hM₁_bd y hy_half) hι_op (norm_nonneg _) hM₁_nn)
              (by positivity)
        _ = 3 * M₁ / ‖x‖ ^ 3 := by field_simp [hx_pos.ne']
    have hterm2 : ‖h y • (((-1 : ℝ) / ‖x‖ ^ 3) • innerSL ℝ x)‖ ≤ M₁ / ‖x‖ ^ 3 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
        abs_of_pos (pow_pos hx_pos 3), innerSL_apply_norm]
      calc |h y| * (1 / ‖x‖ ^ 3 * ‖x‖) ≤ (M₁ * ‖y‖) * (1 / ‖x‖ ^ 3 * ‖x‖) :=
            mul_le_mul_of_nonneg_right (hh_lip y hy_half) (by positivity)
        _ = M₁ / ‖x‖ ^ 3 := by rw [hy_norm]; field_simp [hx_pos.ne']
    calc ‖(1 / ‖x‖) • ((fderiv ℝ h y).comp _) + h y • (((-1 : ℝ) / ‖x‖ ^ 3) • innerSL ℝ x)‖
        ≤ ‖(1 / ‖x‖) • ((fderiv ℝ h y).comp _)‖ + ‖h y • (((-1 : ℝ) / ‖x‖ ^ 3) • innerSL ℝ x)‖ :=
          norm_add_le _ _
      _ ≤ 3 * M₁ / ‖x‖ ^ 3 + M₁ / ‖x‖ ^ 3 := add_le_add hterm1 hterm2
      _ = 4 * M₁ / ‖x‖ ^ 3 := by ring

private lemma laplacian_rpow_norm_E3 (α : ℝ) {x : E3} (hx : x ≠ 0) :
    Δ (fun y : E3 => ‖y‖ ^ α) x = α * (α + 1) * ‖x‖ ^ (α - 2) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_c2 : ContDiffAt ℝ 2 (fun y : E3 => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hrpow_c2 : ContDiffAt ℝ 2 (fun y : E3 => ‖y‖ ^ α) x :=
    (Real.contDiffAt_rpow_const (p := α) (Or.inl hxpos.ne')).comp x hnorm_c2
  have hfd1 : ∀ y : E3, y ≠ 0 →
      HasFDerivAt (fun z : E3 => ‖z‖ ^ α) ((α * ‖y‖ ^ (α - 2)) • innerSL ℝ y) y := fun y hy => by
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h1 := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hypos.ne')).comp_hasFDerivAt y
      (hasFDerivAt_norm_E3 hy)
    change HasFDerivAt (fun z : E3 => ‖z‖ ^ α) _ y at h1
    convert h1 using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hpow : ‖y‖ ^ (α - 1) * ‖y‖⁻¹ = ‖y‖ ^ (α - 2) := by
      rw [← Real.rpow_neg_one ‖y‖, ← Real.rpow_add hypos]; congr 1; ring
    calc α * ‖y‖ ^ (α - 2) * inner ℝ y v = α * (‖y‖ ^ (α - 1) * ‖y‖⁻¹) * inner ℝ y v := by rw [hpow]
      _ = α * ‖y‖ ^ (α - 1) * (‖y‖⁻¹ * inner ℝ y v) := by ring
  rw [laplacian_eq_sum_fderiv_pderiv hrpow_c2]
  have hterm : ∀ k : Fin 3,
      fderiv ℝ (fun y : E3 => fderiv ℝ (fun z : E3 => ‖z‖ ^ α) y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single k 1) =
      α * ‖x‖ ^ (α - 2) + α * (α - 2) * ‖x‖ ^ (α - 4) * x k ^ 2 := fun k => by
    have hev : (fun y : E3 => fderiv ℝ (fun z : E3 =>
      ‖z‖ ^ α) y (EuclideanSpace.single k 1)) =ᶠ[𝓝 x]
        fun y : E3 => (α * ‖y‖ ^ (α - 2)) * y k := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [(hfd1 y hy).fderiv]
      simp [smul_apply, innerSL_apply_apply, inner_single_E3]
    rw [hev.fderiv_eq]
    have hprod : HasFDerivAt (fun y : E3 => (α * ‖y‖ ^ (α - 2)) * y k) _ x :=
      ((hfd1 x hx).const_mul α |> fun _ =>
        ((Real.hasDerivAt_rpow_const (p := α - 2) (Or.inl hxpos.ne')).comp_hasFDerivAt x
          (hasFDerivAt_norm_E3 hx)).const_mul α).mul
        (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
    have hval := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) hprod.fderiv
    simp only [add_apply, smul_apply, innerSL_apply_apply, inner_single_E3,
      EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul] at hval
    rw [hval]
    have hpow : ‖x‖ ^ (α - 2 - 1) * ‖x‖⁻¹ = ‖x‖ ^ (α - 4) := by
      rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hxpos]; congr 1; ring
    calc α * ‖x‖ ^ (α - 2) * 1 + x k * (α * ((α - 2) * ‖x‖ ^ (α - 2 - 1) * (‖x‖⁻¹ * x k)))
        = α * ‖x‖ ^ (α - 2) + α * (α - 2) * (‖x‖ ^ (α - 2 - 1) * ‖x‖⁻¹) * x k ^ 2 := by ring
      _ = α * ‖x‖ ^ (α - 2) + α * (α - 2) * ‖x‖ ^ (α - 4) * x k ^ 2 := by rw [hpow]
  simp_rw [hterm]
  have hnorm_sq : ∑ k : Fin 3, x k ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, hnorm_sq]
  have hpow2 : ‖x‖ ^ (α - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (α - 2) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hxpos]; congr 1; norm_num; ring
  calc (3 : ℝ) * (α * ‖x‖ ^ (α - 2)) + α * (α - 2) * ‖x‖ ^ (α - 4) * ‖x‖ ^ 2
      = 3 * (α * ‖x‖ ^ (α - 2)) + α * (α - 2) * (‖x‖ ^ (α - 4) * ‖x‖ ^ 2) := by ring
    _ = 3 * (α * ‖x‖ ^ (α - 2)) + α * (α - 2) * ‖x‖ ^ (α - 2) := by rw [hpow2]
    _ = α * (α + 1) * ‖x‖ ^ (α - 2) := by ring

private lemma w_decay_r_neg_three_fourths {η a : ℝ} (hη : 0 < η) (ha : 0 < a)
    {w : E3 → E3} {q : E3 → ℝ}
    (hw_c : ContDiffOn ℝ ∞ w {x : E3 | a ≤ ‖x‖})
    (hq_c : ContDiffOn ℝ ∞ q {x : E3 | a ≤ ‖x‖})
    (hstokes : ∀ x : E3, a < ‖x‖ →
      η • Δ w x = gradient q x ∧ ∑ i : Fin 3, fderiv ℝ w x (EuclideanSpace.single i 1) i = 0)
    (hw_inf : Tendsto w (cocompact E3) (𝓝 0))
    (hq_inf : Tendsto q (cocompact E3) (𝓝 0)) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ x : E3, max (4 * a) 1 ≤ ‖x‖ →
      ‖w x‖ ≤ C₃ * ‖x‖ ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C₁, C₂, _, hC₂_nn, hq_dec⟩ := q_kelvin_poisson_decay hη ha hw_c hq_c hstokes hq_inf
  let R₁ : ℝ := max (4 * a) 1
  have hR₁_4a : 4 * a ≤ R₁ := le_max_left _ _
  have hR₁_1 : 1 ≤ R₁ := le_max_right _ _
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁_1
  have hR₁_a : a < R₁ := by linarith
  -- Bound `‖w x‖ ≤ M₀` on `sphere 0 R₁`
  have hsph_sub : sphere (0 : E3) R₁ ⊆ {x : E3 | a ≤ ‖x‖} := fun x hx => by
    change a ≤ ‖x‖; rw [mem_sphere_zero_iff_norm.mp hx]; exact hR₁_a.le
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E3) R₁).bddAbove_image
    (continuous_norm.comp_continuousOn (hw_c.continuousOn.mono hsph_sub))
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hM₀_bd : ∀ x : E3, ‖x‖ = R₁ → ‖w x‖ ≤ M₀ := fun x hx =>
    le_trans (hM ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩) (le_max_left M 0)
  -- Barrier constant `K`: `K * R₁ ^ (-3/4) ≥ M₀` and `K * (3/16) ≥ C₂ / η`
  let K : ℝ := max (M₀ * R₁ ^ (3 / 4 : ℝ)) ((16 / 3) * (C₂ / η))
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_right _ _)
  have hK_bd1 : M₀ ≤ K * R₁ ^ (-(3 / 4 : ℝ)) := by
    have h1 : M₀ * R₁ ^ (3 / 4 : ℝ) ≤ K := le_max_left _ _
    have hpow : R₁ ^ (3 / 4 : ℝ) * R₁ ^ (-(3 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hR₁_pos]; norm_num
    calc M₀ = (M₀ * R₁ ^ (3 / 4 : ℝ)) * R₁ ^ (-(3 / 4 : ℝ)) := by rw [mul_assoc, hpow, mul_one]
      _ ≤ K * R₁ ^ (-(3 / 4 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hK_bd2 : C₂ / η ≤ (3 / 16) * K := by
    have h2 : (16 / 3) * (C₂ / η) ≤ K := le_max_right _ _
    linarith
  -- Show for each coordinate `i : Fin 3` and `‖x‖ ≥ R₁`, `|w x i| ≤ K * ‖x‖ ^ (-3/4)`
  have hcoord : ∀ (i : Fin 3) (x : E3), R₁ ≤ ‖x‖ → |w x i| ≤ K * ‖x‖ ^ (-(3 / 4 : ℝ)) := by
    intro i x hx
    rcases eq_or_lt_of_le hx with hxR | hxR
    · rw [← hxR]
      calc |w x i| ≤ ‖w x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w x) i
        _ ≤ M₀ := hM₀_bd x hxR.symm
        _ ≤ K * R₁ ^ (-(3 / 4 : ℝ)) := hK_bd1
    · have hstep : ∀ ε : ℝ, 0 < ε → |w x i| ≤ K * ‖x‖ ^ (-(3 / 4 : ℝ)) + ε := by
        intro ε hε
        have hev := hw_inf.eventually (Metric.ball_mem_nhds (0 : E3) hε)
        rw [Filter.Eventually, mem_cocompact] at hev
        obtain ⟨K₀, hK₀_comp, hK₀_sub⟩ := hev
        obtain ⟨R₀, hR₀⟩ := hK₀_comp.isBounded.subset_closedBall (0 : E3)
        let R : ℝ := max (max R₀ ‖x‖) R₁ + 1
        have hRx : ‖x‖ < R := by
          dsimp only [R]; linarith [le_trans (le_max_right R₀ ‖x‖) (le_max_left (max R₀ ‖x‖) R₁)]
        have hR_bd : ∀ y : E3, ‖y‖ = R → ‖w y‖ ≤ ε := fun y hy => by
          have hnot : y ∉ K₀ := fun hyK => by
            have hle : ‖y‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hyK
            have h1 : R₀ < R := by
              dsimp only [R]; linarith [le_trans (le_max_left R₀ ‖x‖) (le_max_left (max R₀ ‖x‖) R₁)]
            linarith
          have hmem : w y ∈ Metric.ball (0 : E3) ε := hK₀_sub hnot
          rw [Metric.mem_ball, dist_zero_right] at hmem
          exact le_of_lt hmem
        let V : Set E3 := {y : E3 | R₁ < ‖y‖ ∧ ‖y‖ < R}
        have hV_open : IsOpen V :=
          (isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)
        have hV_bdd : Bornology.IsBounded V :=
          (isBounded_ball (x := (0 : E3)) (r := R)).subset fun y hy => by
            simpa [Metric.mem_ball, dist_zero_right] using hy.2
        have hcl_sub : closure V ⊆ {y : E3 | R₁ ≤ ‖y‖ ∧ ‖y‖ ≤ R} :=
          closure_minimal (fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
            ((isClosed_le continuous_const continuous_norm).inter
              (isClosed_le continuous_norm continuous_const))
        have hfr_sub : frontier V ⊆ {y : E3 | ‖y‖ = R₁ ∨ ‖y‖ = R} := by
          intro y hy
          have hcl := hcl_sub hy.1
          have hnotV : y ∉ V := by have hy2 := hy.2; rwa [hV_open.interior_eq] at hy2
          by_contra hne
          change ¬ (‖y‖ = R₁ ∨ ‖y‖ = R) at hne
          rw [not_or] at hne
          exact hnotV ⟨lt_of_le_of_ne hcl.1 (Ne.symm hne.1), lt_of_le_of_ne hcl.2 hne.2⟩
        have hrpow_c2 : ContDiffOn ℝ 2 (fun y : E3 => ‖y‖ ^ (-(3 / 4 : ℝ))) V := fun y hy => by
          have hypos : 0 < ‖y‖ := lt_trans hR₁_pos hy.1
          exact ((Real.contDiffAt_rpow_const (p := -(3 / 4 : ℝ)) (Or.inl hypos.ne')).comp y
            (contDiffAt_id.norm ℝ (norm_pos_iff.mp hypos))).contDiffWithinAt
        have hrpow_cont : ContinuousOn (fun y : E3 => ‖y‖ ^ (-(3 / 4 : ℝ))) (closure V) :=
          continuous_norm.continuousOn.rpow_const fun y hy =>
            Or.inl (ne_of_gt (lt_of_lt_of_le hR₁_pos (hcl_sub hy).1))
        have hwi_cont : ContinuousOn (fun y : E3 => w y i) (closure V) :=
          (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
            (hw_c.continuousOn.mono fun y hy => by change a ≤ ‖y‖; linarith [(hcl_sub hy).1])
        have hwi_c2 : ContDiffOn ℝ 2 (fun y : E3 => w y i) V := fun y hy => by
          have hyΩ : y ∈ {z : E3 | a < ‖z‖} := by change a < ‖y‖; linarith [hy.1]
          have hw_at : ContDiffAt ℝ 2 w y :=
            ((hw_c.mono (t :=
              {z : E3 | a < ‖z‖}) fun z hz => show a ≤ ‖z‖ from le_of_lt hz).contDiffAt
              ((isOpen_lt continuous_const continuous_norm).mem_nhds hyΩ)).of_le (by decide)
          exact ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp y
            hw_at).contDiffWithinAt
        have hsign : ∀ s : ℝ, |s| = 1 → s * w x i - K * ‖x‖ ^ (-(3 / 4 : ℝ)) ≤ ε := by
          intro s hs
          let u : E3 → ℝ := fun y => s * w y i - K * ‖y‖ ^ (-(3 / 4 : ℝ))
          have hu_cont : ContinuousOn u (closure V) :=
            (continuousOn_const.mul hwi_cont).sub (continuousOn_const.mul hrpow_cont)
          have hu_c2 : ContDiffOn ℝ 2 u V :=
            (contDiffOn_const.mul hwi_c2).sub (contDiffOn_const.mul hrpow_c2)
          have hu_sub : ∀ y ∈ V, 0 ≤ Δ u y := fun y hy => by
            have hypos : 0 < ‖y‖ := lt_trans hR₁_pos hy.1
            have hyne : y ≠ 0 := norm_pos_iff.mp hypos
            have hyΩ : a < ‖y‖ := lt_trans hR₁_a hy.1
            have hy4a : 4 * a ≤ ‖y‖ := le_trans hR₁_4a hy.1.le
            have hy1 : 1 ≤ ‖y‖ := le_trans hR₁_1 hy.1.le
            have hwi_at : ContDiffAt ℝ 2 (fun z : E3 => w z i) y :=
              hwi_c2.contDiffAt (hV_open.mem_nhds hy)
            have hrp_at : ContDiffAt ℝ 2 (fun z : E3 => ‖z‖ ^ (-(3 / 4 : ℝ))) y :=
              hrpow_c2.contDiffAt (hV_open.mem_nhds hy)
            have hdecomp : u = fun z => s * w z i + (-K) * ‖z‖ ^ (-(3 / 4 : ℝ)) := by
              ext z; dsimp only [u]; ring
            rw [hdecomp, laplacian_add_E3 (contDiffAt_const.mul hwi_at)
              (contDiffAt_const.mul hrp_at),
              laplacian_const_mul_E3 s hwi_at,
              laplacian_const_mul_E3 (-K) hrp_at,
              laplacian_rpow_norm_E3 (-(3 / 4 : ℝ)) hyne]
            have hw_at : ContDiffAt ℝ 2 w y :=
              ((hw_c.mono (t :=
                {z : E3 | a < ‖z‖}) fun z hz => show a ≤ ‖z‖ from le_of_lt hz).contDiffAt
                ((isOpen_lt continuous_const continuous_norm).mem_nhds hyΩ)).of_le (by decide)
            have hΔwi : Δ (fun z : E3 => w z i) y = (1 / η) * gradient q y i := by
              have hst := congr_arg (fun v : E3 => v i) (hstokes y hyΩ).1
              rw [PiLp.smul_apply, smul_eq_mul, laplacian_apply_E3 hw_at i] at hst
              field_simp [hη.ne']; linarith
            have hΔwi_bd : |Δ (fun z : E3 => w z i) y| ≤ (C₂ / η) * ‖y‖ ^ (-(11 / 4 : ℝ)) := by
              rw [hΔwi, abs_mul, abs_of_pos (by positivity : 0 < 1 / η)]
              have hgi : |gradient q y i| ≤ ‖gradient q y‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient q y) i
              have hqgrad := (hq_dec y hy4a).2
              have hpow_le : 1 / ‖y‖ ^ 3 ≤ ‖y‖ ^ (-(11 / 4 : ℝ)) := by
                have h3 : (1 : ℝ) / ‖y‖ ^ 3 = ‖y‖ ^ (-(3 : ℝ)) := by
                  rw [one_div, Real.rpow_neg hypos.le,
                    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                rw [h3]
                exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
              calc 1 / η * |gradient q y i| ≤ 1 / η * (C₂ / ‖y‖ ^ 3) :=
                    mul_le_mul_of_nonneg_left (le_trans hgi hqgrad) (by positivity)
                _ = (C₂ / η) * (1 / ‖y‖ ^ 3) := by ring
                _ ≤ (C₂ / η) * ‖y‖ ^ (-(11 / 4 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hpow_le (by positivity)
            have hsΔ : -(C₂ / η) * ‖y‖ ^ (-(11 / 4 : ℝ)) ≤ s * Δ (fun z : E3 => w z i) y := by
              have h1 := neg_abs_le (s * Δ (fun z : E3 => w z i) y)
              rw [abs_mul, hs, one_mul] at h1
              linarith
            have hpow_eq : -(3 / 4 : ℝ) - 2 = -(11 / 4 : ℝ) := by norm_num
            have hcoef : (-K) * (-(3 / 4 : ℝ) * (-(3 / 4 : ℝ) + 1) * ‖y‖ ^ (-(3 / 4 : ℝ) - 2)) =
                ((3 / 16) * K) * ‖y‖ ^ (-(11 / 4 : ℝ)) := by rw [hpow_eq]; ring
            rw [hcoef]
            have hpow_nn : 0 ≤ ‖y‖ ^ (-(11 / 4 : ℝ)) := by positivity
            nlinarith
          have hu_fr : ∀ y ∈ frontier V, u y ≤ ε := fun y hy => by
            rcases hfr_sub hy with hyR₁ | hyR
            · have hle : s * w y i ≤ M₀ := by
                have h1 := le_abs_self (s * w y i)
                rw [abs_mul, hs, one_mul] at h1
                exact le_trans h1 (le_trans
                  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w y) i) (hM₀_bd y hyR₁))
              dsimp only [u]; rw [hyR₁]; linarith [hK_bd1]
            · have hle : s * w y i ≤ ε := by
                have h1 := le_abs_self (s * w y i)
                rw [abs_mul, hs, one_mul] at h1
                exact le_trans h1 (le_trans
                  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w y) i) (hR_bd y hyR))
              dsimp only [u]
              have hnn : 0 ≤ K * ‖y‖ ^ (-(3 / 4 : ℝ)) := by positivity
              linarith
          exact weak_max_principle_subharmonic hV_open hV_bdd hu_cont hu_c2 hu_sub hu_fr x
            (subset_closure ⟨hxR, hRx⟩)
        have hpos := hsign 1 (by norm_num)
        have hneg := hsign (-1) (by norm_num)
        rw [abs_le]; constructor <;> linarith
      by_contra hgt
      push Not at hgt
      have := hstep ((|w x i| - K * ‖x‖ ^ (-(3 / 4 : ℝ))) / 2) (by linarith)
      linarith
  refine ⟨3 * K, by positivity, fun x hx => ?_⟩
  have hsq : ‖w x‖ ^ 2 ≤ (3 * K * ‖x‖ ^ (-(3 / 4 : ℝ))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 := hcoord 0 x hx; have h1 := hcoord 1 x hx; have h2 := hcoord 2 x hx
    simp only [Real.norm_eq_abs, sq_abs]
    have h0sq : w x 0 ^ 2 ≤ (K * ‖x‖ ^ (-(3 / 4 : ℝ))) ^ 2 :=
      by nlinarith [abs_nonneg (w x 0), sq_abs (w x 0)]
    have h1sq : w x 1 ^ 2 ≤ (K * ‖x‖ ^ (-(3 / 4 : ℝ))) ^ 2 :=
      by nlinarith [abs_nonneg (w x 1), sq_abs (w x 1)]
    have h2sq : w x 2 ^ 2 ≤ (K * ‖x‖ ^ (-(3 / 4 : ℝ))) ^ 2 :=
      by nlinarith [abs_nonneg (w x 2), sq_abs (w x 2)]
    nlinarith [sq_nonneg (K * ‖x‖ ^ (-(3 / 4 : ℝ)))]
  nlinarith [norm_nonneg (w x), mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * K)
    (Real.rpow_nonneg (norm_nonneg x) (-(3 / 4 : ℝ)))]

/-! ### Section 4b: Cutoff energy identity, Killing-field vanishing,
  and exterior Stokes uniqueness -/

private lemma hermiteStepDeriv_le_three_halves (t : ℝ) : hermiteStepDeriv t ≤ 3 / 2 := by
  unfold hermiteStepDeriv
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · have : 3 / 2 - 6 * t * (1 - t) = 6 * (t - 1 / 2) ^ 2 := by ring
    nlinarith [sq_nonneg (t - 1 / 2)]

set_option maxHeartbeats 800000 in
-- Multi-stage cutoff Stokes energy identity requires extra heartbeats
private lemma cutoff_energy_vanishes {η a : ℝ} (hη : 0 < η) (ha : 0 < a)
    {w : E3 → E3} {q : E3 → ℝ}
    (hw_c : ContDiffOn ℝ ∞ w {x : E3 | a ≤ ‖x‖})
    (hq_c : ContDiffOn ℝ ∞ q {x : E3 | a ≤ ‖x‖})
    (hstokes : ∀ x : E3, a < ‖x‖ →
      η • Δ w x = gradient q x ∧ ∑ i : Fin 3, fderiv ℝ w x (EuclideanSpace.single i 1) i = 0)
    (hrigid : ∃ U W : Fin 3 → ℝ, ∀ x : E3, ‖x‖ = a →
      (w x : Fin 3 → ℝ) = U + W ⨯₃ (x : Fin 3 → ℝ))
    (hw_inf : Tendsto w (cocompact E3) (𝓝 0))
    (hq_inf : Tendsto q (cocompact E3) (𝓝 0))
    (hforce : let K : Set E3 := {x | a ≤ ‖x‖}
      let stress : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
        -(q x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          η • (Matrix.of fun i j => fderivWithin ℝ w K x (EuclideanSpace.single j 1) i +
            fderivWithin ℝ w K x (EuclideanSpace.single i 1) j)
      a ^ 2 • ∫ θ : sphere (0 : E3) 1,
        (stress (a • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) ∂σ₁ = 0)
    (htorque : let K : Set E3 := {x | a ≤ ‖x‖}
      let stress : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
        -(q x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          η • (Matrix.of fun i j => fderivWithin ℝ w K x (EuclideanSpace.single j 1) i +
            fderivWithin ℝ w K x (EuclideanSpace.single i 1) j)
      a ^ 2 • ∫ θ : sphere (0 : E3) 1,
        ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃
          (stress (a • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ))) ∂σ₁ = 0) :
    ∀ x : E3, a < ‖x‖ → ∀ i j : Fin 3,
      fderiv ℝ w x (EuclideanSpace.single j 1) i +
        fderiv ℝ w x (EuclideanSpace.single i 1) j = 0 := by
  let K : Set E3 := {x | a ≤ ‖x‖}
  let Ω : Set E3 := {x | a < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hw_Ω : ContDiffOn ℝ ∞ w Ω := hw_c.mono fun x (hx : a < ‖x‖) => le_of_lt hx
  have hq_Ω : ContDiffOn ℝ ∞ q Ω := hq_c.mono fun x (hx : a < ‖x‖) => le_of_lt hx
  obtain ⟨C₁, _, hC₁_nn, _, hq_dec⟩ := q_kelvin_poisson_decay hη ha hw_c hq_c hstokes hq_inf
  obtain ⟨C₃, hC₃_nn, hw_dec⟩ := w_decay_r_neg_three_fourths hη ha hw_c hq_c hstokes hw_inf hq_inf
  obtain ⟨U, W, hU_W⟩ := hrigid
  -- Define stress `σK` on `K` (using `fderivWithin ℝ w K`) and strain-rate-squared `S` on `Ω`
  let σK : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    -(q x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      η • (Matrix.of fun i j => fderivWithin ℝ w K x (EuclideanSpace.single j 1) i +
        fderivWithin ℝ w K x (EuclideanSpace.single i 1) j)
  let D : E3 → Fin 3 → Fin 3 → ℝ := fun x i j =>
    fderiv ℝ w x (EuclideanSpace.single j 1) i + fderiv ℝ w x (EuclideanSpace.single i 1) j
  let S : E3 → ℝ := fun x => ∑ i : Fin 3, ∑ j : Fin 3, (D x i j) ^ 2
  have hσK_eq_Ω : ∀ x ∈ Ω, ∀ i j : Fin 3,
      σK x i j = -q x * (if i = j then 1 else 0) + η * D x i j := fun x hx i j => by
    have hfd : fderivWithin ℝ w K x = fderiv ℝ w x :=
      fderivWithin_eq_fderiv ((uniqueDiffOn_exterior ha) x (show a ≤ ‖x‖ from le_of_lt hx))
        ((hw_Ω.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt (by decide))
    simp only [σK, D, hfd, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
      smul_eq_mul]
  -- Boundary flux `∫_{S²} w(a θ) · (σK(a θ) θ) dσ₁ = 0` from force-free + torque-free!
  have hbdry_zero : a ^ 2 * ∫ θ : sphere (0 : E3) 1,
      (∑ i : Fin 3, w (a • (↑θ : E3)) i *
        (σK (a • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) i) ∂σ₁ = 0 := by
    let trac : sphere (0 : E3) 1 → Fin 3 → ℝ := fun θ =>
      σK (a • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ)
    have hσK_cont : ContinuousOn σK K := by
      have hfd_cont : ContinuousOn (fderivWithin ℝ w K) K :=
        hw_c.continuousOn_fderivWithin (uniqueDiffOn_exterior ha) (by decide)
      change ContinuousOn (fun x i j => σK x i j) K
      rw [continuousOn_pi]
      intro i
      rw [continuousOn_pi]
      intro j
      have hterm1 : ContinuousOn (fun x : E3 => -q x * (if i = j then (1 : ℝ) else 0)) K :=
        hq_c.continuousOn.neg.mul continuousOn_const
      have hterm2 : ContinuousOn (fun x : E3 =>
          η * (fderivWithin ℝ w K x (EuclideanSpace.single j 1) i +
            fderivWithin ℝ w K x (EuclideanSpace.single i 1) j)) K :=
        continuousOn_const.mul (ContinuousOn.add
          ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j
              1)).continuous.comp_continuousOn
              hfd_cont))
          ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i
              1)).continuous.comp_continuousOn
              hfd_cont)))
      have heq : (fun x : E3 => σK x i j) = fun x : E3 =>
          -q x * (if i = j then (1 : ℝ) else 0) +
          η * (fderivWithin ℝ w K x (EuclideanSpace.single j 1) i +
            fderivWithin ℝ w K x (EuclideanSpace.single i 1) j) := by
        ext x
        simp only [σK, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
          smul_eq_mul]
      rw [heq]; exact hterm1.add hterm2
    have htrac_cont : Continuous trac := by
      rw [continuous_pi_iff]
      intro i
      have hmap : Continuous (fun θ : sphere (0 : E3) 1 => a • (↑θ : E3)) := by fun_prop
      have hσ_sph : Continuous (fun θ : sphere (0 : E3) 1 => σK (a • (↑θ : E3))) :=
        hσK_cont.comp_continuous hmap fun θ => by
          have hθ : ‖(↑θ : E3)‖ = 1 := by simp
          change a ≤ ‖a • (↑θ : E3)‖; rw [norm_smul, Real.norm_of_nonneg ha.le, hθ, mul_one]
      have hterm : ∀ j : Fin 3, Continuous (fun θ : sphere (0 : E3) 1 =>
          σK (a • (↑θ : E3)) i j * (↑θ : E3) j) := fun j =>
        (((continuous_apply j).comp ((continuous_apply i).comp hσ_sph)).mul
          ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val))
      change Continuous (fun θ : sphere (0 : E3) 1 =>
        ∑ j : Fin 3, σK (a • (↑θ : E3)) i j * (↑θ : E3) j)
      simp_rw [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    have hpt : ∀ θ : sphere (0 : E3) 1,
        (∑ i : Fin 3, w (a • (↑θ : E3)) i * trac θ i) =
        (∑ i : Fin 3, U i * trac θ i) +
        (∑ i : Fin 3, W i * ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ trac θ) i) := fun θ => by
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hna : ‖a • (↑θ : E3)‖ = a := by
        rw [norm_smul, Real.norm_of_nonneg ha.le, hθ, mul_one]
      have hw_val := hU_W (a • (↑θ : E3)) hna
      have hwi : ∀ i : Fin 3, w (a • (↑θ : E3)) i =
          U i + (W ⨯₃ (a • ((↑θ : E3) : Fin 3 → ℝ))) i := fun i =>
        congr_fun hw_val i
      simp_rw [hwi]
      simp only [Fin.sum_univ_three, cross_apply, Pi.smul_apply, smul_eq_mul,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have htrac_int : Integrable trac σ₁ :=
      htrac_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have htorq_cont : Continuous (fun θ : sphere (0 : E3) 1 =>
        (a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ trac θ) := by
      rw [continuous_pi_iff]
      intro i
      have hθc : ∀ j : Fin 3, Continuous (fun θ : sphere (0 : E3) 1 => (↑θ : E3) j) := fun j =>
        (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
      have htc : ∀ j : Fin 3, Continuous (fun θ : sphere (0 : E3) 1 => trac θ j) := fun j =>
        (continuous_apply j).comp htrac_cont
      fin_cases i <;>
      · simp only [cross_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue]
        exact ((continuous_const.mul (hθc _)).mul (htc _)).sub
          ((continuous_const.mul (hθc _)).mul (htc _))
    have htorq_int : Integrable (fun θ : sphere (0 : E3) 1 =>
        (a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ trac θ) σ₁ :=
      htorq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hforce_i : ∀ i : Fin 3, a ^ 2 * ∫ θ : sphere (0 : E3) 1, trac θ i ∂σ₁ = 0 := fun i => by
      have h1 := congr_fun hforce i
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1
      rwa [eval_integral_fin3 trac htrac_int i] at h1
    have htorque_i : ∀ i : Fin 3, a ^ 2 * ∫ θ : sphere (0 : E3) 1,
        ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ trac θ) i ∂σ₁ = 0 := fun i => by
      have h1 := congr_fun htorque i
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1
      rwa [eval_integral_fin3 _ htorq_int i] at h1
    change a ^ 2 * ∫ θ : sphere (0 : E3) 1, (∑ i : Fin 3, w (a • (↑θ : E3)) i * trac θ i) ∂σ₁ = 0
    simp_rw [hpt]
    have hint1 : Integrable (fun θ : sphere (0 : E3) 1 => ∑ i : Fin 3, U i * trac θ i) σ₁ := by
      simp_rw [Fin.sum_univ_three]
      exact ((((continuous_apply 0).comp htrac_cont).const_mul (U 0)).add
        (((continuous_apply 1).comp htrac_cont).const_mul (U 1))).add
        (((continuous_apply 2).comp htrac_cont).const_mul (U 2)) |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun θ : sphere (0 : E3) 1 =>
        ∑ i : Fin 3, W i * ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ trac θ) i) σ₁ := by
      simp_rw [Fin.sum_univ_three]
      exact ((((continuous_apply 0).comp htorq_cont).const_mul (W 0)).add
        (((continuous_apply 1).comp htorq_cont).const_mul (W 1))).add
        (((continuous_apply 2).comp htorq_cont).const_mul (W 2)) |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_add hint1 hint2, integral_fin3_sum (fun i θ => U i * trac θ i)
      (fun i =>
        (((continuous_apply i).comp htrac_cont).const_mul (U i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
      integral_fin3_sum (fun i (θ : sphere (0 : E3) 1) =>
          W i * ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ trac θ) i)
        (fun i =>
          (((continuous_apply i).comp htorq_cont).const_mul (W i)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
    simp_rw [integral_const_mul, mul_add, Finset.mul_sum]
    have hzero1 : ∑ i : Fin 3, a ^ 2 * (U i * ∫ θ : sphere (0 : E3) 1, trac θ i ∂σ₁) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [show a ^ 2 * (U i * ∫ θ : sphere (0 : E3) 1, trac θ i ∂σ₁) =
          U i * (a ^ 2 * ∫ θ : sphere (0 : E3) 1, trac θ i ∂σ₁) by ring, hforce_i i, mul_zero]
    have hzero2 : ∑ i : Fin 3, a ^ 2 * (W i * ∫ θ : sphere (0 : E3) 1,
        ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ trac θ) i ∂σ₁) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [show a ^ 2 * (W i * ∫ θ : sphere (0 : E3) 1,
          ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ trac θ) i ∂σ₁) =
          W i * (a ^ 2 * ∫ θ : sphere (0 : E3) 1,
            ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ trac θ) i ∂σ₁) by ring, htorque_i i, mul_zero]
    rw [hzero1, hzero2, add_zero]
  -- Key energy bound: for any `R > max (4 * a) 1` and any `a < r₁ < R`,
  -- `(η / 4) ∫_{r₁ ≤ ‖x‖ ≤ R} S x ≤ r₁² |Φ(r₁)| + C_err * R^(-1/2)`!
  let R₁ : ℝ := max (4 * a) 1
  have hR₁_4a : 4 * a ≤ R₁ := le_max_left _ _
  have hR₁_1 : 1 ≤ R₁ := le_max_right _ _
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁_1
  have hR₁_a : a < R₁ := by linarith
  -- Show `∫_{r₁ ≤ ‖x‖ ≤ R₀} S x = 0` for any `a < r₁ < R₀`
  have hint_S_zero : ∀ r₁ R₀ : ℝ, a < r₁ → r₁ < R₀ →
      ∫ x in {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₀}, S x = 0 := by
    intro r₁ R₀ hr₁ h10
    have hS_nn : ∀ x : E3, 0 ≤ S x := fun x =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hS_cont_Ω : ContinuousOn S Ω := by
      have hfd_cont : ContinuousOn (fderiv ℝ w) Ω := fun x hx =>
        ((hw_Ω.contDiffAt (hΩ_open.mem_nhds hx)).continuousAt_fderiv (by decide)).continuousWithinAt
      have hDc : ∀ i j : Fin 3, ContinuousOn (fun x : E3 => (D x i j) ^ 2) Ω := fun i j =>
        (ContinuousOn.add
          ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j
              1)).continuous.comp_continuousOn
              hfd_cont))
          ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i
              1)).continuous.comp_continuousOn
              hfd_cont))).pow 2
      change ContinuousOn (fun x : E3 => ∑ i : Fin 3, ∑ j : Fin 3, (D x i j) ^ 2) Ω
      simp_rw [Fin.sum_univ_three]
      exact ((((hDc 0 0).add (hDc 0 1)).add (hDc 0 2)).add
        (((hDc 1 0).add (hDc 1 1)).add (hDc 1 2))).add
        (((hDc 2 0).add (hDc 2 1)).add (hDc 2 2))
    -- Main inequality: for every `R > max R₀ R₁` and every `s ∈ (a, r₁]`,
    -- `(η / 4) ∫_{r₁ ≤ ‖x‖ ≤ R₀} S x ≤ - s² ∫_{S²} (w(s θ) · σ(s θ) θ) dσ₁ + C_err * R^(-1/2)`
    let C_err : ℝ := (32 * π / 3) * (3 * C₁ * C₃ + 9 * η * C₃ ^ 2)
    have hC_err_nn : 0 ≤ C_err := by positivity
    have henergy_step : ∀ (R s : ℝ), max R₀ R₁ < R → a < s → s ≤ r₁ →
        (η / 4) * ∫ x in {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₀}, S x ≤
          -(s ^ 2 * ∫ θ : sphere (0 : E3) 1,
            (∑ i : Fin 3, w (s • (↑θ : E3)) i *
              (σK (s • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) i) ∂σ₁) +
          C_err * R ^ (-(1 / 2 : ℝ)) := by
      intro R s hR hs hs_le
      have hR_R₀ : R₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hR_R₁ : R₁ < R := lt_of_le_of_lt (le_max_right _ _) hR
      have hR_pos : 0 < R := lt_trans hR₁_pos hR_R₁
      have hs_pos : 0 < s := lt_trans ha hs
      have hs_2R : s < 2 * R := by linarith
      let χ : ℝ → ℝ := fun r => hermiteStep ((2 * R - r) / R)
      let χ' : ℝ → ℝ := fun r => -(1 / R) * hermiteStepDeriv ((2 * R - r) / R)
      have hχ_deriv : ∀ r : ℝ, HasDerivAt χ (χ' r) r := fun r => by
        have hlin : HasDerivAt (fun t : ℝ => (2 * R - t) / R) ((0 - 1) / R) r :=
          ((hasDerivAt_const r (2 * R)).sub (hasDerivAt_id r)).div_const R
        have hd : HasDerivAt χ (hermiteStepDeriv ((2 * R - r) / R) * ((0 - 1) / R)) r := by
          simpa [χ, Function.comp_def] using (hasDerivAt_hermiteStep ((2 * R - r) / R)).comp r hlin
        convert hd using 1; dsimp only [χ']; ring
      have hχ_c1 : ContDiff ℝ 1 χ :=
        contDiff_hermiteStep.comp ((contDiff_const.sub contDiff_id).div_const R)
      -- Define `F : E3 → E3` on `Ω`: `F x j = χ ‖x‖ ^ 2 * ∑ i, w x i * σ_Ω x i j`
      let σΩ : E3 → Fin 3 → Fin 3 → ℝ := fun x i j =>
        -q x * (if i = j then 1 else 0) + η * D x i j
      let F : E3 → E3 := fun x =>
        WithLp.toLp 2 fun j => χ ‖x‖ ^ 2 * ∑ i : Fin 3, w x i * σΩ x i j
      have hσΩ_c1 : ∀ i j : Fin 3, ContDiffOn ℝ 1 (fun x : E3 => σΩ x i j) Ω := fun i j x hx => by
        have hΩx := hΩ_open.mem_nhds hx
        have hq1 : ContDiffAt ℝ 1 q x := (hq_Ω.contDiffAt hΩx).of_le (by decide)
        have hw2 : ContDiffAt ℝ 2 w x := (hw_Ω.contDiffAt hΩx).of_le (by decide)
        have hD1 : ContDiffAt ℝ 1 (fun y : E3 => D y i j) x := by
          let evj : (E3 →L[ℝ] E3) →L[ℝ] E3 :=
            ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)
          let evi : (E3 →L[ℝ] E3) →L[ℝ] E3 :=
            ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)
          have h1 : ContDiffAt ℝ 1 (fun y : E3 => fderiv ℝ w y (EuclideanSpace.single j 1) i) x :=
            (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
              (evj.contDiff.contDiffAt.comp x (hw2.fderiv_right (m := 1) (by decide)))
          have h2 : ContDiffAt ℝ 1 (fun y : E3 => fderiv ℝ w y (EuclideanSpace.single i 1) j) x :=
            (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
              (evi.contDiff.contDiffAt.comp x (hw2.fderiv_right (m := 1) (by decide)))
          exact h1.add h2
        exact ((hq1.neg.mul contDiffAt_const).add (contDiffAt_const.mul hD1)).contDiffWithinAt
      have hF_c1 : ContDiffOn ℝ 1 F Ω := fun x hx => by
        have hΩx := hΩ_open.mem_nhds hx
        have hxne : x ≠ 0 := norm_pos_iff.mp (lt_trans ha hx)
        have hχsq : ContDiffAt ℝ 1 (fun y : E3 => χ ‖y‖ ^ 2) x :=
          (hχ_c1.contDiffAt.comp x (contDiffAt_id.norm ℝ hxne)).pow 2
        have hcoord : ∀ j : Fin 3, ContDiffAt ℝ 1 (fun y : E3 => F y j) x := fun j => by
          have hterm : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun y : E3 => w y i * σΩ y i j) x := fun i =>
            ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
              ((hw_Ω.contDiffAt hΩx).of_le (by decide))).mul ((hσΩ_c1 i j).contDiffAt hΩx)
          have hsum : ContDiffAt ℝ 1 (fun y : E3 => ∑ i : Fin 3, w y i * σΩ y i j) x := by
            simp_rw [Fin.sum_univ_three]
            exact ((hterm 0).add (hterm 1)).add (hterm 2)
          exact hχsq.mul hsum
        let eL : (Fin 3 → ℝ) ≃L[ℝ] E3 :=
          (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv
        exact (eL.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr hcoord)).contDiffWithinAt
      -- Compute `div F x` on `Ω`:
      -- `div F x = χ ‖x‖² * (η / 2) * S x + 2 * χ ‖x‖ * χ' ‖x‖ * ∑ i, ∑ j, w x i * σΩ x i j * (x j
      -- / ‖x‖)`
      have hdivF : ∀ x ∈ Ω,
          (∑ j : Fin 3, fderiv ℝ F x (EuclideanSpace.single j 1) j) =
          χ ‖x‖ ^ 2 * (η / 2) * S x +
          2 * χ ‖x‖ * χ' ‖x‖ *
            ∑ i : Fin 3, ∑ j : Fin 3, w x i * σΩ x i j * (x j / ‖x‖) := by
        intro x hx
        have hΩx := hΩ_open.mem_nhds hx
        have hxpos : 0 < ‖x‖ := lt_trans ha hx
        have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
        have hw_c2 : ContDiffAt ℝ 2 w x := (hw_Ω.contDiffAt hΩx).of_le (by decide)
        have hF_diff : DifferentiableAt ℝ F x := (hF_c1.contDiffAt hΩx).differentiableAt (by decide)
        have hχsq_fd : HasFDerivAt (fun y : E3 => χ ‖y‖ ^ 2)
            ((2 * χ ‖x‖ * χ' ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := by
          have h1 : HasFDerivAt (fun y : E3 => χ ‖y‖) ((χ' ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := by
            have h := (hχ_deriv ‖x‖).comp_hasFDerivAt x (hasFDerivAt_norm_E3 hxne)
            change HasFDerivAt (fun y : E3 => χ ‖y‖) _ x at h
            convert h using 1; ext v; simp [smul_apply, smul_eq_mul]; ring
          have h2 := h1.pow 2
          convert h2 using 1; ext v; simp [smul_apply, smul_eq_mul]; ring
        -- Stress divergence `∑ j, ∂_j (σΩ · i j) x = 0` from Stokes equation
        have hdiv_σ : ∀ i : Fin 3,
            ∑ j : Fin 3, fderiv ℝ (fun y : E3 => σΩ y i j) x (EuclideanSpace.single j 1) = 0 := by
          intro i
          have hq_diff : DifferentiableAt ℝ q x :=
            (hq_Ω.contDiffAt hΩx).differentiableAt (by decide)
          have hwi_c2 : ContDiffAt ℝ 2 (fun y : E3 => w y i) x :=
            (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hw_c2
          have hterm_j : ∀ j : Fin 3,
              fderiv ℝ (fun y : E3 => σΩ y i j) x (EuclideanSpace.single j 1) =
              -fderiv ℝ q x (EuclideanSpace.single j 1) * (if i = j then 1 else 0) +
              η * (fderiv ℝ (fun y : E3 => fderiv ℝ (fun z =>
                w z i) y (EuclideanSpace.single j 1)) x
                  (EuclideanSpace.single j 1) +
                fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => w z j) y (EuclideanSpace.single i 1)) x
                  (EuclideanSpace.single j 1)) := fun j => by
            have h1 : HasFDerivAt (fun y : E3 => -q y * (if i = j then (1 : ℝ) else 0)) _ x :=
              hq_diff.hasFDerivAt.neg.mul_const _
            have h2a : DifferentiableAt ℝ (fun y : E3 =>
                fderiv ℝ (fun z => w z i) y (EuclideanSpace.single j 1)) x :=
              ((hwi_c2.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
                (differentiableAt_const _)
            have h2b : DifferentiableAt ℝ (fun y : E3 =>
                fderiv ℝ (fun z => w z j) y (EuclideanSpace.single i 1)) x :=
              ((((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
                hw_c2).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
                (differentiableAt_const _)
            have hD_ev : (fun y : E3 => D y i j) =ᶠ[𝓝 x] fun y : E3 =>
                fderiv ℝ (fun z => w z i) y (EuclideanSpace.single j 1) +
                fderiv ℝ (fun z => w z j) y (EuclideanSpace.single i 1) := by
              filter_upwards [hΩx] with y hy
              have hwy : DifferentiableAt ℝ w y :=
                (hw_Ω.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt (by decide)
              simp only [D, fderiv_coord_E3 hwy]
            have hfull : HasFDerivAt (fun y : E3 => σΩ y i j) _ x :=
              (h1.add ((h2a.hasFDerivAt.add h2b.hasFDerivAt).const_mul η)).congr_of_eventuallyEq
                (hD_ev.mono fun y hy => by dsimp only [σΩ, Pi.add_apply]; dsimp only at hy; rw [hy])
            have hval :=
              congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) hfull.fderiv
            simp only [add_apply, smul_apply, neg_apply, smul_eq_mul] at hval
            rw [hval]; ring
          simp_rw [hterm_j]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
          have hq_term : ∑ j : Fin 3,
              -fderiv ℝ q x (EuclideanSpace.single j 1) * (if i = j then (1 : ℝ) else 0) =
              -gradient q x i := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
              gradient_apply_E3 i]
          have hlap_term : ∑ j : Fin 3,
              fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => w z i) y (EuclideanSpace.single j 1)) x
                (EuclideanSpace.single j 1) = (Δ w x) i := by
            rw [laplacian_apply_E3 hw_c2 i, laplacian_eq_sum_fderiv_pderiv hwi_c2]
          have hdiv_term : ∑ j : Fin 3,
              fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => w z j) y (EuclideanSpace.single i 1)) x
                (EuclideanSpace.single j 1) = 0 := by
            have hcomm : ∀ j : Fin 3,
                fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => w z j) y (EuclideanSpace.single i 1)) x
                  (EuclideanSpace.single j 1) =
                fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => w z j) y (EuclideanSpace.single j 1)) x
                  (EuclideanSpace.single i 1) := fun j =>
              pderiv_comm_E3 ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
                hw_c2) j i
            simp_rw [hcomm]
            have hzero : (fun y : E3 => ∑ j : Fin 3,
                fderiv ℝ (fun z => w z j) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x] fun _ =>
                  (0 : ℝ) := by
              filter_upwards [hΩx] with y hy
              have hwy : DifferentiableAt ℝ w y :=
                (hw_Ω.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt (by decide)
              have hd := (hstokes y hy).2
              rw [← hd]
              refine Finset.sum_congr rfl fun j _ => (fderiv_coord_E3 hwy _ j).symm
            have hdiff_j : ∀ j : Fin 3, DifferentiableAt ℝ (fun y : E3 =>
                fderiv ℝ (fun z => w z j) y (EuclideanSpace.single j 1)) x := fun j =>
              ((((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
                hw_c2).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
                (differentiableAt_const _)
            have hsum_d : HasFDerivAt (fun y : E3 => ∑ j : Fin 3,
                fderiv ℝ (fun z => w z j) y (EuclideanSpace.single j 1))
                (∑ j : Fin 3, fderiv ℝ (fun y : E3 =>
                  fderiv ℝ (fun z => w z j) y (EuclideanSpace.single j 1)) x) x := by
              simp_rw [Fin.sum_univ_three]
              exact ((hdiff_j 0).hasFDerivAt.add (hdiff_j 1).hasFDerivAt).add (hdiff_j
                2).hasFDerivAt
            have h0 := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
              (hsum_d.fderiv.symm.trans (hzero.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))))
            simpa [FunLike.coe_sum, Finset.sum_apply] using h0
          rw [hq_term, hlap_term, hdiv_term, add_zero]
          have hst := congr_arg (fun v : E3 => v i) (hstokes x hx).1
          simp only [PiLp.smul_apply, smul_eq_mul] at hst
          linarith
        -- Compute `∂_j F_j x` for each `j`
        have hFj : ∀ j : Fin 3,
            fderiv ℝ F x (EuclideanSpace.single j 1) j =
            χ ‖x‖ ^ 2 * ∑ i : Fin 3,
              (fderiv ℝ w x (EuclideanSpace.single j 1) i * σΩ x i j +
                w x i * fderiv ℝ (fun y : E3 => σΩ y i j) x (EuclideanSpace.single j 1)) +
            2 * χ ‖x‖ * χ' ‖x‖ * (x j / ‖x‖) * ∑ i : Fin 3, w x i * σΩ x i j := fun j => by
          rw [fderiv_coord_E3 hF_diff]
          have hwi_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : E3 => w y i) x := fun i =>
            (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).differentiableAt.comp x
              (hw_c2.differentiableAt (by decide))
          have hσ_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : E3 => σΩ y i j) x := fun i =>
            ((hσΩ_c1 i j).contDiffAt hΩx).differentiableAt (by decide)
          have hprod_i : ∀ i : Fin 3, HasFDerivAt (fun y : E3 => w y i * σΩ y i j) _ x := fun i =>
            (hwi_d i).hasFDerivAt.mul (hσ_d i).hasFDerivAt
          have hsum_d := ((hprod_i 0).add (hprod_i 1)).add (hprod_i 2)
          have hfull := (hχsq_fd.mul hsum_d).congr_of_eventuallyEq (f₁ := fun y : E3 => F y j)
            (Eventually.of_forall fun y => by
              simp only [F, Pi.mul_apply, Pi.add_apply, Fin.sum_univ_three])
          have hval := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) hfull.fderiv
          have hinner_xj : inner ℝ x (EuclideanSpace.single j (1 : ℝ)) = x j := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single,
              PiLp.single_apply]
          simp only [add_apply, smul_apply, Pi.add_apply, innerSL_apply_apply, hinner_xj,
            smul_eq_mul] at hval
          have hw_eq : ∀ i : Fin 3,
              fderiv ℝ (fun y : E3 => w y i) x (EuclideanSpace.single j 1) =
              fderiv ℝ w x (EuclideanSpace.single j 1) i := fun i =>
            (fderiv_coord_E3 (hw_c2.differentiableAt (by decide)) _ i).symm
          simp_rw [hw_eq] at hval
          rw [hval]; simp only [Fin.sum_univ_three, div_eq_mul_inv]; ring
        simp_rw [hFj]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hpart1 : ∑ j : Fin 3, ∑ i : Fin 3,
            (fderiv ℝ w x (EuclideanSpace.single j 1) i * σΩ x i j +
              w x i * fderiv ℝ (fun y : E3 => σΩ y i j) x (EuclideanSpace.single j 1)) =
            (η / 2) * S x := by
          simp_rw [Finset.sum_add_distrib]
          have hzero_div : ∑ j : Fin 3, ∑ i : Fin 3,
              w x i * fderiv ℝ (fun y : E3 => σΩ y i j) x (EuclideanSpace.single j 1) = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hdiv_σ i, mul_zero]
          rw [hzero_div, add_zero]
          -- Symmetrize `∑ i, ∑ j, (∂_j w_i) σ_{ij} = (η / 2) ∑ i, ∑ j, D_{ij}²`
          have hdiv_w0 : ∑ i : Fin 3, fderiv ℝ w x (EuclideanSpace.single i 1) i = 0 :=
            (hstokes x hx).2
          have hsymm_sum : ∑ j : Fin 3, ∑ i : Fin 3,
              fderiv ℝ w x (EuclideanSpace.single j 1) i * σΩ x i j =
              ∑ i : Fin 3, ∑ j : Fin 3,
              fderiv ℝ w x (EuclideanSpace.single i 1) j * σΩ x i j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hσ_symm : σΩ x j i = σΩ x i j := by
              simp only [σΩ, D, eq_comm, add_comm]
            rw [hσ_symm]
          have h2sum : 2 * (∑ j : Fin 3, ∑ i : Fin 3,
              fderiv ℝ w x (EuclideanSpace.single j 1) i * σΩ x i j) =
              ∑ i : Fin 3, ∑ j : Fin 3, D x i j * σΩ x i j := by
            conv_lhs => rw [two_mul]
            conv_lhs => arg 1; rw [Finset.sum_comm]
            conv_lhs => arg 2; rw [hsymm_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by simp only [D]; ring
          have hDσ : ∑ i : Fin 3, ∑ j : Fin 3, D x i j * σΩ x i j = η * S x := by
            have hsplit : ∀ i j : Fin 3, D x i j * σΩ x i j =
                -q x * (if i = j then D x i j else 0) + η * (D x i j) ^ 2 := fun i j => by
              simp only [σΩ]; split_ifs <;> ring
            simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
            have htr0 : ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then D x i j else 0) = 0 := by
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, D]
              have : ∑ i : Fin 3, (fderiv ℝ w x (EuclideanSpace.single i 1) i +
                  fderiv ℝ w x (EuclideanSpace.single i 1) i) =
                  2 * ∑ i : Fin 3, fderiv ℝ w x (EuclideanSpace.single i 1) i := by
                rw [Finset.sum_add_distrib, two_mul]
              rw [this, hdiv_w0, mul_zero]
            rw [htr0, mul_zero, zero_add]
          linarith
        have hpart2 : ∑ j : Fin 3, 2 * χ ‖x‖ * χ' ‖x‖ * (x j / ‖x‖) *
            ∑ i : Fin 3, w x i * σΩ x i j =
            2 * χ ‖x‖ * χ' ‖x‖ * ∑ i : Fin 3, ∑ j : Fin 3, w x i * σΩ x i j * (x j / ‖x‖) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hpart1, hpart2]; ring
      -- Apply `annulus_divergence_theorem` to `F` on `A = {s ≤ ‖x‖ ≤ 2 * R}`
      let A : Set E3 := {x : E3 | s ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}
      have hA_sub : A ⊆ Ω := fun x hx => lt_of_lt_of_le hs hx.1
      have hA_meas : MeasurableSet A :=
        (isClosed_le continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet
      have hA_comp : IsCompact A :=
        (isCompact_closedBall (0 : E3) (2 * R)).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)) fun x hx => by
              simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
      have hdiv_thm := annulus_divergence_theorem hs_pos hs_2R hΩ_open hA_sub hF_c1
      -- Outer boundary `‖x‖ = 2 * R` vanishes because `χ (2 * R) = 0`
      have houter : ∀ θ : sphere (0 : E3) 1, inner ℝ (F ((2 * R) • (↑θ : E3))) (↑θ : E3) = 0 := by
        intro θ
        have hθ : ‖(↑θ : E3)‖ = 1 := by simp
        have hn2 : ‖(2 * R) • (↑θ : E3)‖ = 2 * R := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hθ, mul_one]
        have hχ0 : χ (2 * R) = 0 := by simp [χ, hermiteStep]
        have hF0 : F ((2 * R) • (↑θ : E3)) = 0 := by ext j; simp [F, hn2, hχ0]
        rw [hF0, inner_zero_left]
      -- Inner boundary `‖x‖ = s`: `χ s = 1`, so `⟨F(s θ), θ⟩ = ∑ i, w(s θ)_i * (σK(s θ) θ)_i`
      have hinner : ∀ θ : sphere (0 : E3) 1,
          inner ℝ (F (s • (↑θ : E3))) (↑θ : E3) =
          ∑ i : Fin 3, w (s • (↑θ : E3)) i *
            (σK (s • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) i := by
        intro θ
        have hθ : ‖(↑θ : E3)‖ = 1 := by simp
        have hns : ‖s • (↑θ : E3)‖ = s := by
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hθ, mul_one]
        have hs_lt_R : s < R := by linarith
        have hge1 : 1 ≤ (2 * R - s) / R := by rw [le_div_iff₀ hR_pos]; linarith
        have hχ1 : χ s = 1 := by simp [χ, hermiteStep, show ¬ (2 * R - s) / R ≤ 0 by linarith, hge1]
        have hmem_Ω : s • (↑θ : E3) ∈ Ω := by change a < _; rw [hns]; exact hs
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, F, hns, hχ1, one_pow, one_mul, Matrix.mulVec,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hσK_eq_Ω _ hmem_Ω i j]; simp only [σΩ]; ring
      simp_rw [houter, integral_zero, mul_zero, zero_sub, hinner] at hdiv_thm
      -- Pointwise Young's inequality on `A`:
      -- `χ² (η / 4) S x ≤ div F x + (if R ≤ ‖x‖ then 3 C₁ C₃ R^(-15/4) + 9 η C₃² R^(-7/2) else 0)`
      let B_R : ℝ := 3 * C₁ * C₃ * R ^ (-(15 / 4 : ℝ)) + 9 * η * C₃ ^ 2 * R ^ (-(7 / 2 : ℝ))
      have hB_R_nn : 0 ≤ B_R := by positivity
      have hpt_young : ∀ x ∈ A,
          χ ‖x‖ ^ 2 * (η / 4) * S x ≤
          (∑ j : Fin 3, fderiv ℝ F x (EuclideanSpace.single j 1) j) +
          (if R ≤ ‖x‖ then B_R else 0) := fun x hx => by
        rw [hdivF x (hA_sub hx)]
        by_cases hxR : R ≤ ‖x‖
        · simp only [hxR, ↓reduceIte]
          have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hR_pos hxR
          have hx4a : 4 * a ≤ ‖x‖ := le_trans hR₁_4a (le_trans hR_R₁.le hxR)
          have hxR₁ : R₁ ≤ ‖x‖ := le_trans hR_R₁.le hxR
          have hq_bd : |q x| ≤ C₁ / R ^ 2 :=
            le_trans (hq_dec x hx4a).1
              (div_le_div_of_nonneg_left hC₁_nn (sq_pos_of_pos hR_pos)
                (pow_le_pow_left₀ hR_pos.le hxR 2))
          have hw_bd : ‖w x‖ ≤ C₃ * R ^ (-(3 / 4 : ℝ)) :=
            le_trans (hw_dec x hxR₁)
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hR_pos hxR (by norm_num)) hC₃_nn)
          have hχ_bd : 0 ≤ χ ‖x‖ ∧ χ ‖x‖ ≤ 1 := hermiteStep_mem_Icc _
          have hχ'_bd : |χ' ‖x‖| ≤ 3 / (2 * R) := by
            dsimp only [χ']
            rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / R),
              abs_of_nonneg (hermiteStepDeriv_nonneg _)]
            calc 1 / R * hermiteStepDeriv ((2 * R - ‖x‖) / R) ≤ 1 / R * (3 / 2) :=
                  mul_le_mul_of_nonneg_left (hermiteStepDeriv_le_three_halves _) (by positivity)
              _ = 3 / (2 * R) := by ring
          -- Split `∑ i, ∑ j, w_i σ_{ij} (x_j / ‖x‖)` into pressure term + viscous term
          have hsplit : ∑ i : Fin 3, ∑ j : Fin 3, w x i * σΩ x i j * (x j / ‖x‖) =
              -q x * (∑ i : Fin 3, w x i * (x i / ‖x‖)) +
              η * ∑ i : Fin 3, ∑ j : Fin 3, w x i * D x i j * (x j / ‖x‖) := by
            have h1 : ∀ i j : Fin 3, w x i * σΩ x i j * (x j / ‖x‖) =
                -q x * (if i = j then w x i * (x j / ‖x‖) else 0) +
                η * (w x i * D x i j * (x j / ‖x‖)) := fun i j => by
              simp only [σΩ]; split_ifs <;> ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          -- Pressure term bound: `|2 χ χ' (-q) (w · (x/‖x‖))| ≤ 3 C₁ C₃ R^(-15/4)`
          have hpress_bd : |2 * χ ‖x‖ * χ' ‖x‖ * (-q x * ∑ i : Fin 3, w x i * (x i / ‖x‖))| ≤
              3 * C₁ * C₃ * R ^ (-(15 / 4 : ℝ)) := by
            have hdot_le : |∑ i : Fin 3, w x i * (x i / ‖x‖)| ≤ ‖w x‖ := by
              have hinner : ∑ i : Fin 3, w x i * (x i / ‖x‖) = inner ℝ (w x) (‖x‖⁻¹ • x) := by
                rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
                simp only [star_trivial, dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; ring
              rw [hinner]
              calc |inner ℝ (w x) (‖x‖⁻¹ • x)| ≤ ‖w x‖ * ‖‖x‖⁻¹ • x‖ := abs_real_inner_le_norm _ _
                _ = ‖w x‖ := by
                    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hxpos.ne',
                      mul_one]
            have habs_eq : |2 * χ ‖x‖ * χ' ‖x‖ * (-q x * ∑ i : Fin 3, w x i * (x i / ‖x‖))| =
                2 * χ ‖x‖ * |χ' ‖x‖| * (|q x| * |∑ i : Fin 3, w x i * (x i / ‖x‖)|) := by
              conv_lhs => rw [abs_mul, abs_mul, abs_mul]
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hχ_bd.1]
              congr 1; rw [abs_mul, abs_neg]
            rw [habs_eq]
            have hpow : (1 / R) * (1 / R ^ 2) * R ^ (-(3 / 4 : ℝ)) = R ^ (-(15 / 4 : ℝ)) := by
              rw [one_div, one_div, ← Real.rpow_neg_one R, ← Real.rpow_natCast R 2,
                ← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
              congr 1; norm_num
            calc 2 * χ ‖x‖ * |χ' ‖x‖| * (|q x| * |∑ i : Fin 3, w x i * (x i / ‖x‖)|)
                ≤ 2 * 1 * (3 / (2 * R)) * ((C₁ / R ^ 2) * (C₃ * R ^ (-(3 / 4 : ℝ)))) :=
                  mul_le_mul
                    (mul_le_mul (mul_le_mul_of_nonneg_left hχ_bd.2 (by norm_num))
                      hχ'_bd (abs_nonneg _) (by positivity))
                    (mul_le_mul hq_bd (le_trans hdot_le hw_bd) (abs_nonneg _) (by positivity))
                    (by positivity) (by positivity)
              _ = 3 * C₁ * C₃ * ((1 / R) * (1 / R ^ 2) * R ^ (-(3 / 4 : ℝ))) := by ring
              _ = 3 * C₁ * C₃ * R ^ (-(15 / 4 : ℝ)) := by rw [hpow]
          -- Viscous term bound by Young's inequality:
          -- `|2 χ χ' η ∑_{i,j} w_i D_{ij} (x_j / ‖x‖)| ≤ χ² (η / 4) S x + 9 η C₃² R^(-7/2)`
          have hvisc_bd : |2 * χ ‖x‖ * χ' ‖x‖ * (η * ∑ i : Fin 3, ∑ j : Fin 3,
              w x i * D x i j * (x j / ‖x‖))| ≤
              χ ‖x‖ ^ 2 * (η / 4) * S x + 9 * η * C₃ ^ 2 * R ^ (-(7 / 2 : ℝ)) := by
            have hyoung_ij : ∀ i j : Fin 3,
                |2 * χ ‖x‖ * χ' ‖x‖ * η * (w x i * D x i j * (x j / ‖x‖))| ≤
                (η / 4) * χ ‖x‖ ^ 2 * (D x i j) ^ 2 +
                4 * η * (χ' ‖x‖) ^ 2 * (w x i) ^ 2 * (x j / ‖x‖) ^ 2 := fun i j => by
              have hsq : 0 ≤ η * ((χ ‖x‖ * D x i j) / 2 - 2 * χ' ‖x‖ * w x i * (x j / ‖x‖)) ^ 2 :=
                mul_nonneg hη.le (sq_nonneg _)
              have hsq2 : 0 ≤ η * ((χ ‖x‖ * D x i j) / 2 + 2 * χ' ‖x‖ * w x i * (x j / ‖x‖)) ^ 2 :=
                mul_nonneg hη.le (sq_nonneg _)
              rw [abs_le]
              constructor <;> linarith
            have hsum_tri : |2 * χ ‖x‖ * χ' ‖x‖ * (η * ∑ i : Fin 3, ∑ j : Fin 3,
                w x i * D x i j * (x j / ‖x‖))| ≤
                ∑ i : Fin 3, ∑ j : Fin 3,
                  |2 * χ ‖x‖ * χ' ‖x‖ * η * (w x i * D x i j * (x j / ‖x‖))| := by
              have heq : 2 * χ ‖x‖ * χ' ‖x‖ * (η * ∑ i : Fin 3, ∑ j : Fin 3,
                  w x i * D x i j * (x j / ‖x‖)) =
                  ∑ i : Fin 3, ∑ j : Fin 3,
                    2 * χ ‖x‖ * χ' ‖x‖ * η * (w x i * D x i j * (x j / ‖x‖)) := by
                simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => by ring
              rw [heq]
              exact le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
            have hsum_young := le_trans hsum_tri
              (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hyoung_ij i j)
            have hsum_eval : ∑ i : Fin 3, ∑ j : Fin 3,
                ((η / 4) * χ ‖x‖ ^ 2 * (D x i j) ^ 2 +
                  4 * η * (χ' ‖x‖) ^ 2 * (w x i) ^ 2 * (x j / ‖x‖) ^ 2) =
                χ ‖x‖ ^ 2 * (η / 4) * S x + 4 * η * (χ' ‖x‖) ^ 2 * ‖w x‖ ^ 2 := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              have hxsq : ∑ j : Fin 3, (x j / ‖x‖) ^ 2 = 1 := by
                simp_rw [div_pow, ← Finset.sum_div]
                have hns : ∑ j : Fin 3, x j ^ 2 = ‖x‖ ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq]
                  refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
                rw [hns, div_self (pow_ne_zero 2 hxpos.ne')]
              have hwsq : ∑ i : Fin 3, (w x i) ^ 2 = ‖w x‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
              simp_rw [hxsq, mul_one, ← Finset.mul_sum, hwsq]
              dsimp only [S]; ring
            rw [hsum_eval] at hsum_young
            have h4bd : 4 * η * (χ' ‖x‖) ^ 2 * ‖w x‖ ^ 2 ≤ 9 * η * C₃ ^ 2 * R ^ (-(7 / 2 : ℝ)) := by
              have hχ'sq : (χ' ‖x‖) ^ 2 ≤ (3 / (2 * R)) ^ 2 := by
                rw [← sq_abs (χ' ‖x‖)]; exact pow_le_pow_left₀ (abs_nonneg _) hχ'_bd 2
              have hwsq_bd : ‖w x‖ ^ 2 ≤ (C₃ * R ^ (-(3 / 4 : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hw_bd 2
              have hpow : (1 / R ^ 2) * (R ^ (-(3 / 4 : ℝ))) ^ 2 = R ^ (-(7 / 2 : ℝ)) := by
                rw [one_div, ← Real.rpow_natCast R 2, ← Real.rpow_neg hR_pos.le,
                  ← Real.rpow_natCast (R ^ (-(3 / 4 : ℝ))) 2, ← Real.rpow_mul hR_pos.le,
                  ← Real.rpow_add hR_pos]
                congr 1; norm_num
              calc 4 * η * (χ' ‖x‖) ^ 2 * ‖w x‖ ^ 2
                  ≤ 4 * η * (3 / (2 * R)) ^ 2 * (C₃ * R ^ (-(3 / 4 : ℝ))) ^ 2 := by gcongr
                _ = 9 * η * C₃ ^ 2 * ((1 / R ^ 2) * (R ^ (-(3 / 4 : ℝ))) ^ 2) := by ring
                _ = 9 * η * C₃ ^ 2 * R ^ (-(7 / 2 : ℝ)) := by rw [hpow]
            linarith
          have htotal : |2 * χ ‖x‖ * χ' ‖x‖ *
              ∑ i : Fin 3, ∑ j : Fin 3, w x i * σΩ x i j * (x j / ‖x‖)| ≤
              χ ‖x‖ ^ 2 * (η / 4) * S x + B_R := by
            rw [hsplit, mul_add]
            calc |2 * χ ‖x‖ * χ' ‖x‖ * (-q x * ∑ i : Fin 3, w x i * (x i / ‖x‖)) +
                    2 * χ ‖x‖ * χ' ‖x‖ * (η * ∑ i : Fin 3, ∑ j : Fin 3,
                      w x i * D x i j * (x j / ‖x‖))|
                ≤ |2 * χ ‖x‖ * χ' ‖x‖ * (-q x * ∑ i : Fin 3, w x i * (x i / ‖x‖))| +
                  |2 * χ ‖x‖ * χ' ‖x‖ * (η * ∑ i : Fin 3, ∑ j : Fin 3,
                    w x i * D x i j * (x j / ‖x‖))| :=
                  abs_add_le _ _
              _ ≤ 3 * C₁ * C₃ * R ^ (-(15 / 4 : ℝ)) +
                  (χ ‖x‖ ^ 2 * (η / 4) * S x + 9 * η * C₃ ^ 2 * R ^ (-(7 / 2 : ℝ))) :=
                  add_le_add hpress_bd hvisc_bd
              _ = χ ‖x‖ ^ 2 * (η / 4) * S x + B_R := by dsimp only [B_R]; ring
          have hneg_ge := neg_abs_le (2 * χ ‖x‖ * χ' ‖x‖ *
            ∑ i : Fin 3, ∑ j : Fin 3, w x i * σΩ x i j * (x j / ‖x‖))
          linarith
        · simp only [hxR, ↓reduceIte, add_zero]
          have hgt1 : 1 ≤ (2 * R - ‖x‖) / R := by rw [le_div_iff₀ hR_pos]; linarith
          have hχ'0 : χ' ‖x‖ = 0 := by
            simp [χ', hermiteStepDeriv, show ¬ (2 * R - ‖x‖) / R ≤ 0 by linarith, hgt1]
          rw [hχ'0]; simp only [mul_zero, zero_mul, add_zero]
          have hnn : 0 ≤ χ ‖x‖ ^ 2 * S x := mul_nonneg (sq_nonneg _) (hS_nn x)
          nlinarith
      -- Integrate `hpt_young` over `A` and bound the `B_R` shell integral by `C_err * R^(-1/2)`
      let A₀ : Set E3 := {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₀}
      have hA₀_sub : A₀ ⊆ A := fun x hx => ⟨le_trans hs_le hx.1, by linarith [hx.2]⟩
      have hA₀_meas : MeasurableSet A₀ :=
        (isClosed_le continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet
      have hdivF_cont : ContinuousOn (fun x : E3 =>
          ∑ j : Fin 3, fderiv ℝ F x (EuclideanSpace.single j 1) j) A := by
        have hfd : ContinuousOn (fderiv ℝ F) Ω := fun x hx =>
          ((hF_c1.contDiffAt (hΩ_open.mem_nhds hx)).continuousAt_fderiv (by
            decide)).continuousWithinAt
        have hterm : ∀ j : Fin 3, ContinuousOn (fun x : E3 =>
            fderiv ℝ F x (EuclideanSpace.single j 1) j) A := fun j =>
          (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j
              1)).continuous.comp_continuousOn
              (hfd.mono hA_sub))
        simp_rw [Fin.sum_univ_three]
        exact ((hterm 0).add (hterm 1)).add (hterm 2)
      have hint_lhs : IntegrableOn (fun x : E3 => χ ‖x‖ ^ 2 * (η / 4) * S x) A volume :=
        (((hχ_c1.continuous.comp continuous_norm).pow 2 |>.continuousOn.mul continuousOn_const).mul
          (hS_cont_Ω.mono hA_sub)).integrableOn_compact hA_comp
      have hint_div : IntegrableOn (fun x : E3 =>
          ∑ j : Fin 3, fderiv ℝ F x (EuclideanSpace.single j 1) j) A volume :=
        hdivF_cont.integrableOn_compact hA_comp
      have hR_meas : MeasurableSet {x : E3 | R ≤ ‖x‖} :=
        (isClosed_le continuous_const continuous_norm).measurableSet
      have hint_B : IntegrableOn (fun x : E3 => if R ≤ ‖x‖ then B_R else 0) A volume := by
        have h1 : IntegrableOn (fun _ : E3 => B_R) A volume :=
          continuousOn_const.integrableOn_compact hA_comp
        have heq : (fun x : E3 => if R ≤ ‖x‖ then B_R else 0) =
            {x : E3 | R ≤ ‖x‖}.indicator (fun _ : E3 => B_R) := by ext x; simp [indicator]
        rw [heq]
        exact h1.indicator hR_meas
      have hint_mono : ∫ x in A, χ ‖x‖ ^ 2 * (η / 4) * S x ≤
          ∫ x in A, (∑ j : Fin 3, fderiv ℝ F x (EuclideanSpace.single j 1) j) +
            (if R ≤ ‖x‖ then B_R else 0) :=
        setIntegral_mono_on hint_lhs (hint_div.add hint_B) hA_meas hpt_young
      rw [integral_add hint_div hint_B, hdiv_thm] at hint_mono
      -- Lower bound LHS by `(η / 4) ∫_{A₀} S x` since `χ = 1` on `A₀ ⊆ A`
      have hlhs_ge : (η / 4) * ∫ x in A₀, S x ≤ ∫ x in A, χ ‖x‖ ^ 2 * (η / 4) * S x := by
        rw [← integral_const_mul]
        have h1 : ∫ x in A₀, (η / 4) * S x = ∫ x in A₀, χ ‖x‖ ^ 2 * (η / 4) * S x := by
          refine setIntegral_congr_fun hA₀_meas fun x hx => ?_
          have hge1 : 1 ≤ (2 * R - ‖x‖) / R := by rw [le_div_iff₀ hR_pos]; linarith [hx.2]
          have hχ1 : χ ‖x‖ = 1 := by
            simp [χ, hermiteStep, show ¬ (2 * R - ‖x‖) / R ≤ 0 by linarith, hge1]
          rw [hχ1]; ring
        rw [h1]
        exact setIntegral_mono_set hint_lhs
          (Eventually.of_forall fun x => mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
            (hS_nn x))
          (Eventually.of_forall hA₀_sub)
      -- Upper bound `∫ x in A, (if R ≤ ‖x‖ then B_R else 0) ≤ C_err * R^(-1/2)`
      have hB_int_le : ∫ x in A, (if R ≤ ‖x‖ then B_R else 0) ≤ C_err * R ^ (-(1 / 2 : ℝ)) := by
        have hle_const : ∫ x in A, (if R ≤ ‖x‖ then B_R else 0) ≤
            ∫ _ in closedBall (0 : E3) (2 * R), B_R := by
          have hsub_cb : A ⊆ closedBall (0 : E3) (2 * R) := fun x hx => by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
          have hcb_int : IntegrableOn (fun _ : E3 => B_R) (closedBall (0 : E3) (2 * R)) volume :=
            continuousOn_const.integrableOn_compact (isCompact_closedBall 0 (2 * R))
          calc ∫ x in A, (if R ≤ ‖x‖ then B_R else 0)
              ≤ ∫ _ in A, B_R := setIntegral_mono_on hint_B (hcb_int.mono_set hsub_cb) hA_meas
                fun x _ => by split_ifs <;> linarith
            _ ≤ ∫ _ in closedBall (0 : E3) (2 * R), B_R :=
                setIntegral_mono_set hcb_int (Eventually.of_forall fun _ => hB_R_nn)
                  (Eventually.of_forall hsub_cb)
        have hvol_cb : volume.real (closedBall (0 : E3) (2 * R)) = (32 * π / 3) * R ^ 3 := by
          have hvol_eq : volume (closedBall (0 : E3) (2 * R)) = volume (Metric.ball (0 : E3) (2 *
            R)) :=
            Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E3) (2 * R)
          rw [Measure.real, hvol_eq, volume_ball_E3 (2 * R) (by positivity),
            ENNReal.toReal_ofReal (by positivity)]
          ring
        rw [setIntegral_const, smul_eq_mul, hvol_cb] at hle_const
        have hR1 : 1 ≤ R := le_trans hR₁_1 hR_R₁.le
        have hpow_le : R ^ (-(15 / 4 : ℝ)) ≤ R ^ (-(7 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
        have hB_le : B_R ≤ (3 * C₁ * C₃ + 9 * η * C₃ ^ 2) * R ^ (-(7 / 2 : ℝ)) := by
          dsimp only [B_R]
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * C₁ * C₃) (sub_nonneg.mpr hpow_le)]
        have hpow_prod : R ^ 3 * R ^ (-(7 / 2 : ℝ)) = R ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR_pos]; congr 1; norm_num
        calc ∫ x in A, (if R ≤ ‖x‖ then B_R else 0)
            ≤ (32 * π / 3) * R ^ 3 * B_R := hle_const
          _ ≤ (32 * π / 3) * R ^ 3 * ((3 * C₁ * C₃ + 9 * η * C₃ ^ 2) * R ^ (-(7 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hB_le (by positivity)
          _ = C_err * (R ^ 3 * R ^ (-(7 / 2 : ℝ))) := by dsimp only [C_err]; ring
          _ = C_err * R ^ (-(1 / 2 : ℝ)) := by rw [hpow_prod]
      linarith
    -- Take `s → a⁺` and `R → ∞` to get `(η / 4) * ∫_{A₀} S x ≤ 0`!
    have hnonpos : (η / 4) * ∫ x in {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₀}, S x ≤ 0 := by
      -- First fix `R > max R₀ R₁` and let `s → a⁺` using continuity of `s ↦ s² ∫ ⟨w, σK θ⟩` on `[a,
      -- r₁]`
      have hfixed_R : ∀ R : ℝ, max R₀ R₁ < R →
          (η / 4) * ∫ x in {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₀}, S x ≤ C_err * R ^ (-(1 / 2 : ℝ)) := by
        intro R hR
        let Φ : ℝ → ℝ := fun s => s ^ 2 * ∫ θ : sphere (0 : E3) 1,
          (∑ i : Fin 3, w (s • (↑θ : E3)) i *
            (σK (s • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) i) ∂σ₁
        have hΦ_cont : ContinuousOn Φ (Icc a r₁) := by
          refine (continuous_pow 2).continuousOn.mul ?_
          rw [continuousOn_iff_continuous_domRestrict]
          have hσK_cont : ContinuousOn σK K := by
            have hfd_cont : ContinuousOn (fderivWithin ℝ w K) K :=
              hw_c.continuousOn_fderivWithin (uniqueDiffOn_exterior ha) (by decide)
            change ContinuousOn (fun x i j => σK x i j) K
            rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
            have heq : (fun x : E3 => σK x i j) = fun x : E3 =>
                -q x * (if i = j then (1 : ℝ) else 0) +
                η * (fderivWithin ℝ w K x (EuclideanSpace.single j 1) i +
                  fderivWithin ℝ w K x (EuclideanSpace.single i 1) j) := by
              ext x
              simp only [σK, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
                smul_eq_mul]
            rw [heq]
            exact (hq_c.continuousOn.neg.mul continuousOn_const).add
              (continuousOn_const.mul (ContinuousOn.add
                ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
                  ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j
                    1)).continuous.comp_continuousOn
                    hfd_cont))
                ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
                  ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i
                    1)).continuous.comp_continuousOn
                    hfd_cont))))
          let K₁ : Set E3 := {x : E3 | a ≤ ‖x‖ ∧ ‖x‖ ≤ r₁}
          have hK₁_comp : IsCompact K₁ :=
            (isCompact_closedBall (0 : E3) r₁).of_isClosed_subset
              ((isClosed_le continuous_const continuous_norm).inter
                (isClosed_le continuous_norm continuous_const)) fun x hx => by
                  simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
          have hK₁_sub : K₁ ⊆ K := fun x hx => hx.1
          have hprod_cont : ContinuousOn (fun p : Icc a r₁ × sphere (0 : E3) 1 =>
              ∑ i : Fin 3, w (p.1.1 • (↑p.2 : E3)) i *
                (σK (p.1.1 • (↑p.2 : E3)) *ᵥ ((↑p.2 : E3) : Fin 3 → ℝ)) i) univ := by
            have hmap : Continuous (fun p : Icc a r₁ × sphere (0 : E3) 1 =>
              p.1.1 • (↑p.2 : E3)) := by
              fun_prop
            have hmaps : ∀ p : Icc a r₁ × sphere (0 : E3) 1, p.1.1 • (↑p.2 : E3) ∈ K := fun p => by
              have hθ : ‖(↑p.2 : E3)‖ = 1 := by simp
              change a ≤ ‖p.1.1 • (↑p.2 : E3)‖
              rw [norm_smul, Real.norm_of_nonneg (le_trans ha.le p.1.2.1), hθ,
                mul_one]; exact p.1.2.1
            have hw_p : Continuous (fun p : Icc a r₁ × sphere (0 : E3) 1 =>
                w (p.1.1 • (↑p.2 : E3))) := hw_c.continuousOn.comp_continuous hmap hmaps
            have hσ_p : Continuous (fun p : Icc a r₁ × sphere (0 : E3) 1 =>
                σK (p.1.1 • (↑p.2 : E3))) := hσK_cont.comp_continuous hmap hmaps
            have hterm : ∀ i j : Fin 3, Continuous (fun p : Icc a r₁ × sphere (0 : E3) 1 =>
                w (p.1.1 • (↑p.2 : E3)) i * (σK (p.1.1 • (↑p.2 : E3)) i j * (↑p.2 : E3) j)) :=
              fun i j =>
                ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp hw_p).mul
                  (((continuous_apply j).comp ((continuous_apply i).comp hσ_p)).mul
                    ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp
                      (continuous_subtype_val.comp continuous_snd)))
            have hcont : Continuous (fun p : Icc a r₁ × sphere (0 : E3) 1 =>
                ∑ i : Fin 3, w (p.1.1 • (↑p.2 : E3)) i *
                  (σK (p.1.1 • (↑p.2 : E3)) *ᵥ ((↑p.2 : E3) : Fin 3 → ℝ)) i) := by
              simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Fin.sum_univ_three]
              exact ((((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
                (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2))).add
                (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))
            exact hcont.continuousOn
          obtain ⟨M, hM⟩ :=
            (isCompact_univ : IsCompact (univ : Set (Icc a r₁ × sphere (0 : E3) 1))).bddAbove_image
            (continuous_norm.comp_continuousOn hprod_cont)
          refine continuous_iff_continuousAt.mpr fun s => ?_
          refine continuousAt_of_dominated
            (F := fun (t : Icc a r₁) (θ : sphere (0 : E3) 1) =>
              ∑ i : Fin 3, w (t.1 • (↑θ : E3)) i *
                (σK (t.1 • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) i)
            (bound := fun _ : sphere (0 : E3) 1 => max M 0) ?_ ?_ ?_ ?_
          · filter_upwards with t
            exact (hprod_cont.comp_continuous (continuous_const.prodMk continuous_id)
              (fun _ => mem_univ _)).aestronglyMeasurable
          · filter_upwards with t
            exact Eventually.of_forall fun θ =>
              le_trans (hM ⟨(t, θ), mem_univ _, rfl⟩) (le_max_left _ _)
          · exact integrable_const _
          · exact Eventually.of_forall fun θ =>
              (hprod_cont.comp_continuous (continuous_id.prodMk continuous_const)
                (fun _ => mem_univ _)).continuousAt
        have hseq_tend : Tendsto (fun n : ℕ =>
          a + (r₁ - a) / (n + 2 : ℝ)) atTop (𝓝[Icc a r₁] a) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n => ⟨by
            have : 0 < (r₁ - a) / (n + 2 : ℝ) := div_pos (by linarith) (by positivity)
            linarith, by
            have : (r₁ - a) / (n + 2 : ℝ) ≤ r₁ - a :=
              div_le_self (by linarith) (by linarith : (1 : ℝ) ≤ n + 2)
            linarith⟩⟩
          have h0 : Tendsto (fun n : ℕ => (r₁ - a) / (n + 2 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        have hΦ_tend : Tendsto (fun n : ℕ => -Φ (a + (r₁ - a) / (n + 2 : ℝ)) +
            C_err * R ^ (-(1 / 2 : ℝ))) atTop (𝓝 (C_err * R ^ (-(1 / 2 : ℝ)))) := by
          have h1 := ((hΦ_cont a ⟨le_refl a, hr₁.le⟩).tendsto.comp hseq_tend).neg.add
            (tendsto_const_nhds (x := C_err * R ^ (-(1 / 2 : ℝ))))
          simpa [Φ, hbdry_zero] using h1
        refine ge_of_tendsto hΦ_tend (Eventually.of_forall fun n => ?_)
        have hpos_d : 0 < (r₁ - a) / (n + 2 : ℝ) := div_pos (by linarith) (by positivity)
        have hle_d : (r₁ - a) / (n + 2 : ℝ) ≤ r₁ - a :=
          div_le_self (by linarith) (by linarith : (1 : ℝ) ≤ n + 2)
        exact henergy_step R (a + (r₁ - a) / (n + 2 : ℝ)) hR (by linarith) (by linarith)
      -- Now let `R = max R₀ R₁ + n + 1 → ∞`
      have hR_tend : Tendsto (fun n : ℕ => C_err * (max R₀ R₁ + (n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => max R₀ R₁ + (n : ℝ) + 1) atTop atTop :=
          (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
        have h2 : Tendsto (fun n : ℕ => (max R₀ R₁ + (n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
            atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1
        simpa using tendsto_const_nhds.mul h2
      exact ge_of_tendsto hR_tend (Eventually.of_forall fun n =>
        hfixed_R (max R₀ R₁ + (n : ℝ) + 1) (by linarith))
    have hnonneg : 0 ≤ ∫ x in {x : E3 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₀}, S x :=
      setIntegral_nonneg
        ((isClosed_le continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet)
        fun x _ => hS_nn x
    nlinarith
  -- Deduce `S x = 0` for every `x ∈ Ω`, hence `D x i j = 0` for all `i, j`!
  intro x hx i j
  have hS_zero : S x = 0 := by
    by_contra hne
    have hS_pos : 0 < S x := lt_of_le_of_ne (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _) (Ne.symm hne)
    have hS_cont : ContinuousAt S x := by
      have hfd : ContinuousAt (fderiv ℝ w) x :=
        (hw_Ω.contDiffAt (hΩ_open.mem_nhds hx)).continuousAt_fderiv (by decide)
      have hDc : ∀ a b : Fin 3, ContinuousAt (fun y : E3 => (D y a b) ^ 2) x := fun a b =>
        (ContinuousAt.add
          ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous.continuousAt.comp
            ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single b
              1)).continuous.continuousAt.comp
              hfd))
          ((EuclideanSpace.proj b : E3 →L[ℝ] ℝ).continuous.continuousAt.comp
            ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single a
              1)).continuous.continuousAt.comp
              hfd))).pow 2
      change ContinuousAt (fun y : E3 => ∑ a : Fin 3, ∑ b : Fin 3, (D y a b) ^ 2) x
      simp_rw [Fin.sum_univ_three]
      exact ((((hDc 0 0).add (hDc 0 1)).add (hDc 0 2)).add
        (((hDc 1 0).add (hDc 1 1)).add (hDc 1 2))).add
        (((hDc 2 0).add (hDc 2 1)).add (hDc 2 2))
    obtain ⟨δ, hδ, hδ_pos⟩ := Metric.eventually_nhds_iff.mp
      (hS_cont.eventually (lt_mem_nhds (half_lt_self hS_pos)))
    let r₁ : ℝ := (a + ‖x‖) / 2
    let R₀ : ℝ := ‖x‖ + 1
    let δ' : ℝ := min δ (min ((‖x‖ - a) / 4) (1 / 2))
    have hδ' : 0 < δ' := lt_min hδ (lt_min (by linarith) (by norm_num))
    have hball_sub : Metric.ball x δ' ⊆ {y : E3 | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ R₀} := fun y hy => by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hle : δ' ≤ min ((‖x‖ - a) / 4) (1 / 2) := min_le_right _ _
      have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      rw [norm_sub_rev] at h1
      have h2 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
      dsimp only [r₁, R₀]
      exact ⟨by linarith [min_le_left ((‖x‖ - a) / 4) (1 / 2)],
        by linarith [min_le_right ((‖x‖ - a) / 4) (1 / 2)]⟩
    have hA_comp : IsCompact {y : E3 | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ R₀} :=
      (isCompact_closedBall (0 : E3) R₀).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun y hy => by
            simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
    have hS_cont_A : ContinuousOn S {y : E3 | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ R₀} := fun y hy => by
      have hyΩ : y ∈ Ω := by change a < ‖y‖; dsimp only [r₁] at hy; linarith [hy.1]
      have hfd : ContinuousAt (fderiv ℝ w) y :=
        (hw_Ω.contDiffAt (hΩ_open.mem_nhds hyΩ)).continuousAt_fderiv (by decide)
      have hDc : ∀ a b : Fin 3, ContinuousAt (fun z : E3 => (D z a b) ^ 2) y := fun a b =>
        (ContinuousAt.add
          ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous.continuousAt.comp
            ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single b
              1)).continuous.continuousAt.comp
              hfd))
          ((EuclideanSpace.proj b : E3 →L[ℝ] ℝ).continuous.continuousAt.comp
            ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single a
              1)).continuous.continuousAt.comp
              hfd))).pow 2
      change ContinuousWithinAt (fun z : E3 => ∑ a : Fin 3, ∑ b : Fin 3, (D z a b) ^ 2) _ y
      simp_rw [Fin.sum_univ_three]
      exact (((((hDc 0 0).add (hDc 0 1)).add (hDc 0 2)).add
        (((hDc 1 0).add (hDc 1 1)).add (hDc 1 2))).add
        (((hDc 2 0).add (hDc 2 1)).add (hDc 2 2))).continuousWithinAt
    have hS_int : IntegrableOn S {y : E3 | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ R₀} volume :=
      hS_cont_A.integrableOn_compact hA_comp
    have hball_int : (S x / 2) * volume.real (Metric.ball x δ') ≤
        ∫ y in {y : E3 | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ R₀}, S y := by
      calc (S x / 2) * volume.real (Metric.ball x δ')
          = ∫ _ in Metric.ball x δ', (S x / 2) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Metric.ball x δ', S y :=
            setIntegral_mono_on (continuousOn_const.integrableOn_compact (isCompact_closedBall x δ')
              |>.mono_set Metric.ball_subset_closedBall)
              (hS_int.mono_set hball_sub) measurableSet_ball fun y hy =>
              le_of_lt (hδ_pos (lt_of_lt_of_le hy (min_le_left _ _)))
        _ ≤ ∫ y in {y : E3 | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ R₀}, S y :=
            setIntegral_mono_set hS_int
              (Eventually.of_forall fun y => Finset.sum_nonneg fun a _ =>
                Finset.sum_nonneg fun b _ => sq_nonneg _)
              (Eventually.of_forall hball_sub)
    have hvol_pos : 0 < volume.real (Metric.ball x δ') := by
      rw [Measure.real, Measure.addHaar_ball_center, volume_ball_E3 δ' hδ'.le,
        ENNReal.toReal_ofReal (by positivity)]
      positivity
    rw [hint_S_zero r₁ R₀ (by dsimp only [r₁]; linarith)
      (by dsimp only [r₁, R₀]; linarith)] at hball_int
    nlinarith
  have hsum_j : ∑ k : Fin 3, (D x i k) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _).mp
      hS_zero i (Finset.mem_univ i)
  have hsq0 : (D x i j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hsum_j j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hsq0

private lemma killing_field_eq_zero_of_tendsto_zero {a : ℝ} (ha : 0 < a) {w : E3 → E3}
    (hw_c : ContDiffOn ℝ ∞ w {x : E3 | a ≤ ‖x‖})
    (hkilling : ∀ x : E3, a < ‖x‖ → ∀ i j : Fin 3,
      fderiv ℝ w x (EuclideanSpace.single j 1) i +
        fderiv ℝ w x (EuclideanSpace.single i 1) j = 0)
    (hw_inf : Tendsto w (cocompact E3) (𝓝 0)) :
    ∀ x : E3, a ≤ ‖x‖ → w x = 0 := by
  let Ω : Set E3 := {x : E3 | a < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hw_Ω : ContDiffOn ℝ ∞ w Ω := hw_c.mono fun x (hx : a < ‖x‖) => le_of_lt hx
  -- Step 1: All second partial derivatives of `w` vanish on `Ω`!
  have hsec_zero : ∀ x ∈ Ω, ∀ i j k : Fin 3,
      fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => w z i) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single k 1) = 0 := by
    intro x hx i j k
    have hΩx := hΩ_open.mem_nhds hx
    have hw_c2 : ContDiffAt ℝ 2 w x := (hw_Ω.contDiffAt hΩx).of_le (by decide)
    have hp : ∀ r s t : Fin 3,
        fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => w z r) y (EuclideanSpace.single s 1)) x
          (EuclideanSpace.single t 1) +
        fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => w z s) y (EuclideanSpace.single r 1)) x
          (EuclideanSpace.single t 1) = 0 := fun r s t => by
      have hzero : (fun y : E3 => fderiv ℝ (fun z => w z r) y (EuclideanSpace.single s 1) +
          fderiv ℝ (fun z => w z s) y (EuclideanSpace.single r 1)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hΩx] with y hy
        have hwy : DifferentiableAt ℝ w y :=
          (hw_Ω.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt (by decide)
        simpa [fderiv_coord_E3 hwy] using hkilling y hy r s
      have hd1 : DifferentiableAt ℝ (fun y : E3 =>
          fderiv ℝ (fun z => w z r) y (EuclideanSpace.single s 1)) x :=
        ((((EuclideanSpace.proj r : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
          hw_c2).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
          (differentiableAt_const _)
      have hd2 : DifferentiableAt ℝ (fun y : E3 =>
          fderiv ℝ (fun z => w z s) y (EuclideanSpace.single r 1)) x :=
        ((((EuclideanSpace.proj s : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
          hw_c2).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
          (differentiableAt_const _)
      have h0 := congr_arg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single t 1))
        ((hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv.symm.trans
          (hzero.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))))
      simpa [add_apply] using h0
    have hcomm : ∀ r s t : Fin 3,
        fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => w z r) y (EuclideanSpace.single s 1)) x
          (EuclideanSpace.single t 1) =
        fderiv ℝ (fun y : E3 => fderiv ℝ (fun z => w z r) y (EuclideanSpace.single t 1)) x
          (EuclideanSpace.single s 1) := fun r s t =>
      pderiv_comm_E3 ((EuclideanSpace.proj r : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hw_c2) t s
    have h1 := hp i j k
    have h2 := hp j k i
    have h3 := hp k i j
    have c1 := hcomm j k i
    have c2 := hcomm k i j
    have c3 := hcomm i j k
    linarith
  -- Step 2: Along the outward ray `t ↦ (1 + t) • x` (`t ≥ 0`), `w((1 + t) • x) i` is affine & → 0,
  -- hence `0`!
  have hw_Ω_zero : ∀ x : E3, a < ‖x‖ → w x = 0 := by
    intro x hx
    ext i
    let γ : ℝ → E3 := fun t => (1 + t) • x
    let g : ℝ → ℝ := fun t => w (γ t) i
    let g' : ℝ → ℝ :=
      fun t => ∑ j : Fin 3, fderiv ℝ (fun z => w z i) (γ t) (EuclideanSpace.single j 1) * x j
    have hγ_Ω : ∀ t : ℝ, 0 ≤ t → γ t ∈ Ω := fun t ht => by
      change a < ‖(1 + t) • x‖
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t := fun t ht => by
      have hwi_d : HasFDerivAt (fun z : E3 => w z i) (fderiv ℝ (fun z => w z i) (γ t)) (γ t) :=
        ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).differentiableAt.comp (γ t)
          ((hw_Ω.contDiffAt (hΩ_open.mem_nhds (hγ_Ω t ht))).differentiableAt
            (by decide))).hasFDerivAt
      have hγ_d : HasDerivAt γ x t := by
        simpa [γ] using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).smul_const x
      have hcomp := hwi_d.comp_hasDerivAt t hγ_d
      have hx_exp : x = ∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply]; fin_cases k <;> simp
      have heq : fderiv ℝ (fun z => w z i) (γ t) x = g' t := by
        conv_lhs => arg 2; rw [hx_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul]; simp [smul_eq_mul]; ring
      rw [heq] at hcomp
      exact hcomp
    have hg'_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g' 0 t := fun t ht => by
      have hγ_d : HasDerivAt γ x t := by
        simpa [γ] using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).smul_const x
      have hhw2 : ContDiffAt ℝ 2 w (γ t) :=
        (hw_Ω.contDiffAt (hΩ_open.mem_nhds (hγ_Ω t ht))).of_le (by decide)
      have hterm : ∀ j : Fin 3, HasDerivAt
          (fun u : ℝ => fderiv ℝ (fun z => w z i) (γ u) (EuclideanSpace.single j 1) * x j) 0 t :=
        fun j => by
          have hd : DifferentiableAt ℝ (fun y : E3 =>
              fderiv ℝ (fun z => w z i) y (EuclideanSpace.single j 1)) (γ t) :=
            ((((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp (γ t)
              hhw2).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
              (differentiableAt_const _)
          have hcomp := (hd.hasFDerivAt.comp_hasDerivAt t hγ_d).mul_const (x j)
          have hval0 : fderiv ℝ (fun y : E3 =>
              fderiv ℝ (fun z => w z i) y (EuclideanSpace.single j 1)) (γ t) x = 0 := by
            have hx_exp : x = ∑ k : Fin 3, x k • EuclideanSpace.single k (1 : ℝ) := by
              ext l; simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                EuclideanSpace.single, PiLp.single_apply]; fin_cases l <;> simp
            conv_lhs => arg 2; rw [hx_exp]
            rw [map_sum]
            refine Finset.sum_eq_zero fun k _ => by
              rw [map_smul, hsec_zero (γ t) (hγ_Ω t ht) i j k, smul_zero]
          rw [hval0, zero_mul] at hcomp
          exact hcomp
      change HasDerivAt (fun u : ℝ => ∑ j : Fin 3,
        fderiv ℝ (fun z => w z i) (γ u) (EuclideanSpace.single j 1) * x j) 0 t
      simp_rw [Fin.sum_univ_three]
      convert ((hterm 0).add (hterm 1)).add (hterm 2) using 1
      ring
    -- `g' t = g' 0` for all `t ≥ 0` by MVT
    have hg'_const : ∀ t : ℝ, 0 ≤ t → g' t = g' 0 := fun t ht => by
      rcases eq_or_lt_of_le ht with rfl | htpos
      · rfl
      · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g' htpos
          (fun u hu => (hg'_deriv u hu.1).continuousAt.continuousWithinAt)
          (fun u hu => (hg'_deriv u hu.1.le).differentiableAt.differentiableWithinAt)
        rw [(hg'_deriv c hc.1.le).deriv] at hslope
        have hnum := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr htpos.ne')
        linarith
    -- Hence `g t = g 0 + t * g' 0` for all `t ≥ 0` by MVT on `t ↦ g t - t * g' 0`
    have hg_aff : ∀ t : ℝ, 0 ≤ t → g t = g 0 + t * g' 0 := fun t ht => by
      rcases eq_or_lt_of_le ht with rfl | htpos
      · ring
      · let h : ℝ → ℝ := fun u => g u - u * g' 0
        have hh_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt h 0 u := fun u hu => by
          have h1 := (hg_deriv u hu).sub ((hasDerivAt_id u).mul_const (g' 0))
          rw [hg'_const u hu, one_mul, sub_self] at h1
          exact h1
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h htpos
          (fun u hu => (hh_d u hu.1).continuousAt.continuousWithinAt)
          (fun u hu => (hh_d u hu.1.le).differentiableAt.differentiableWithinAt)
        rw [(hh_d c hc.1.le).deriv] at hslope
        have hnum := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr htpos.ne')
        dsimp only [h] at hnum; linarith
    -- `g t → 0` as `t → ∞`, forcing `g' 0 = 0` and `g 0 = 0`!
    have hg_tend : Tendsto g atTop (𝓝 0) := by
      have hγ_co : Tendsto γ atTop (cocompact E3) := by
        rw [Filter.cocompact, Filter.tendsto_iInf]
        intro K
        rw [Filter.tendsto_iInf]
        intro hK
        rw [Filter.tendsto_principal]
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
        filter_upwards [eventually_gt_atTop (max 0 (R / ‖x‖))] with t ht
        intro hmem
        have hle : ‖γ t‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
        have htR : R / ‖x‖ < t := lt_of_le_of_lt (le_max_right _ _) ht
        have hnorm : ‖γ t‖ = (1 + t) * ‖x‖ := by
          dsimp only [γ]; rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        have hlt : R < t * ‖x‖ := (div_lt_iff₀ (lt_trans ha hx)).mp htR
        nlinarith [lt_trans ha hx]
      have hw_t := hw_inf.comp hγ_co
      have hproj : Tendsto (fun v : E3 => v i) (𝓝 (0 : E3)) (𝓝 (0 : ℝ)) := by
        simpa using (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.tendsto (0 : E3)
      exact hproj.comp hw_t
    have hg'0 : g' 0 = 0 := by
      by_contra hne
      have hdiv : Tendsto (fun t : ℝ => g t / t) atTop (𝓝 0) := by
        have h1 := hg_tend.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_id)
        simpa [div_eq_mul_inv] using h1
      have hdiv2 : Tendsto (fun t : ℝ => g t / t) atTop (𝓝 (g' 0)) := by
        have h0 : Tendsto (fun t : ℝ => g 0 / t + g' 0) atTop (𝓝 (0 + g' 0)) :=
          (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
        rw [zero_add] at h0
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hg_aff t ht.le]; field_simp [ht.ne']
      exact hne (tendsto_nhds_unique hdiv2 hdiv)
    have hg0_tend : Tendsto g atTop (𝓝 (g 0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hg_aff t ht, hg'0, mul_zero, add_zero]
    have hg0 : g 0 = 0 := tendsto_nhds_unique hg0_tend hg_tend
    simpa [g, γ] using hg0
  -- Step 3: Extend `w x = 0` from `Ω` to `K = {x | a ≤ ‖x‖}` by continuity along `(1 + 1/(n+1)) •
  -- x`
  intro x hx
  have hseq_tend : Tendsto (fun n : ℕ =>
    (1 + (1 : ℝ) / (n + 1 : ℝ)) • x) atTop (𝓝[{y : E3 | a ≤ ‖y‖}] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1
      simpa using h1.smul_const x
    · change a ≤ ‖(1 + (1 : ℝ) / (n + 1 : ℝ)) • x‖
      have hpos : 0 < (1 : ℝ) / (n + 1 : ℝ) := by positivity
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [lt_of_lt_of_le ha hx]
  have hw_tend : Tendsto (fun n : ℕ => w ((1 + (1 : ℝ) / (n + 1 : ℝ)) • x)) atTop (𝓝 (w x)) :=
    (hw_c.continuousOn x hx).tendsto.comp hseq_tend
  have hw_zero_seq : ∀ n : ℕ, w ((1 + (1 : ℝ) / (n + 1 : ℝ)) • x) = 0 := fun n =>
    hw_Ω_zero _ (by
      have hpos : 0 < (1 : ℝ) / (n + 1 : ℝ) := by positivity
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [lt_of_lt_of_le ha hx])
  simp_rw [hw_zero_seq] at hw_tend
  exact tendsto_nhds_unique hw_tend tendsto_const_nhds

private lemma einstein_unique_sol {η a : ℝ} (hη : 0 < η) (ha : 0 < a)
    {w : E3 → E3} {q : E3 → ℝ}
    (hw_c : ContDiffOn ℝ ∞ w {x : E3 | a ≤ ‖x‖})
    (hq_c : ContDiffOn ℝ ∞ q {x : E3 | a ≤ ‖x‖})
    (hstokes : ∀ x : E3, a < ‖x‖ →
      η • Δ w x = gradient q x ∧ ∑ i : Fin 3, fderiv ℝ w x (EuclideanSpace.single i 1) i = 0)
    (hrigid : ∃ U W : Fin 3 → ℝ, ∀ x : E3, ‖x‖ = a →
      (w x : Fin 3 → ℝ) = U + W ⨯₃ (x : Fin 3 → ℝ))
    (hw_inf : Tendsto w (cocompact E3) (𝓝 0))
    (hq_inf : Tendsto q (cocompact E3) (𝓝 0))
    (hforce : let K : Set E3 := {x | a ≤ ‖x‖}
      let stress : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
        -(q x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          η • (Matrix.of fun i j => fderivWithin ℝ w K x (EuclideanSpace.single j 1) i +
            fderivWithin ℝ w K x (EuclideanSpace.single i 1) j)
      a ^ 2 • ∫ θ : sphere (0 : E3) 1,
        (stress (a • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) ∂σ₁ = 0)
    (htorque : let K : Set E3 := {x | a ≤ ‖x‖}
      let stress : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
        -(q x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          η • (Matrix.of fun i j => fderivWithin ℝ w K x (EuclideanSpace.single j 1) i +
            fderivWithin ℝ w K x (EuclideanSpace.single i 1) j)
      a ^ 2 • ∫ θ : sphere (0 : E3) 1,
        ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃
          (stress (a • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ))) ∂σ₁ = 0) :
    (∀ x : E3, a ≤ ‖x‖ → w x = 0) ∧ (∀ x : E3, a ≤ ‖x‖ → q x = 0) := by
  have hkilling :=
    cutoff_energy_vanishes hη ha hw_c hq_c hstokes hrigid hw_inf hq_inf hforce htorque
  have hw0 := killing_field_eq_zero_of_tendsto_zero ha hw_c hkilling hw_inf
  refine ⟨hw0, ?_⟩
  -- Since `w ≡ 0` on `Ω`, `gradient q = η • Δ w = 0` on `Ω`, hence `q` is constant along rays →
  -- `0`!
  let Ω : Set E3 := {x : E3 | a < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hq_Ω : ContDiffOn ℝ ∞ q Ω := hq_c.mono fun x (hx : a < ‖x‖) => le_of_lt hx
  have hq_Ω_zero : ∀ x : E3, a < ‖x‖ → q x = 0 := by
    intro x hx
    let γ : ℝ → E3 := fun t => (1 + t) • x
    have hγ_Ω : ∀ t : ℝ, 0 ≤ t → γ t ∈ Ω := fun t ht => by
      change a < ‖(1 + t) • x‖
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    have hderiv0 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun u : ℝ => q (γ u)) 0 t := fun t ht => by
      have hΩt := hΩ_open.mem_nhds (hγ_Ω t ht)
      have hq_fd : HasFDerivAt q (fderiv ℝ q (γ t)) (γ t) :=
        ((hq_Ω.contDiffAt hΩt).differentiableAt (by decide)).hasFDerivAt
      have hγ_d : HasDerivAt γ x t := by
        simpa [γ] using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).smul_const x
      have hcomp := hq_fd.comp_hasDerivAt t hγ_d
      have hgrad0 : gradient q (γ t) = 0 := by
        have hw_ev : w =ᶠ[𝓝 (γ t)] fun _ => (0 : E3) :=
          Filter.eventually_of_mem hΩt fun y hy => hw0 y (le_of_lt hy)
        have hΔ0 : Δ w (γ t) = 0 := by
          rw [(InnerProductSpace.laplacian_congr_nhds hw_ev).self_of_nhds,
            InnerProductSpace.laplacian_const]; rfl
        rw [← (hstokes (γ t) (hγ_Ω t ht)).1, hΔ0, smul_zero]
      have hfd0 : fderiv ℝ q (γ t) x = 0 := by
        rw [← inner_gradient_left, hgrad0, inner_zero_left]
      rw [hfd0] at hcomp
      exact hcomp
    have hconst : ∀ t : ℝ, 0 ≤ t → q (γ t) = q x := fun t ht => by
      rcases eq_or_lt_of_le ht with rfl | htpos
      · simp [γ]
      · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun u => q (γ u)) htpos
          (fun u hu => (hderiv0 u hu.1).continuousAt.continuousWithinAt)
          (fun u hu => (hderiv0 u hu.1.le).differentiableAt.differentiableWithinAt)
        rw [(hderiv0 c hc.1.le).deriv] at hslope
        have hnum := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr htpos.ne')
        simp only [γ, add_zero, one_smul] at hnum; linarith
    have hq_tend : Tendsto (fun t : ℝ => q (γ t)) atTop (𝓝 0) := by
      have hγ_co : Tendsto γ atTop (cocompact E3) := by
        rw [Filter.cocompact, Filter.tendsto_iInf]
        intro K
        rw [Filter.tendsto_iInf]
        intro hK
        rw [Filter.tendsto_principal]
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
        filter_upwards [eventually_gt_atTop (max 0 (R / ‖x‖))] with t ht
        intro hmem
        have hle : ‖γ t‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
        have htR : R / ‖x‖ < t := lt_of_le_of_lt (le_max_right _ _) ht
        have hnorm : ‖γ t‖ = (1 + t) * ‖x‖ := by
          dsimp only [γ]; rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        have hlt : R < t * ‖x‖ := (div_lt_iff₀ (lt_trans ha hx)).mp htR
        nlinarith [lt_trans ha hx]
      exact hq_inf.comp hγ_co
    have hq_const_tend : Tendsto (fun t : ℝ => q (γ t)) atTop (𝓝 (q x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hconst t ht).symm
    exact tendsto_nhds_unique hq_const_tend hq_tend
  intro x hx
  have hseq_tend : Tendsto (fun n : ℕ =>
    (1 + (1 : ℝ) / (n + 1 : ℝ)) • x) atTop (𝓝[{y : E3 | a ≤ ‖y‖}] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1
      simpa using h1.smul_const x
    · change a ≤ ‖(1 + (1 : ℝ) / (n + 1 : ℝ)) • x‖
      have hpos : 0 < (1 : ℝ) / (n + 1 : ℝ) := by positivity
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [lt_of_lt_of_le ha hx]
  have hq_tend : Tendsto (fun n : ℕ => q ((1 + (1 : ℝ) / (n + 1 : ℝ)) • x)) atTop (𝓝 (q x)) :=
    (hq_c.continuousOn x hx).tendsto.comp hseq_tend
  have hq_zero_seq : ∀ n : ℕ, q ((1 + (1 : ℝ) / (n + 1 : ℝ)) • x) = 0 := fun n =>
    hq_Ω_zero _ (by
      have hpos : 0 < (1 : ℝ) / (n + 1 : ℝ) := by positivity
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [lt_of_lt_of_le ha hx])
  simp_rw [hq_zero_seq] at hq_tend
  exact tendsto_nhds_unique hq_tend tendsto_const_nhds

end Helpers

/-! ### Section 5: Main Theorem -/

/-- Let `η > 0`, `a > 0` and let `E` be a real symmetric `3 × 3` matrix with `trace E = 0`. In
`ℝ³ = EuclideanSpace ℝ (Fin 3)` let `Ω = {x | a < ‖x‖}` be the liquid region outside a sphere of
radius `a`, with closure `K = {x | a ≤ ‖x‖}`. A pair of a velocity `u : ℝ³ → ℝ³` and a pressure
`p : ℝ³ → ℝ` is called a solution when:

* `u` and `p` are smooth on `K` (`ContDiffOn ℝ ∞`), with derivatives on `K` taken within `K`;
* the Stokes equations `η • Δ u = ∇p` and `∇ · u = ∑ i, ∂ᵢ uᵢ = 0` hold on `Ω`;
* no slip on a rigid sphere: `u x = U + W ⨯₃ x` on `‖x‖ = a` for some constant vectors `U`, `W`;
* `u x - E x → 0` and `p x → 0` as `‖x‖ → ∞` (along `cocompact`);
* the sphere is force-free and torque-free: `∫ σ n dS = 0` and `∫ x ⨯₃ σ n dS = 0` over
  `‖x‖ = a`, where `σ = -p • 1 + η • (∇u + ∇uᵀ)` with `(∇u) i j = ∂ⱼ uᵢ`, and `n = x / a` is the
  normal pointing into the liquid.

Surface integrals over `‖x‖ = a` are written as `a ^ 2` times integrals over the unit sphere,
with `x = a • θ` and `n = θ` for `θ` on the unit sphere, against `σ₁ = volume.toSphere`. This is
the surface-area measure of the unit sphere: Mathlib's `Measure.toSphere` carries the factor
`dim ℝ³ = 3`, so `Measure.toSphere_apply_univ` gives total mass
`σ₁ univ = 3 * volume (ball 0 1) = 3 * (4 * π / 3) = 4 * π`, and `a ^ 2 • σ₁` (transported by
`θ ↦ a • θ`) is the surface measure `dS` on `‖x‖ = a`; no further factor is inserted. The
stresslet of a solution is `S = ∫ (½ (x (σ n)ᵀ + (σ n) xᵀ) - ⅓ (x ⬝ᵥ σ n) • 1) dS` over
`‖x‖ = a`. Then:

1. the solution exists (the explicit solution of the sources) and is unique on `K`;
2. every solution moves rigidly with `U = 0` and `W = 0`;
3. its stresslet is `S = (20 * π / 3 * η * a ^ 3) • E`;
4. (dilute closure) if `E ≠ 0`, `ν ≥ 0` is a number density and `φ = 4 / 3 * π * a ^ 3 * ν`, then
   any `η_eff` whose deviatoric bulk stress `Σ' = (2 * η_eff) • E` obeys the dilute closure
   `Σ' = (2 * η) • E + ν • S` is `η_eff = η * (1 + 5 / 2 * φ)`.

The closure is a modelling assumption that neglects interactions between spheres; it is taken
as a hypothesis and not derived.

Sources: A. Einstein, *Eine neue Bestimmung der Moleküldimensionen*, Ann. Phys. 324 (1906)
289–306, with the correction in Ann. Phys. 339 (1911) 591–592; G. K. Batchelor, *The stress system
in a suspension of force-free particles*, J. Fluid Mech. 41 (1970) 545–570; B. M. Haines and
A. L. Mazzucato, *A proof of Einstein's effective viscosity for a dilute suspension of spheres*,
SIAM J. Math. Anal. 44 (2012) 2120–2145, Section 1 and eqs. (3.3)–(3.5); M. Duerinckx and
A. Gloria, *On Einstein's Effective Viscosity Formula*, Mem. Eur. Math. Soc. 7 (2023),
Sections 1.1 and 2.6 and eq. (1.5). -/
public theorem einstein_effective_viscosity {η a : ℝ} (hη : 0 < η) (ha : 0 < a)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.IsSymm) (htr : E.trace = 0) :
    let K : Set (EuclideanSpace ℝ (Fin 3)) := {x | a ≤ ‖x‖}
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := {x | a < ‖x‖}
    -- surface-area measure on the unit sphere, total mass `4 * π` (`Measure.toSphere_apply_univ`)
    let σ₁ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    let stress : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun u p x => -(p x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        η • (Matrix.of fun i j => fderivWithin ℝ u K x (EuclideanSpace.single j 1) i +
          fderivWithin ℝ u K x (EuclideanSpace.single i 1) j)
    let traction : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3) → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Fin 3 → ℝ :=
      fun u p θ => stress u p (a • (↑θ : EuclideanSpace ℝ (Fin 3))) *ᵥ
        ((↑θ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)
    let IsSol : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3) → ℝ) → Prop := fun u p =>
      ContDiffOn ℝ ∞ u K ∧ ContDiffOn ℝ ∞ p K ∧
        (∀ x ∈ Ω, η • Δ u x = gradient p x ∧
          ∑ i, fderiv ℝ u x (EuclideanSpace.single i 1) i = 0) ∧
        (∃ U W : Fin 3 → ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = a →
          (u x : Fin 3 → ℝ) = U + W ⨯₃ (x : Fin 3 → ℝ)) ∧
        Tendsto (fun x => u x - toEuclideanLin E x) (cocompact _) (𝓝 0) ∧
        Tendsto p (cocompact _) (𝓝 0) ∧
        a ^ 2 • ∫ θ, traction u p θ ∂σ₁ = 0 ∧
        a ^ 2 • ∫ θ, ((a • ((↑θ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)) ⨯₃ traction u p θ) ∂σ₁ =
          0
    let stresslet : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3) → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun u p =>
      Matrix.of fun i j => a ^ 2 * ∫ θ, (let x : Fin 3 → ℝ :=
          a • ((↑θ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)
        (x i * traction u p θ j + traction u p θ i * x j) / 2 -
          (x ⬝ᵥ traction u p θ) / 3 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ∂σ₁
    (∃ u p, IsSol u p) ∧
    (∀ u p u' p', IsSol u p → IsSol u' p' → EqOn u u' K ∧ EqOn p p' K) ∧
    ∀ u p, IsSol u p →
      (∀ U W : Fin 3 → ℝ, (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = a →
          (u x : Fin 3 → ℝ) = U + W ⨯₃ (x : Fin 3 → ℝ)) → U = 0 ∧ W = 0) ∧
        stresslet u p = (20 * π / 3 * η * a ^ 3) • E ∧
        (E ≠ 0 → ∀ ν : ℝ, 0 ≤ ν → let φ := 4 / 3 * π * a ^ 3 * ν
          ∀ (η_eff : ℝ) (Sdev : Matrix (Fin 3) (Fin 3) ℝ), Sdev = (2 * η_eff) • E →
            Sdev = (2 * η) • E + ν • stresslet u p → η_eff = η * (1 + 5 / 2 * φ)) := by
  intro K Ω σ₁ stress traction IsSol stresslet
  -- 1. Existence: `(einsteinU a E, einsteinP η a E)` satisfies `IsSol`
  have hEx : IsSol (einsteinU a E) (einsteinP η a E) := by
    have htrac : ∀ θ : sphere (0 : E3) 1,
        traction (einsteinU a E) (einsteinP η a E) θ =
        (5 * η) • (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) := fun θ =>
      traction_einsteinU_eq ha E hE θ
    refine ⟨contDiffOn_einsteinU ha E, contDiffOn_einsteinP ha E, ?_, ?_,
      tendsto_einsteinU_sub_cocompact a E, tendsto_einsteinP_cocompact η a E, ?_, ?_⟩
    · intro x hx
      have hxne : x ≠ 0 := norm_pos_iff.mp (lt_trans ha hx)
      exact ⟨laplacian_einsteinU_eq_grad_einsteinP η a E hE htr hxne,
        div_einsteinU_eq_zero a E hE htr hxne⟩
    · refine ⟨0, 0, fun x hx => ?_⟩
      simp [einsteinU_eq_zero_on_sphere ha E hx]
    · simp_rw [htrac]; exact force_einsteinU_eq_zero E
    · simp_rw [htrac]; exact torque_einsteinU_eq_zero E hE
  -- 2. Uniqueness on `K`
  have hUniq : ∀ u p u' p', IsSol u p → IsSol u' p' → EqOn u u' K ∧ EqOn p p' K := by
    intro u p u' p' hu hu'
    rcases hu with ⟨hu_c, hp_c, hu_st, ⟨U, W, hu_rg⟩, hu_inf, hp_inf, hu_f, hu_t⟩
    rcases hu' with ⟨hu'_c, hp'_c, hu'_st, ⟨U', W', hu'_rg⟩, hu'_inf, hp'_inf, hu'_f, hu'_t⟩
    let w : E3 → E3 := fun x => u x - u' x
    let q : E3 → ℝ := fun x => p x - p' x
    have hw_c : ContDiffOn ℝ ∞ w K := hu_c.sub hu'_c
    have hq_c : ContDiffOn ℝ ∞ q K := hp_c.sub hp'_c
    have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
    have hstokes_w : ∀ x : E3, a < ‖x‖ →
        η • Δ w x = gradient q x ∧ ∑ i : Fin 3, fderiv ℝ w x (EuclideanSpace.single i 1) i = 0 := by
      intro x hx
      have hΩx := hΩ_open.mem_nhds hx
      have hu2 : ContDiffAt ℝ 2 u x :=
        ((hu_c.mono (t := Ω) fun y hy => show a ≤ ‖y‖ from le_of_lt hy).contDiffAt hΩx).of_le
          (by decide)
      have hu'2 : ContDiffAt ℝ 2 u' x :=
        ((hu'_c.mono (t := Ω) fun y hy => show a ≤ ‖y‖ from le_of_lt hy).contDiffAt hΩx).of_le
          (by decide)
      have hp1 : DifferentiableAt ℝ p x :=
        ((hp_c.mono (t := Ω) fun y hy => show a ≤ ‖y‖ from le_of_lt hy).contDiffAt
          hΩx).differentiableAt (by decide)
      have hp'1 : DifferentiableAt ℝ p' x :=
        ((hp'_c.mono (t := Ω) fun y hy => show a ≤ ‖y‖ from le_of_lt hy).contDiffAt
          hΩx).differentiableAt (by decide)
      constructor
      · ext i
        rw [PiLp.smul_apply, smul_eq_mul, laplacian_apply_E3 (hu2.sub hu'2) i, gradient_apply_E3 i]
        have hwi : (fun y : E3 => w y i) = fun y => u y i + (-1 : ℝ) * u' y i := by
          ext y; simp [w]; ring
        have hui2 : ContDiffAt ℝ 2 (fun y : E3 => u y i) x :=
          (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hu2
        have hu'i2 : ContDiffAt ℝ 2 (fun y : E3 => u' y i) x :=
          (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hu'2
        rw [hwi, laplacian_add_E3 hui2 (contDiffAt_const.mul hu'i2),
          laplacian_const_mul_E3 (-1) hu'i2]
        have hfd_q : fderiv ℝ q x (EuclideanSpace.single i 1) =
            gradient p x i - gradient p' x i := by
          change fderiv ℝ (fun y => p y - p' y) x (EuclideanSpace.single i 1) = _
          rw [fderiv_fun_sub hp1 hp'1, sub_apply, gradient_apply_E3 i, gradient_apply_E3 i]
        rw [hfd_q]
        have h1 := congr_arg (fun v : E3 => v i) (hu_st x hx).1
        have h2 := congr_arg (fun v : E3 => v i) (hu'_st x hx).1
        rw [PiLp.smul_apply, smul_eq_mul, laplacian_apply_E3 hu2 i] at h1
        rw [PiLp.smul_apply, smul_eq_mul, laplacian_apply_E3 hu'2 i] at h2
        linarith
      · have hfd_w : fderiv ℝ w x = fderiv ℝ u x - fderiv ℝ u' x :=
          fderiv_fun_sub (hu2.differentiableAt (by decide)) (hu'2.differentiableAt (by decide))
        rw [hfd_w]
        simp only [sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib, (hu_st x hx).2,
          (hu'_st x hx).2, sub_self]
    have hrigid_w : ∃ U0 W0 : Fin 3 → ℝ, ∀ x : E3, ‖x‖ = a →
        (w x : Fin 3 → ℝ) = U0 + W0 ⨯₃ (x : Fin 3 → ℝ) := by
      refine ⟨U - U', W - W', fun x hx => ?_⟩
      ext i
      have h1 := congr_fun (hu_rg x hx) i
      have h2 := congr_fun (hu'_rg x hx) i
      simp only [w, PiLp.sub_apply, Pi.add_apply, Pi.sub_apply, map_sub, LinearMap.sub_apply]
      simp only [Pi.add_apply] at h1 h2
      linarith
    have hw_inf : Tendsto w (cocompact E3) (𝓝 0) := by
      have heq : w = fun x => (u x - toEuclideanLin E x) - (u' x - toEuclideanLin E x) := by
        ext x; simp [w]
      rw [heq]; simpa using hu_inf.sub hu'_inf
    have hq_inf : Tendsto q (cocompact E3) (𝓝 0) := by simpa using hp_inf.sub hp'_inf
    -- Linearity of `traction` on `S²` (via `fderivWithin_fun_sub` on `K`)
    have htrac_sub : ∀ θ : sphere (0 : E3) 1,
        traction w q θ = traction u p θ - traction u' p' θ := fun θ => by
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hxK : a • (↑θ : E3) ∈ K := by
        change a ≤ ‖a • (↑θ : E3)‖; rw [norm_smul, Real.norm_of_nonneg ha.le, hθ, mul_one]
      have hud := (uniqueDiffOn_exterior ha) _ hxK
      have hfd_sub : fderivWithin ℝ w K (a • (↑θ : E3)) =
          fderivWithin ℝ u K (a • (↑θ : E3)) - fderivWithin ℝ u' K (a • (↑θ : E3)) :=
        fderivWithin_fun_sub hud ((hu_c _ hxK).differentiableWithinAt (by decide))
          ((hu'_c _ hxK).differentiableWithinAt (by decide))
      ext i
      simp only [traction, stress, hfd_sub, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Pi.sub_apply,
        sub_apply, PiLp.sub_apply, q]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have htrac_cont_of : ∀ (v : E3 → E3) (r : E3 → ℝ), ContDiffOn ℝ ∞ v K → ContDiffOn ℝ ∞ r K →
        Continuous (traction v r) := fun v r hv hr => by
      have hfd_c : ContinuousOn (fderivWithin ℝ v K) K :=
        hv.continuousOn_fderivWithin (uniqueDiffOn_exterior ha) (by decide)
      rw [continuous_pi_iff]
      intro i
      have hmap : Continuous (fun θ : sphere (0 : E3) 1 => a • (↑θ : E3)) := by fun_prop
      have hmaps : ∀ θ : sphere (0 : E3) 1, a • (↑θ : E3) ∈ K := fun θ => by
        have hθ : ‖(↑θ : E3)‖ = 1 := by simp
        change a ≤ ‖a • (↑θ : E3)‖; rw [norm_smul, Real.norm_of_nonneg ha.le, hθ, mul_one]
      have hterm : ∀ j : Fin 3, Continuous (fun θ : sphere (0 : E3) 1 =>
          stress v r (a • (↑θ : E3)) i j * (↑θ : E3) j) := fun j => by
        have hσ_ij : ContinuousOn (fun x : E3 => stress v r x i j) K := by
          have heq : (fun x : E3 => stress v r x i j) = fun x : E3 =>
              -r x * (if i = j then (1 : ℝ) else 0) +
              η * (fderivWithin ℝ v K x (EuclideanSpace.single j 1) i +
                fderivWithin ℝ v K x (EuclideanSpace.single i 1) j) := by
            ext x
            simp only [stress, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
              Matrix.one_apply, smul_eq_mul]
          rw [heq]
          exact (hr.continuousOn.neg.mul continuousOn_const).add
            (continuousOn_const.mul (ContinuousOn.add
              ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
                ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j
                  1)).continuous.comp_continuousOn
                  hfd_c))
              ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
                ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i
                  1)).continuous.comp_continuousOn
                  hfd_c))))
        exact (hσ_ij.comp_continuous hmap hmaps).mul
          ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
      change Continuous (fun θ : sphere (0 : E3) 1 =>
        ∑ j : Fin 3, stress v r (a • (↑θ : E3)) i j * (↑θ : E3) j)
      simp_rw [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    have hforce_w : a ^ 2 • ∫ θ : sphere (0 : E3) 1, traction w q θ ∂σ₁ = 0 := by
      simp_rw [htrac_sub]
      rw [integral_sub
        ((htrac_cont_of u p hu_c hp_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((htrac_cont_of u' p' hu'_c hp'_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
        smul_sub, hu_f, hu'_f, sub_self]
    have htorque_w : a ^ 2 • ∫ θ : sphere (0 : E3) 1,
        ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ traction w q θ) ∂σ₁ = 0 := by
      have hcross_sub : ∀ θ : sphere (0 : E3) 1,
          (a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ traction w q θ =
          ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ traction u p θ) -
          ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ traction u' p' θ) := fun θ => by
        rw [htrac_sub θ, map_sub]
      have hcross_cont : ∀ (v : E3 → E3) (r : E3 → ℝ), ContDiffOn ℝ ∞ v K → ContDiffOn ℝ ∞ r K →
          Continuous (fun θ : sphere (0 : E3) 1 =>
            (a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ traction v r θ) := fun v r hv hr => by
        have htc := htrac_cont_of v r hv hr
        rw [continuous_pi_iff]; intro i
        have hθc : ∀ j : Fin 3, Continuous (fun θ : sphere (0 : E3) 1 => (↑θ : E3) j) := fun j =>
          (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
        have htrc : ∀ j : Fin 3, Continuous (fun θ : sphere (0 : E3) 1 => traction v r θ j) :=
          fun j =>
          (continuous_apply j).comp htc
        fin_cases i <;>
        · simp only [cross_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue]
          exact ((continuous_const.mul (hθc _)).mul (htrc _)).sub
            ((continuous_const.mul (hθc _)).mul (htrc _))
      simp_rw [hcross_sub]
      rw [integral_sub
        ((hcross_cont u p hu_c hp_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hcross_cont u' p' hu'_c hp'_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
        smul_sub, hu_t, hu'_t, sub_self]
    have ⟨hw0, hq0⟩ := einstein_unique_sol hη ha hw_c hq_c hstokes_w hrigid_w hw_inf hq_inf
      hforce_w htorque_w
    exact ⟨fun x hx => sub_eq_zero.mp (hw0 x hx), fun x hx => sub_eq_zero.mp (hq0 x hx)⟩
  -- 3. Combine existence, uniqueness, rigid-body motion `U = 0, W = 0`, stresslet, and dilute
  -- closure!
  refine ⟨⟨einsteinU a E, einsteinP η a E, hEx⟩, hUniq, ?_⟩
  intro u p hu
  have ⟨heq_u, heq_p⟩ := hUniq u p (einsteinU a E) (einsteinP η a E) hu hEx
  refine ⟨?_, ?_, ?_⟩
  · -- Rigid motion: `U + W ⨯₃ x = 0` on `‖x‖ = a` implies `U = 0 ∧ W = 0`
    intro U W hUW
    have hzero_sph : ∀ x : E3, ‖x‖ = a → U + W ⨯₃ (x : Fin 3 → ℝ) = 0 := fun x hx => by
      have hxK : x ∈ K := by change a ≤ ‖x‖; rw [hx]
      rw [← hUW x hx, heq_u hxK, einsteinU_eq_zero_on_sphere ha E hx]; rfl
    have hU0 : U = 0 := by
      let x₀ : E3 := a • EuclideanSpace.single 0 1
      have hx₀ : ‖x₀‖ = a := by
        dsimp only [x₀]
        rw [norm_smul, Real.norm_of_nonneg ha.le, EuclideanSpace.single, PiLp.norm_single,
          norm_one, mul_one]
      have hpos := hzero_sph x₀ hx₀
      have hneg := hzero_sph (-x₀) (by rwa [norm_neg])
      ext i
      have h1 := congr_fun hpos i
      have h2 := congr_fun hneg i
      have hcr : (W ⨯₃ ((-x₀ : E3) : Fin 3 → ℝ)) i = -(W ⨯₃ (x₀ : Fin 3 → ℝ)) i := by
        have : ((-x₀ : E3) : Fin 3 → ℝ) = -(x₀ : Fin 3 → ℝ) := rfl
        rw [this, map_neg, Pi.neg_apply]
      simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
      rw [hcr] at h2
      linarith
    refine ⟨hU0, ?_⟩
    subst hU0
    have hW_cross : ∀ k : Fin 3,
      W ⨯₃ ((a • EuclideanSpace.single k (1 : ℝ) : E3) : Fin 3 → ℝ) = 0 :=
      fun k => by
        have hnk : ‖a • EuclideanSpace.single k (1 : ℝ)‖ = a := by
          rw [norm_smul, Real.norm_of_nonneg ha.le, EuclideanSpace.single, PiLp.norm_single,
            norm_one, mul_one]
        simpa using hzero_sph (a • EuclideanSpace.single k 1) hnk
    ext i
    fin_cases i
    · have h1 := congr_fun (hW_cross 1) 2
      simp only [cross_apply, Fin.isValue,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        Pi.zero_apply] at h1
      norm_num at h1; exact h1.resolve_right ha.ne'
    · have h0 := congr_fun (hW_cross 2) 0
      simp only [cross_apply, Fin.isValue, Matrix.cons_val_zero,
                PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        Pi.zero_apply] at h0
      norm_num at h0; exact h0.resolve_right ha.ne'
    · have h0 := congr_fun (hW_cross 0) 1
      simp only [cross_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one,
        PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        Pi.zero_apply] at h0
      norm_num at h0; exact h0.resolve_right ha.ne'
  · -- Stresslet equals `(20 * π / 3 * η * a ^ 3) • E`
    have htrac_eq : ∀ θ : sphere (0 : E3) 1,
        traction u p θ = (5 * η) • (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) := fun θ => by
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hxK : a • (↑θ : E3) ∈ K := by
        change a ≤ ‖a • (↑θ : E3)‖; rw [norm_smul, Real.norm_of_nonneg ha.le, hθ, mul_one]
      have hfd_eq : fderivWithin ℝ u K (a • (↑θ : E3)) =
          fderivWithin ℝ (einsteinU a E) K (a • (↑θ : E3)) :=
        fderivWithin_congr heq_u (heq_u hxK)
      have htr : traction u p θ = traction (einsteinU a E) (einsteinP η a E) θ := by
        simp only [traction, stress, heq_p hxK, hfd_eq]
      rw [htr]
      exact traction_einsteinU_eq ha E hE θ
    dsimp only [stresslet]
    simp_rw [htrac_eq]
    exact stresslet_einsteinU_eq E hE htr
  · -- Dilute closure: `η_eff = η * (1 + 5 / 2 * φ)`
    intro hE_ne ν _ φ η_eff Sdev hS1 hS2
    have htrac_eq : ∀ θ : sphere (0 : E3) 1,
        traction u p θ = (5 * η) • (E *ᵥ ((↑θ : E3) : Fin 3 → ℝ)) := fun θ => by
      have hθ : ‖(↑θ : E3)‖ = 1 := by simp
      have hxK : a • (↑θ : E3) ∈ K := by
        change a ≤ ‖a • (↑θ : E3)‖; rw [norm_smul, Real.norm_of_nonneg ha.le, hθ, mul_one]
      have hfd_eq : fderivWithin ℝ u K (a • (↑θ : E3)) =
          fderivWithin ℝ (einsteinU a E) K (a • (↑θ : E3)) :=
        fderivWithin_congr heq_u (heq_u hxK)
      have htr : traction u p θ = traction (einsteinU a E) (einsteinP η a E) θ := by
        simp only [traction, stress, heq_p hxK, hfd_eq]
      rw [htr]
      exact traction_einsteinU_eq ha E hE θ
    have hS_eq : stresslet u p = (20 * π / 3 * η * a ^ 3) • E := by
      dsimp only [stresslet]; simp_rw [htrac_eq]; exact stresslet_einsteinU_eq E hE htr
    rw [hS1, hS_eq, smul_smul, ← add_smul] at hS2
    have hcoef : (2 * η_eff - (2 * η + ν * (20 * π / 3 * η * a ^ 3))) • E = 0 := by
      rw [sub_smul, hS2, sub_self]
    have h0 : 2 * η_eff - (2 * η + ν * (20 * π / 3 * η * a ^ 3)) = 0 :=
      (smul_eq_zero.mp hcoef).resolve_right hE_ne
    dsimp only [φ]
    linarith

end WantedExt.Physics
