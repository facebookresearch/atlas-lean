/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Tensor estimates for localization

Use two independent copies to write squared Euclidean norms of moment tensors
as scalar integrals. We use **uncentred** second moments so that the entire
second moment matrix evolves by the same equation as the other expectations.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal RealInnerProductSpace

@[expose] public section
namespace MathlibExt.Probability.ThinShell

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {t : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Squared Hilbert–Schmidt norm of the uncentred second moment matrix. -/
noncomputable def secondMass (μ : Measure E) : ℝ :=
  ∑ i, ∑ j, (∫ x, x i * x j ∂μ) ^ 2

lemma secondMass_nonneg (μ : Measure E) : 0 ≤ secondMass μ := by
  unfold secondMass
  positivity

variable [IsProbabilityMeasure μ] {K : Set (EuclideanSpace ℝ (Fin n))}

private lemma int_pair (hk : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K)
    {f : E × E → ℝ} (hf : Continuous f) : Integrable f (μ.prod μ) := by
  have hi := hf.continuousOn.integrableOn_compact (μ := μ.prod μ) (hk.prod hk)
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem ha] at hi

private lemma pair_cauchy (hk : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K)
    {f g : E × E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ z, f z * g z ∂μ.prod μ ≤ √(∫ z, f z ^ 2 ∂μ.prod μ) * √(∫ z, g z ^ 2 ∂μ.prod μ) := by
  have hm {u : E × E → ℝ} (hu : Continuous u) : MemLp u (ENNReal.ofReal 2) (μ.prod μ) := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hu.aestronglyMeasurable]
    exact int_pair hk ha (hu.pow 2)
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hm hf) (hm hg)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  refine le_trans (integral_mono (int_pair hk ha (hf.mul hg))
    (int_pair hk ha (hf.abs.mul hg.abs)) fun z => ?_) h
  simpa only [Pi.mul_apply, abs_mul] using le_abs_self (f z * g z)

private noncomputable def dot (x y : E) : ℝ := ∑ i, x i * y i

private lemma tensor_sq (hk : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K) {ι : Type*} [Fintype ι]
    (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i)) :
    (∑ i, (∫ x, f i x ∂μ) ^ 2) = ∫ z, ∑ i, f i z.1 * f i z.2 ∂μ.prod μ := by
  rw [integral_finsetSum (f := fun i (z : E × E) => f i z.1 * f i z.2) _
    (fun i _ => int_pair hk ha (by fun_prop))]
  exact sum_congr rfl fun i _ => by rw [sq, ← integral_prod_mul]

private lemma secondMass_eq (hk : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K) :
    secondMass μ = ∫ z, dot z.1 z.2 ^ 2 ∂μ.prod μ := by
  have h := tensor_sq hk ha (fun (p : Fin n × Fin n) (x : E) => x p.1 * x p.2)
    (fun p => by fun_prop)
  simp only [Fintype.sum_prod_type] at h
  refine h.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
  dsimp only [dot]
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- For a compactly supported probability measure, the squared norm of the first moment
weighted by a continuous function is at most the function's second moment times the
Hilbert–Schmidt norm of the uncentred second moment matrix. -/
theorem weighted_firstMoment_sq_le (hk : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K)
    {f : E → ℝ} (hf : Continuous f) :
    (∑ i, (∫ x, x i * f x ∂μ) ^ 2) ≤ √(secondMass μ) * ∫ x, f x ^ 2 ∂μ := by
  rw [tensor_sq hk ha (fun i x => x i * f x) (fun i => by fun_prop), secondMass_eq hk ha]
  have he : (fun z : E × E => ∑ i, z.1 i * f z.1 * (z.2 i * f z.2)) =
      (fun z => dot z.1 z.2 * (f z.1 * f z.2)) := by
    funext z
    rw [dot, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  refine (pair_cauchy hk ha (f := fun z => dot z.1 z.2) (g := fun z => f z.1 * f z.2)
    (by unfold dot; fun_prop) (by fun_prop)).trans_eq ?_
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun x => f x ^ 2) (fun x => f x ^ 2), ← sq, Real.sqrt_sq
    (integral_nonneg (f := fun x => f x ^ 2) (μ := μ) fun x => sq_nonneg _)]

private lemma thirdMoment_eq (hk : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K) :
    (∑ i, ∑ j, ∑ k, (∫ x, x k * (x i * x j) ∂μ) ^ 2) =
      ∫ z, dot z.1 z.2 ^ 3 ∂μ.prod μ := by
  have h := tensor_sq hk ha (fun (p : Fin n × Fin n × Fin n) (x : E) =>
    x p.2.2 * (x p.1 * x p.2.1)) (fun p => by fun_prop)
  simp only [Fintype.sum_prod_type] at h
  refine h.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
  dsimp only [dot]
  rw [pow_succ, sq, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun k _ => by ring

private lemma dot_mid (x y z : E) :
    dot x z ^ 2 ≤ 8 * dot ((1 / 2 : ℝ) • (x + y)) z ^ 2 + 2 * dot y z ^ 2 := by
  have he : dot ((1 / 2 : ℝ) • (x + y)) z = (dot x z + dot y z) / 2 := by
    simp only [dot, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    change 1 / 2 * (x i + y i) * z i = _
    ring
  rw [he]
  nlinarith [sq_nonneg (dot x z + 2 * dot y z)]

private lemma dot_four (hk : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K)
    (hμ : MidpointBound μ t) (ht : 0 ≤ t) :
    (∫ z, (dot z.1 z.2 ^ 2) ^ 2 ∂μ.prod μ) ≤ (576 * secondMass μ) ^ 2 := by
  have hi {f : E → ℝ} (hf : Continuous f) : Integrable f μ := by
    have h := hf.continuousOn.integrableOn_compact (μ := μ) hk
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ha] at h
  let q (x : E) := ∫ y, dot y x ^ 2 ∂μ
  have hqc : Continuous q := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x y => dot y x ^ 2) (by unfold Function.uncurry dot; fun_prop) hk
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at hc
  have hq0 (x : E) : 0 ≤ q x := integral_nonneg fun _ => sq_nonneg _
  have hqm (x y : E) : q x ≤ 8 * q ((1 / 2 : ℝ) • (x + y)) + 2 * q y := by
    unfold q
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (hi (by unfold dot; fun_prop)) (hi (by unfold dot; fun_prop))]
    refine integral_mono (hi (by unfold dot; fun_prop)) (hi (by unfold dot; fun_prop)) ?_
    intro z
    have hsymm (u v : E) : dot u v = dot v u := sum_congr rfl fun _ _ => mul_comm _ _
    simpa only [hsymm x z, hsymm y z, hsymm ((1 / 2 : ℝ) • (x + y)) z] using dot_mid x y z
  have hq := hμ.integral_sq_le ht hqc hq0 (hi hqc) (hi (hqc.pow 2)) hqm
  have hinner (x : E) : (∫ y, (dot y x ^ 2) ^ 2 ∂μ) ≤ 576 * q x ^ 2 :=
    hμ.integral_sq_le ht (q := fun y => dot y x ^ 2) (by unfold dot; fun_prop)
      (fun _ => sq_nonneg _) (hi (by unfold dot; fun_prop)) (hi (by unfold dot; fun_prop))
      (fun a b => dot_mid a b x)
  have hi4 := int_pair hk ha (f := fun z => (dot z.1 z.2 ^ 2) ^ 2) (by unfold dot; fun_prop)
  rw [integral_prod_symm _ hi4, secondMass_eq hk ha,
    integral_prod_symm _ (int_pair hk ha (by unfold dot; fun_prop))]
  refine (integral_mono hi4.integral_prod_right ((hi (hqc.pow 2)).const_mul 576) hinner).trans ?_
  rw [integral_const_mul]
  change 576 * (∫ x, q x ^ 2 ∂μ) ≤ (576 * ∫ x, q x ∂μ) ^ 2
  linarith

private lemma thirdMoment_le (hk : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K)
    (hμ : MidpointBound μ t) (ht : 0 ≤ t) :
    (∑ i, ∑ j, ∑ k, (∫ x, x k * (x i * x j) ∂μ) ^ 2) ≤
      √(secondMass μ) * (576 * secondMass μ) := by
  rw [thirdMoment_eq hk ha]
  simp_rw [show ∀ x : ℝ, x ^ 3 = x * x ^ 2 by intro x; ring]
  refine (pair_cauchy hk ha (f := fun z => dot z.1 z.2) (g := fun z => dot z.1 z.2 ^ 2)
    (by unfold dot; fun_prop) (by unfold dot; fun_prop)).trans ?_
  rw [← secondMass_eq hk ha]
  exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr
    ⟨mul_nonneg (by norm_num) (secondMass_nonneg μ), dot_four hk ha hμ ht⟩) (sqrt_nonneg _)

/-- For a compactly supported probability measure satisfying the midpoint integral inequality
with nonnegative modulus, the sum of squares of covariances of coordinate products with
coordinates is at most `1154` times the cube of the Hilbert–Schmidt norm of the uncentred
second moment matrix. -/
theorem MidpointBound.sum_covariance_sq_le (hμ : MidpointBound μ t) (ht : 0 ≤ t)
    (hk : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K) :
    (∑ i, ∑ j, ∑ k, ((∫ x, x k * (x i * x j) ∂μ) -
      (∫ x, x i * x j ∂μ) * ∫ x, x k ∂μ) ^ 2) ≤ 1154 * √(secondMass μ) * secondMass μ := by
  have hm : (∑ k, (∫ x, x k ∂μ) ^ 2) ≤ √(secondMass μ) := by
    simpa using weighted_firstMoment_sq_le hk ha (f := fun _ => 1) continuous_const
  let B (i j : Fin n) := ∫ x, x i * x j ∂μ
  let U (i j k : Fin n) := ∫ x, x k * (x i * x j) ∂μ
  let m (k : Fin n) := ∫ x, x k ∂μ
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, (2 * U i j k ^ 2 + 2 * (B i j ^ 2 * m k ^ 2)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      change (U i j k - B i j * m k) ^ 2 ≤ _
      nlinarith [sq_nonneg (U i j k + B i j * m k)]
    _ = 2 * (∑ i, ∑ j, ∑ k, U i j k ^ 2) + 2 * (secondMass μ * ∑ k, m k ^ 2) := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, secondMass, B]
    _ ≤ _ := by
      have h₁ := thirdMoment_le hk ha hμ ht
      have h₂ := mul_le_mul_of_nonneg_left hm (secondMass_nonneg μ)
      unfold U m
      linarith

end MathlibExt.Probability.ThinShell
