/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.RademacherEnfloType.BiasedRademacher
public import MathlibExt.Analysis.RademacherEnfloType.Representation
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Completion

/-!
# The dimension-free Pisier inequality on the Hamming cube

If a real normed space $X$ satisfies the Rademacher type $p$ inequality with constant $K$ for
$p$-th powers, $1 \le p \le 2$, then every $f : \{-1, 1\}^n \to X$ satisfies
$$
\mathbb{E}\Bigl\|\frac{f(\varepsilon) - f(-\varepsilon)}{2}\Bigr\|^p
\le \Bigl(\frac{\pi}{\sqrt 2}\Bigr)^p K \sum_j \mathbb{E}\|D_j f(\varepsilon)\|^p .
$$
The proof applies Jensen's inequality to the representation of $f(x) - f(-x)$ as an integral
over $[0, \pi]$, substitutes $y = x\xi$, and applies the Rademacher type inequality for
normalized biased signs.
-/

set_option autoImplicit false

public section

namespace MathlibExt.Analysis.RademacherEnfloTypeWanted

namespace RademacherEnfloType

open Function Finset MeasureTheory

-- Jensen's inequality for the `p`-th power on an interval.
private theorem jensen_interval {g : ℝ → ℝ} {b p : ℝ} (hb : 0 < b) (hp : 1 ≤ p)
    (hg : ContinuousOn g (Set.Icc 0 b)) (hg0 : ∀ θ ∈ Set.Icc 0 b, 0 ≤ g θ) :
    (∫ θ in (0 : ℝ)..b, g θ) ^ p ≤ b ^ (p - 1) * ∫ θ in (0 : ℝ)..b, g θ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hgp : ContinuousOn (fun θ ↦ g θ ^ p) (Set.Icc 0 b) :=
    hg.rpow_const fun _ _ ↦ Or.inr hp0
  have hi : IntegrableOn g (Set.Ioc 0 b) volume :=
    (hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hip : IntegrableOn (fun θ ↦ g θ ^ p) (Set.Ioc 0 b) volume :=
    (hgp.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hJ := (convexOn_rpow hp).map_set_average_le (μ := volume) (t := Set.Ioc 0 b) (f := g)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0) isClosed_Ici
    (by simp [hb]) (by simp)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall
      fun θ hθ ↦ hg0 θ (Set.Ioc_subset_Icc_self hθ))) hi hip
  simp only [setAverage_eq, Real.volume_real_Ioc, sub_zero, smul_eq_mul, max_eq_left hb.le]
    at hJ
  rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le]
  have hI0 : 0 ≤ ∫ θ in Set.Ioc 0 b, g θ :=
    setIntegral_nonneg measurableSet_Ioc fun θ hθ ↦ hg0 θ (Set.Ioc_subset_Icc_self hθ)
  rw [Real.mul_rpow (inv_nonneg.2 hb.le) hI0, Real.inv_rpow hb.le] at hJ
  have hbp : 0 < b ^ p := Real.rpow_pos_of_pos hb p
  rw [Real.rpow_sub_one hb.ne']
  have := mul_le_mul_of_nonneg_left hJ hbp.le
  rw [← mul_assoc, mul_inv_cancel₀ hbp.ne', one_mul] at this
  calc _ ≤ _ := this
    _ = _ := by field_simp

-- The numerical constant: `(1/2)^p π^(p-1) π 2^(p-1) ≤ (π/√2)^p` for `p ≤ 2`.
private theorem const_le {p : ℝ} (hp2 : p ≤ 2) :
    (1 / 2 : ℝ) ^ p * (Real.pi ^ (p - 1) * (Real.pi * 2 ^ (p - 1)))
      ≤ (Real.pi / Real.sqrt 2) ^ p := by
  have hπ := Real.pi_pos
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hs : Real.sqrt 2 ^ p = (2 : ℝ) ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h2.le]
    ring_nf
  have hl : (1 / 2 : ℝ) ^ p * (Real.pi ^ (p - 1) * (Real.pi * 2 ^ (p - 1)))
      = Real.pi ^ p / 2 := by
    rw [Real.div_rpow zero_le_one h2.le, Real.one_rpow, Real.rpow_sub_one hπ.ne',
      Real.rpow_sub_one h2.ne']
    have : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos h2 p
    field_simp
  rw [hl, Real.div_rpow hπ.le (Real.sqrt_nonneg 2), hs]
  have hpp : 0 < Real.pi ^ p := Real.rpow_pos_of_pos hπ p
  have h22 : (2 : ℝ) ^ (p / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (p / 2) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  exact div_le_div_of_nonneg_left hpp.le (Real.rpow_pos_of_pos h2 _) h22

-- The averaged bound at a fixed bias `s`.
private theorem avg_norm_rpow_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {p K : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hK : 0 ≤ K)
    (hR : ∀ x : Fin n → X,
      (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → ({-1, 1} : Set ℤ), ‖∑ j, signReal (ε j) • x j‖ ^ p
        ≤ K * ∑ j, ‖x j‖ ^ p)
    (f : (Fin n → ({-1, 1} : Set ℤ)) → X) {s : ℝ} (hs : |s| < 1) :
    (2 ^ n : ℝ)⁻¹ * ∑ x : Fin n → ({-1, 1} : Set ℤ),
      ‖∑ ξ : Fin n → ({-1, 1} : Set ℤ),
        biasedWeight s ξ • ∑ j, biasedSign s ξ j • D j f (cubeMul x ξ)‖ ^ p
      ≤ 2 ^ (p - 1) * K *
        ∑ j, (2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → ({-1, 1} : Set ℤ), ‖D j f y‖ ^ p := by
  have h2 : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹ := by positivity
  calc _ ≤ (2 ^ n : ℝ)⁻¹ * ∑ x : Fin n → ({-1, 1} : Set ℤ), ∑ ξ : Fin n → ({-1, 1} : Set ℤ),
        biasedWeight s ξ * ‖∑ j, biasedSign s ξ j • D j f (cubeMul x ξ)‖ ^ p := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) h2
        exact norm_sum_smul_rpow_le hp1 _ (biasedWeight_nonneg hs.le) (sum_biasedWeight s) _
    _ = (2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → ({-1, 1} : Set ℤ), ∑ ξ : Fin n → ({-1, 1} : Set ℤ),
        biasedWeight s ξ * ‖∑ j, biasedSign s ξ j • D j f y‖ ^ p := by
        congr 1
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        congr 1
        exact (Finset.sum_congr rfl fun x _ ↦ by rw [cubeMul_comm]).trans
          (Fintype.sum_bijective (cubeMul ξ) (Involutive.bijective (cubeMul_cubeMul ξ))
            _ (fun y ↦ ‖∑ j, biasedSign s ξ j • D j f y‖ ^ p) fun _ ↦ rfl)
    _ ≤ (2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → ({-1, 1} : Set ℤ),
        2 ^ (p - 1) * K * ∑ j, ‖D j f y‖ ^ p := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) h2
        exact sum_biasedWeight_mul_norm_sum_biasedSign_rpow_le hp1 hp2 hK hR hs _
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

-- The integrand vanishes at the endpoints, where the normalization divides by zero.
private theorem ivvIntegrand_endpoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ)) {θ : ℝ}
    (hθ : Real.cos θ = 1 ∨ Real.cos θ = -1) : ivvIntegrand f x θ = 0 := by
  have h : 1 - Real.cos θ ^ 2 = 0 := by rcases hθ with h | h <;> rw [h] <;> norm_num
  simp [ivvIntegrand, biasedSign, h]

-- The averaged pointwise bound for the integrand, at every angle.
private theorem avg_ivvIntegrand_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {p K : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hK : 0 ≤ K)
    (hR : ∀ x : Fin n → X,
      (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → ({-1, 1} : Set ℤ), ‖∑ j, signReal (ε j) • x j‖ ^ p
        ≤ K * ∑ j, ‖x j‖ ^ p)
    (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (θ : ℝ) :
    (2 ^ n : ℝ)⁻¹ * ∑ x : Fin n → ({-1, 1} : Set ℤ), ‖ivvIntegrand f x θ‖ ^ p
      ≤ 2 ^ (p - 1) * K *
        ∑ j, (2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → ({-1, 1} : Set ℤ), ‖D j f y‖ ^ p := by
  by_cases hend : Real.cos θ = 1 ∨ Real.cos θ = -1
  · have hp0 : p ≠ 0 := by linarith
    simp only [ivvIntegrand_endpoint f _ hend, norm_zero, Real.zero_rpow hp0,
      Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hK) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦ by positivity))
  refine avg_norm_rpow_le hp1 hp2 hK hR f ?_
  rw [abs_neg]
  refine (Real.abs_cos_le_one θ).lt_of_ne fun h ↦ hend ?_
  rcases (abs_eq zero_le_one).1 h with h | h
  · exact Or.inl h
  · exact Or.inr h

-- A continuous linear map commutes with the integrand.
private theorem ivvIntegrand_map {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} (L : X →L[ℝ] Y)
    (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ)) (θ : ℝ) :
    ivvIntegrand (fun y ↦ L (f y)) x θ = L (ivvIntegrand f x θ) := by
  simp only [ivvIntegrand, D, map_sum, map_smul, map_sub]

-- Passing to the completion does not change the norm of the integrand.
private theorem norm_ivvIntegrand_coe {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ)) (θ : ℝ) :
    ‖ivvIntegrand (fun y ↦ (f y : UniformSpace.Completion X)) x θ‖ =
      ‖ivvIntegrand f x θ‖ := by
  have h := ivvIntegrand_map
    (UniformSpace.Completion.toComplL : X →L[ℝ] UniformSpace.Completion X) f x θ
  simp only [UniformSpace.Completion.coe_toComplL] at h
  rw [h, UniformSpace.Completion.norm_coe]

-- The Jensen step for one point of the cube.
private theorem norm_half_sub_rpow_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (f : (Fin n → ({-1, 1} : Set ℤ)) → X)
    (x : Fin n → ({-1, 1} : Set ℤ)) :
    ‖(1 / (2 : ℝ)) • (f x - f (-x))‖ ^ p ≤
      (1 / 2 : ℝ) ^ p * (Real.pi ^ (p - 1) *
        ∫ θ in (0 : ℝ)..Real.pi, ‖ivvIntegrand f x θ‖ ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  set F : (Fin n → ({-1, 1} : Set ℤ)) → UniformSpace.Completion X :=
    fun y ↦ (f y : UniformSpace.Completion X) with hF
  have hnorm : ‖f x - f (-x)‖ = ‖F x - F (-x)‖ := by
    rw [hF, ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
  have hG : ∀ θ, ‖ivvIntegrand F x θ‖ = ‖ivvIntegrand f x θ‖ :=
    norm_ivvIntegrand_coe f x
  have hcont : ContinuousOn (fun θ ↦ ‖ivvIntegrand f x θ‖) (Set.Icc 0 Real.pi) :=
    (continuous_ivvIntegrand F x).continuousOn.norm.congr fun θ _ ↦ (hG θ).symm
  rw [norm_smul, hnorm, apply_sub_apply_neg_eq_integral_ivvIntegrand,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.norm_of_nonneg (by norm_num)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ θ in (0 : ℝ)..Real.pi, ivvIntegrand F x θ‖ ^ p
      ≤ (∫ θ in (0 : ℝ)..Real.pi, ‖ivvIntegrand f x θ‖) ^ p := by
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0
        simpa only [hG] using
          intervalIntegral.norm_integral_le_integral_norm (f := ivvIntegrand F x)
            (μ := volume) Real.pi_pos.le
    _ ≤ _ := jensen_interval Real.pi_pos hp1 hcont fun _ _ ↦ norm_nonneg _

-- The dimension-free Pisier inequality: Rademacher type with constant `K` for `p`-th powers,
-- `1 ≤ p ≤ 2`, bounds the average of `‖(f x - f (-x)) / 2‖ ^ p` by `(π / √2) ^ p * K` times the
-- sum over `j` of the averages of `‖D j f‖ ^ p`.
theorem pisier_inequality {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {p K : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hK : 0 ≤ K)
    (hR : ∀ x : Fin n → X,
      (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → ({-1, 1} : Set ℤ), ‖∑ j, signReal (ε j) • x j‖ ^ p
        ≤ K * ∑ j, ‖x j‖ ^ p)
    (f : (Fin n → ({-1, 1} : Set ℤ)) → X) :
    (2 ^ n : ℝ)⁻¹ * ∑ x : Fin n → ({-1, 1} : Set ℤ), ‖(1 / (2 : ℝ)) • (f x - f (-x))‖ ^ p
      ≤ (Real.pi / Real.sqrt 2) ^ p * K *
        ∑ j, (2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → ({-1, 1} : Set ℤ), ‖D j f y‖ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  set S := ∑ j, (2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → ({-1, 1} : Set ℤ), ‖D j f y‖ ^ p
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦ by positivity)
  have hcx : ∀ x : Fin n → ({-1, 1} : Set ℤ),
      ContinuousOn (fun θ ↦ ‖ivvIntegrand f x θ‖ ^ p) (Set.Icc 0 Real.pi) := fun x ↦
    (continuous_ivvIntegrand f x).continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp0
  have hint : ∀ x : Fin n → ({-1, 1} : Set ℤ),
      IntervalIntegrable (fun θ ↦ ‖ivvIntegrand f x θ‖ ^ p) volume 0 Real.pi := fun x ↦
    (hcx x).intervalIntegrable_of_Icc Real.pi_pos.le
  have h2 : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹ := by positivity
  calc (2 ^ n : ℝ)⁻¹ * ∑ x : Fin n → ({-1, 1} : Set ℤ), ‖(1 / (2 : ℝ)) • (f x - f (-x))‖ ^ p
      ≤ (2 ^ n : ℝ)⁻¹ * ∑ x : Fin n → ({-1, 1} : Set ℤ), (1 / 2 : ℝ) ^ p *
          (Real.pi ^ (p - 1) * ∫ θ in (0 : ℝ)..Real.pi, ‖ivvIntegrand f x θ‖ ^ p) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ ↦ norm_half_sub_rpow_le hp1 f x) h2
    _ = (1 / 2 : ℝ) ^ p * (Real.pi ^ (p - 1) * ∫ θ in (0 : ℝ)..Real.pi,
          (2 ^ n : ℝ)⁻¹ * ∑ x : Fin n → ({-1, 1} : Set ℤ), ‖ivvIntegrand f x θ‖ ^ p) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          fun x _ ↦ hint x, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ (1 / 2 : ℝ) ^ p * (Real.pi ^ (p - 1) * ∫ θ in (0 : ℝ)..Real.pi,
          2 ^ (p - 1) * K * S) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        refine intervalIntegral.integral_mono_on Real.pi_pos.le
          ((continuousOn_const.mul (continuousOn_finsetSum _ fun x _ ↦ hcx x))
            |>.intervalIntegrable_of_Icc Real.pi_pos.le)
          intervalIntegrable_const fun θ _ ↦ avg_ivvIntegrand_le hp1 hp2 hK hR f θ
    _ = ((1 / 2 : ℝ) ^ p * (Real.pi ^ (p - 1) * (Real.pi * 2 ^ (p - 1)))) * (K * S) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        ring
    _ ≤ (Real.pi / Real.sqrt 2) ^ p * (K * S) :=
        mul_le_mul_of_nonneg_right (const_le hp2) (mul_nonneg hK hS0)
    _ = _ := by ring

end RademacherEnfloType

end MathlibExt.Analysis.RademacherEnfloTypeWanted
