/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.RademacherEnfloType.Basic

/-!
# The Hamming cube $\{-1, 1\}^n$ as a finite probability space

Sign values as real numbers, the coordinatewise product of two points of the cube, the
biased product weights and the normalized biased signs used by Ivanisvili, van Handel and
Volberg, and the reduction of the expectations in the definitions of Rademacher and Enflo type
to finite averages over the cube.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.RademacherEnfloTypeWanted

namespace RademacherEnfloType

open Function MeasureTheory ProbabilityTheory Finset

open scoped ENNReal NNReal

/-- **Real value of a sign.** For a sign $s \in \{-1, 1\} \subseteq \mathbb{Z}$, the real
number $s \in \{-1, 1\} \subseteq \mathbb{R}$. -/
def signReal (s : ({-1, 1} : Set ℤ)) : ℝ := ((s : ℤ) : ℝ)

-- The product of two signs is a sign.
theorem mul_mem_signs (s t : ({-1, 1} : Set ℤ)) :
    (s : ℤ) * (t : ℤ) ∈ ({-1, 1} : Set ℤ) := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht ⊢
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

/-- **Coordinatewise product on the Hamming cube.** For $x, \xi \in \{-1, 1\}^n$, the point
$x\xi \in \{-1, 1\}^n$ with coordinates $(x\xi)_j = x_j \xi_j$. -/
def cubeMul {n : ℕ} (x ξ : Fin n → ({-1, 1} : Set ℤ)) : Fin n → ({-1, 1} : Set ℤ) :=
  fun j ↦ ⟨(x j : ℤ) * (ξ j : ℤ), mul_mem_signs (x j) (ξ j)⟩

/-- **Biased product weight on the Hamming cube.** For $s \in \mathbb{R}$ and
$\xi \in \{-1, 1\}^n$, the product $w_s(\xi) = \prod_{j=1}^n \frac{1 + s\,\xi_j}{2}$. -/
noncomputable def biasedWeight {n : ℕ} (s : ℝ) (ξ : Fin n → ({-1, 1} : Set ℤ)) : ℝ :=
  ∏ j, (1 + s * signReal (ξ j)) / 2

/-- **Normalized biased sign.** For $s \in \mathbb{R}$, $\xi \in \{-1, 1\}^n$ and a coordinate
$j$, the number $\delta_j(\xi) = (\xi_j - s) / \sqrt{1 - s^2}$, which is $0$ whenever
$|s| \ge 1$, by the conventions $\sqrt{t} = 0$ for $t < 0$ and $t / 0 = 0$. -/
noncomputable def biasedSign {n : ℕ} (s : ℝ) (ξ : Fin n → ({-1, 1} : Set ℤ)) (j : Fin n) : ℝ :=
  (signReal (ξ j) - s) / Real.sqrt (1 - s ^ 2)

theorem signReal_eq_one_or_neg_one (s : ({-1, 1} : Set ℤ)) : signReal s = 1 ∨ signReal s = -1 := by
  obtain ⟨s, hs⟩ := s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl <;> simp [signReal]

theorem signReal_mul_self (s : ({-1, 1} : Set ℤ)) : signReal s * signReal s = 1 := by
  rcases signReal_eq_one_or_neg_one s with h | h <;> rw [h] <;> norm_num

theorem abs_signReal (s : ({-1, 1} : Set ℤ)) : |signReal s| = 1 := by
  rcases signReal_eq_one_or_neg_one s with h | h <;> rw [h] <;> norm_num

theorem signReal_neg (s : ({-1, 1} : Set ℤ)) : signReal (-s) = -signReal s := by
  change (((-(s : ℤ) : ℤ)) : ℝ) = _
  simp [signReal]

theorem signReal_one : signReal (⟨1, by simp⟩ : ({-1, 1} : Set ℤ)) = 1 := by simp [signReal]

theorem signReal_neg_one : signReal (⟨-1, by simp⟩ : ({-1, 1} : Set ℤ)) = -1 := by simp [signReal]

theorem cubeMul_cubeMul {n : ℕ} (x ξ : Fin n → ({-1, 1} : Set ℤ)) :
    cubeMul x (cubeMul x ξ) = ξ := by
  funext j
  apply Subtype.ext
  change (x j : ℤ) * ((x j : ℤ) * (ξ j : ℤ)) = ξ j
  have hx : (x j : ℤ) * (x j : ℤ) = 1 := by
    rcases (x j).2 with h | h
    · rw [h]; rfl
    · rw [Set.mem_singleton_iff.1 h]; rfl
  rw [← mul_assoc, hx, one_mul]

theorem cubeMul_comm {n : ℕ} (x ξ : Fin n → ({-1, 1} : Set ℤ)) : cubeMul x ξ = cubeMul ξ x := by
  funext j
  exact Subtype.ext (mul_comm _ _)

-- Translating by a point of the cube permutes the cube.
theorem sum_cubeMul {n : ℕ} {M : Type*} [AddCommMonoid M] (x : Fin n → ({-1, 1} : Set ℤ))
    (g : (Fin n → ({-1, 1} : Set ℤ)) → M) :
    ∑ ξ, g (cubeMul x ξ) = ∑ ξ, g ξ :=
  Fintype.sum_bijective (cubeMul x) (Involutive.bijective (cubeMul_cubeMul x)) _ _ fun _ ↦ rfl

instance instIsProbabilityMeasureRademacherDistribution :
    IsProbabilityMeasure rademacherDistribution := by
  rw [rademacherDistribution]
  infer_instance

instance instIsProbabilityMeasureRademacherProductDistribution (ι : Type*) :
    IsProbabilityMeasure (rademacherProductDistribution ι) := by
  rw [rademacherProductDistribution]
  infer_instance

-- Each of the two signs has mass `1/2` under the Rademacher distribution.
private theorem rademacherDistribution_singleton (s : ({-1, 1} : Set ℤ)) :
    rademacherDistribution {s} = 2⁻¹ := by
  obtain ⟨s, hs | hs⟩ := s
  · subst hs
    rw [rademacherDistribution, bernoulliMeasure_apply_of_notMem_of_mem _
      (MeasurableSet.singleton _) (by decide) rfl, ← ENNReal.coe_ofNat,
      ← ENNReal.coe_inv two_ne_zero, ENNReal.coe_inj]
    ext
    norm_num [unitInterval.coe_symm_eq]
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    rw [rademacherDistribution, bernoulliMeasure_apply_of_mem_of_notMem _
      (MeasurableSet.singleton _) rfl (by decide), ← ENNReal.coe_ofNat,
      ← ENNReal.coe_inv two_ne_zero, ENNReal.coe_inj]
    ext
    norm_num

-- The expectation under the product Rademacher distribution is the uniform average.
theorem lintegral_rademacherProductDistribution {n : ℕ}
    (g : (Fin n → ({-1, 1} : Set ℤ)) → ℝ≥0∞) :
    ∫⁻ ε, g ε ∂rademacherProductDistribution (Fin n) = (2 ^ n : ℝ≥0∞)⁻¹ * ∑ ε, g ε := by
  rw [lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [rademacherProductDistribution, Measure.infinitePi_singleton_of_fintype]
  simp [rademacherDistribution_singleton, mul_comm, ENNReal.inv_pow]

-- The expectation of `‖g‖ ^ p` under the product Rademacher distribution, as a real average.
theorem lintegral_enorm_rpow_eq_ofReal {X : Type*} [NormedAddCommGroup X] {p : ℝ}
    (hp : 0 ≤ p) {n : ℕ} (g : (Fin n → ({-1, 1} : Set ℤ)) → X) :
    ∫⁻ ε, ‖g ε‖ₑ ^ p ∂rademacherProductDistribution (Fin n)
      = ENNReal.ofReal ((2 ^ n : ℝ)⁻¹ * ∑ ε, ‖g ε‖ ^ p) := by
  rw [lintegral_rademacherProductDistribution,
    ENNReal.ofReal_mul (inv_nonneg.2 (by positivity)),
    ENNReal.ofReal_sum_of_nonneg fun ε _ ↦ by positivity,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

-- Rademacher type with a finite constant, as an inequality between real averages.
theorem IsRademacherType.average_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : ℝ≥0∞} {p : ℝ} (hC : C ≠ ⊤) (hp : 0 < p)
    (h : IsRademacherType X C p) {n : ℕ} (x : Fin n → X) :
    (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → ({-1, 1} : Set ℤ), ‖∑ j, signReal (ε j) • x j‖ ^ p
      ≤ C.toReal ^ p * ∑ j, ‖x j‖ ^ p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow hp.ne']
  have key : ENNReal.ofReal ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → ({-1, 1} : Set ℤ),
      ‖∑ j, signReal (ε j) • x j‖ ^ p) ≤ C ^ p * ∑ j, ‖x j‖ₑ ^ p := by
    rw [← lintegral_enorm_rpow_eq_ofReal hp.le]
    exact h n hn x
  have hfin : C ^ p * ∑ j, ‖x j‖ₑ ^ p ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hC)
      (ENNReal.sum_ne_top.2 fun j _ ↦ ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top)
  have := ENNReal.toReal_mono hfin key
  have h0 : 0 ≤ (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → ({-1, 1} : Set ℤ), ‖∑ j, signReal (ε j) • x j‖ ^ p :=
    mul_nonneg (inv_nonneg.2 (by positivity)) (Finset.sum_nonneg fun ε _ ↦ by positivity)
  rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_sum fun j _ ↦ ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top] at this
  simpa only [← ENNReal.toReal_rpow, toReal_eNorm] using this

end RademacherEnfloType

end MathlibExt.Analysis.RademacherEnfloTypeWanted
