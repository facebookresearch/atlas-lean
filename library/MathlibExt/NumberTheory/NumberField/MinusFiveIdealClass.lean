/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The ideal class above two in $\mathbb Q(\sqrt{-5})$

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08 (July 19, 2020), Example 4.6, p. 71.
  https://www.jmilne.org/math/CourseNotes/ANT.pdf
-/

public section

namespace NumberField

open Module Ideal InfinitePlace
open scoped nonZeroDivisors Real

variable {K : Type*} [Field K] [NumberField K]

private theorem squarefree_neg_five : Squarefree (-5 : ℤ) := by
  rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 5 by decide).squarefree

private theorem ramified_pair_sq {R : Type*} [CommRing R] {θ : R} (hθ : θ ^ 2 = -5) :
    span ({2, 1 + θ} : Set R) ^ 2 = span {2} := by
  let I := span ({2, 1 + θ} : Set R)
  have h2 : (2 : R) ∈ I := subset_span (by simp)
  have h1 : 1 + θ ∈ I := subset_span (by simp)
  apply le_antisymm
  · rw [pow_two, span_pair_mul_span_pair, span_le, Set.insert_subset_iff,
      Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    simp only [SetLike.mem_coe, mem_span_singleton]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_left _ _,
      ⟨θ - 2, by linear_combination hθ⟩⟩
  · rw [span_singleton_le_iff_mem]
    change (2 : R) ∈ I ^ 2
    rw [pow_two]
    have h := (I * I).sub_mem (Ideal.mul_mem_mul h2 h1) (Ideal.mul_mem_mul h1 h1)
    convert (I * I).sub_mem h (Ideal.mul_mem_mul h2 h2) using 1
    linear_combination hθ

private theorem norm_formula_neg_five (hK : finrank ℚ K = 2) (θ : 𝓞 K) (hθ : θ ^ 2 = -5)
    (x : 𝓞 K) : ∃ a b : ℤ, Algebra.norm ℤ x = a ^ 2 + 5 * b ^ 2 := by
  have hθK : (θ : K) ^ 2 = ((-5 : ℤ) : K) := by
    simpa only [map_pow, map_neg, map_ofNat, Int.cast_neg, Int.cast_ofNat] using
      congrArg (algebraMap (𝓞 K) K) hθ
  let v : Fin 2 → 𝓞 K := ![1, θ]
  have hrep (x : 𝓞 K) : ∃ a b : ℤ, x = a • v 0 + b • v 1 := by
    obtain ⟨a, b, hab⟩ := (mem_integralClosure_iff_of_sq_eq hK hθK squarefree_neg_five
      (by decide) (x : K)).mp x.2
    refine ⟨a, b, RingOfIntegers.ext ?_⟩
    simpa [v, zsmul_eq_mul] using hab
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro y _; obtain ⟨a, b, rfl⟩ := hrep y
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let B := basisOfTopLeSpanOfCardEqFinrank v hspan (by simp [RingOfIntegers.rank, hK])
  have hB (i : Fin 2) : B i = v i := by simp [B]
  obtain ⟨a, b, hx⟩ := hrep x
  have h0 : x * B 0 = a • B 0 + b • B 1 := by simp [hx, hB, v]
  have h1 : x * B 1 = (-5 * b) • B 0 + a • B 1 := by
    simp only [hx, hB, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    linear_combination (b : 𝓞 K) * hθ
  refine ⟨a, b, ?_⟩
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, h0, h1, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self_apply]
  norm_num
  ring

/-- **The class above two in $\mathbb Q(\sqrt{-5})$.** In a quadratic number field $K$ with an
algebraic integer $\theta$ satisfying $\theta^2=-5$, the ideal $P=(2,1+\theta)$ has norm two
and $P^2=(2)$. Its class has order two and generates the class group of $\mathcal O_K$.
Milne, *Algebraic Number Theory*, Example 4.6, p. 71. -/
theorem classGroup_generated_by_two_one_add_sqrt_neg_five (hK : finrank ℚ K = 2)
    (θ : 𝓞 K) (hθ : θ ^ 2 = -5) :
    let P := span ({2, 1 + θ} : Set (𝓞 K))
    P ^ 2 = span {2} ∧ P.absNorm = 2 ∧ ∃ hP : P ∈ (Ideal (𝓞 K))⁰,
      orderOf (ClassGroup.mk0 ⟨P, hP⟩) = 2 ∧ Subgroup.zpowers (ClassGroup.mk0 ⟨P, hP⟩) = ⊤ := by
  intro P
  have hsq : P ^ 2 = span {2} := ramified_pair_sq hθ
  have habs : P.absNorm = 2 := by
    have h := congrArg Ideal.absNorm hsq
    rw [map_pow, show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) by rfl, absNorm_span_natCast,
      RingOfIntegers.rank, hK] at h
    nlinarith
  have hP : P ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero fun hz ↦ by simp [hz] at habs
  let C := ClassGroup.mk0 (⟨P, hP⟩ : (Ideal (𝓞 K))⁰)
  have hne : C ≠ 1 := by
    intro hc
    obtain ⟨x, hx⟩ := (ClassGroup.mk0_eq_one_iff hP).mp hc
    rw [hx, submodule_span_eq, absNorm_span_singleton] at habs
    obtain ⟨a, b, hab⟩ := norm_formula_neg_five hK θ hθ x
    rw [hab] at habs
    have hval : a ^ 2 + 5 * b ^ 2 = 2 := by
      have := congrArg (Nat.cast : ℕ → ℤ) habs
      simpa [abs_of_nonneg (by positivity : 0 ≤ a ^ 2 + 5 * b ^ 2)] using this
    have hb : b = 0 := by
      by_contra hn
      have := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg a]
    subst b
    norm_num at hval
    have := congrArg (fun z : ℤ ↦ (z : ZMod 4)) hval
    push_cast at this
    exact (by decide : ∀ z : ZMod 4, z ^ 2 ≠ 2) _ this
  refine ⟨hsq, habs, hP, orderOf_eq_prime ?_ hne, ?_⟩
  · change ClassGroup.mk0 (⟨P, hP⟩ : (Ideal (𝓞 K))⁰) ^ 2 = 1
    rw [← map_pow, ClassGroup.mk0_eq_one_iff]
    change (P ^ 2).IsPrincipal
    rw [hsq]; exact ⟨2, rfl⟩
  · apply top_le_iff.mp
    intro c _
    obtain ⟨J, rfl, hJ⟩ := exists_ideal_in_class_of_norm_le c
    have hθK : (θ : K) ^ 2 = ((-5 : ℤ) : K) := by
      simpa only [map_pow, map_neg, map_ofNat, Int.cast_neg, Int.cast_ofNat] using
        congrArg (algebraMap (𝓞 K) K) hθ
    have hd : discr K = -20 := by
      simpa using discr_eq_of_sq_eq hK hθK squarefree_neg_five (by decide)
    have hr := card_add_two_mul_card_eq_rank K
    rw [hK] at hr
    have hs := sign_discr K
    rw [hd] at hs
    have hc : nrComplexPlaces K = 1 := by
      have hle : nrComplexPlaces K ≤ 1 := by omega
      have hne0 : nrComplexPlaces K ≠ 0 := by
        intro hz
        rw [hz, pow_zero] at hs
        exact (by decide : (-20 : ℤ).sign ≠ 1) hs
      omega
    rw [minkowskiNormBound] at hJ
    rw [hK, hd, hc] at hJ
    norm_num at hJ
    have hsqrt : Real.sqrt 20 < 9 / 2 :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hlt : (J : Ideal (𝓞 K)).absNorm < 3 := by
      apply Nat.cast_lt (α := ℝ) |>.mp
      refine hJ.trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]
    have hpos := absNorm_pos_of_nonZeroDivisors J
    have hJ12 : (J : Ideal (𝓞 K)).absNorm = 1 ∨ (J : Ideal (𝓞 K)).absNorm = 2 := by omega
    rcases hJ12 with h1 | h2
    · have hj : (J : Ideal (𝓞 K)) = ⊤ := absNorm_eq_one_iff.mp h1
      rw [(ClassGroup.mk0_eq_one_iff J.2).mpr (hj ▸ top_isPrincipal)]
      exact one_mem _
    · have hpr : (J : Ideal (𝓞 K)).IsPrime := isPrime_of_irreducible_absNorm (by
        rw [h2]; exact Nat.prime_two)
      have hPJ : P ≤ (J : Ideal (𝓞 K)) := by
        intro x hx
        apply hpr.mem_of_pow_mem (n := 2)
        apply (show P ^ 2 ≤ (J : Ideal (𝓞 K)) by
          rw [hsq, span_singleton_le_iff_mem]; simpa [h2] using absNorm_mem (J : Ideal (𝓞 K)))
        exact Ideal.pow_mem_pow hx _
      have hPP : P.IsPrime := isPrime_of_irreducible_absNorm (by rw [habs]; exact Nat.prime_two)
      have he := (hPP.isMaximal (nonZeroDivisors.coe_ne_zero ⟨P, hP⟩)).eq_of_le hpr.ne_top hPJ
      have : J = ⟨P, hP⟩ := Subtype.ext he.symm
      rw [this]; exact Subgroup.mem_zpowers _

end NumberField
