/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.ZhangZagier
import MathlibExt.NumberTheory.Height.LogHeightAlgebraMap
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dresden's upper bound for the Zhang--Zagier essential minimum

Roots of unity of orders that are powers of two give infinitely many algebraic numbers with
Zhang--Zagier height at most `Real.log 2 / 2`. Pairing the heights of `1 - ζ` and `1 + ζ` proves
this estimate, which implies the stated decimal upper bound.

Source: Gregory P. Dresden, “Sums of heights of algebraic numbers,” Math. Comp. 72 (2003),
no. 243, 1487–1499, Section 7; also recorded in teorth/optimizationproblems,
`constants/82a.md`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.Height

open NumberField IntermediateField Module

private theorem posLog_pair_le_log_two (z : ℂ) (hz : ‖z‖ = 1) :
    Real.posLog ‖1 - z‖ + Real.posLog ‖1 + z‖ ≤ Real.log 2 := by
  have hz' : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz]; norm_num
  have hs : ‖1 - z‖ ^ 2 + ‖1 + z‖ ^ 2 = 4 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add]
    simp [hz']
    ring
  have ha := norm_nonneg (1 - z)
  have hb := norm_nonneg (1 + z)
  have hprod : max 1 ‖1 - z‖ * max 1 ‖1 + z‖ ≤ 2 := by
    by_cases h₁ : ‖1 - z‖ ≤ 1 <;> by_cases h₂ : ‖1 + z‖ ≤ 1
    · simp [max_eq_left h₁, max_eq_left h₂]
    · rw [max_eq_left h₁, max_eq_right (le_of_not_ge h₂), one_mul]
      nlinarith [sq_nonneg ‖1 - z‖]
    · rw [max_eq_right (le_of_not_ge h₁), max_eq_left h₂, mul_one]
      nlinarith [sq_nonneg ‖1 + z‖]
    · rw [max_eq_right (le_of_not_ge h₁), max_eq_right (le_of_not_ge h₂)]
      nlinarith [sq_nonneg (‖1 - z‖ - ‖1 + z‖)]
  rw [Real.posLog_eq_log_max_one ha, Real.posLog_eq_log_max_one hb,
    ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) hprod

private theorem absoluteValue_eq_one_of_pow_eq_one {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (x : K) (n : ℕ) (hn : n ≠ 0) (hx : x ^ n = 1) : v x = 1 := by
  apply (pow_left_inj₀ (v.nonneg x) zero_le_one hn).mp
  simp only [← map_pow, hx, map_one, one_pow]

private theorem absLogHeight_eq_normalized_logHeight (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField L] (x : L) :
    absLogHeight₁ (x : AlgebraicClosure ℚ) = Height.logHeight₁ x / finrank ℚ L := by
  classical
  have hx : IsIntegral ℚ (x : AlgebraicClosure ℚ) :=
    (Algebra.IsAlgebraic.isAlgebraic (x : AlgebraicClosure ℚ)).isIntegral
  let F := IntermediateField.adjoin ℚ {(x : AlgebraicClosure ℚ)}
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hx
  let : NumberField F := {}
  have hFL : F ≤ L := IntermediateField.adjoin_le_iff.mpr (by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    exact hy ▸ x.property)
  let : Algebra F L := (IntermediateField.inclusion hFL).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext_rat)
  have hp := Height.logHeight_algebraMap (K := F) (L := L)
    ![AdjoinSimple.gen ℚ (x : AlgebraicClosure ℚ), 1]
  have hmap : (fun i : Fin 2 => algebraMap F L
      (![AdjoinSimple.gen ℚ (x : AlgebraicClosure ℚ), 1] i)) = ![x, 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hmap, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at hp
  have hd := finrank_mul_finrank ℚ F L
  have hF : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hL : (finrank F L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [absLogHeight₁, absMulHeight₁, dite_eq_left hx,
    Real.log_rpow (Height.mulHeight₁_pos _), ← Height.logHeight₁_eq_log_mulHeight₁]
  change (finrank ℚ F : ℝ)⁻¹ * Height.logHeight₁ (AdjoinSimple.gen ℚ (x : AlgebraicClosure ℚ)) = _
  rw [hp, ← hd, Nat.cast_mul]
  field_simp

private theorem logHeight_pair_le {K : Type*} [Field K] [NumberField K]
    (x : K) (n : ℕ) (hn : n ≠ 0) (hx : x ^ n = 1) :
    Height.logHeight₁ (1 - x) + Height.logHeight₁ (1 + x) ≤
      (finrank ℚ K : ℝ) * Real.log 2 := by
  classical
  have hf : ∀ v : FinitePlace K, v x = 1 :=
    fun v => absoluteValue_eq_one_of_pow_eq_one v.val x n hn hx
  have hfm : ∀ v : FinitePlace K, Real.posLog (v (1 - x)) = 0 := by
    intro v
    apply (Real.posLog_eq_zero_iff _).mpr
    rw [abs_of_nonneg (apply_nonneg v _)]
    have h := v.add_le 1 (-x)
    simpa [sub_eq_add_neg, hf v] using h
  have hfp : ∀ v : FinitePlace K, Real.posLog (v (1 + x)) = 0 := by
    intro v
    apply (Real.posLog_eq_zero_iff _).mpr
    rw [abs_of_nonneg (apply_nonneg v _)]
    simpa [hf v] using v.add_le 1 x
  have harch : ∀ v : InfinitePlace K,
      Real.posLog (v (1 - x)) + Real.posLog (v (1 + x)) ≤ Real.log 2 := by
    intro v
    have hv : ‖v.embedding x‖ = 1 := by
      rw [v.norm_embedding_eq]
      exact absoluteValue_eq_one_of_pow_eq_one v.val x n hn hx
    simpa only [← map_sub, ← map_add, ← map_one v.embedding, v.norm_embedding_eq]
      using posLog_pair_le_log_two (v.embedding x) hv
  rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq]
  simp only [hfm, hfp, finsum_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  calc
    ∑ v : InfinitePlace K, ((v.mult : ℝ) * Real.posLog (v (1 - x)) +
        (v.mult : ℝ) * Real.posLog (v (1 + x)))
      ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log 2 := by
        apply Finset.sum_le_sum
        intro v _
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (harch v) (Nat.cast_nonneg _)
    _ = (finrank ℚ K : ℝ) * Real.log 2 := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

private theorem absLogHeight_pair_le (x : AlgebraicClosure ℚ) (n : ℕ)
    (hn : n ≠ 0) (hx : x ^ n = 1) :
    absLogHeight₁ x = 0 ∧
      absLogHeight₁ (1 - x) + absLogHeight₁ (1 + x) ≤ Real.log 2 := by
  classical
  have hxalg : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let L := IntermediateField.adjoin ℚ {x}
  let : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hxalg
  let : NumberField L := {}
  let y : L := AdjoinSimple.gen ℚ x
  have hy : y ^ n = 1 := Subtype.ext hx
  have hm : (((1 - y : L) : AlgebraicClosure ℚ)) = 1 - x := rfl
  have hp : (((1 + y : L) : AlgebraicClosure ℚ)) = 1 + x := rfl
  have hzero := absLogHeight_eq_normalized_logHeight L y
  change absLogHeight₁ x = Height.logHeight₁ y / finrank ℚ L at hzero
  have hminus := absLogHeight_eq_normalized_logHeight L (1 - y)
  have hplus := absLogHeight_eq_normalized_logHeight L (1 + y)
  rw [hm] at hminus
  rw [hp] at hplus
  constructor
  · have hz := Height.logHeight₁_pow y n
    rw [hy, Height.logHeight₁_one] at hz
    have hz' := (mul_eq_zero.mp hz.symm).resolve_left (Nat.cast_ne_zero.mpr hn)
    rw [hzero, hz', zero_div]
  · rw [hminus, hplus, ← add_div]
    apply (div_le_iff₀ (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := L)))).mpr
    simpa [mul_comm] using logHeight_pair_le y n hn hy

private theorem exists_power_of_two_witness (n : ℕ) :
    ∃ x : AlgebraicClosure ℚ, x ^ (2 ^ (n + 1)) = -1 ∧
      zhangZagierHeight x ≤ Real.log 2 / 2 := by
  have hd : 0 < 2 ^ (n + 1) := by positivity
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ (2 ^ (n + 1)) + Polynomial.C (1 : AlgebraicClosure ℚ)) (by
      rw [Polynomial.degree_X_pow_add_C hd]
      exact_mod_cast hd.ne')
  have hxr : x ^ (2 ^ (n + 1)) = -1 := by
    simpa [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, add_eq_zero_iff_eq_neg] using hx
  have hroot : x ^ (2 ^ (n + 1) * 2) = 1 := by
    rw [pow_mul, hxr]
    norm_num
  obtain ⟨hz, hpair⟩ := absLogHeight_pair_le x (2 ^ (n + 1) * 2) (by positivity) hroot
  by_cases hm : absLogHeight₁ (1 - x) ≤ Real.log 2 / 2
  · refine ⟨x, hxr, ?_⟩
    simpa [zhangZagierHeight, hz] using hm
  · have heven : Even (2 ^ (n + 1)) := Nat.even_pow.mpr ⟨by decide, by omega⟩
    have hnr : (-x) ^ (2 ^ (n + 1)) = -1 := by rw [heven.neg_pow, hxr]
    have hnroot : (-x) ^ (2 ^ (n + 1) * 2) = 1 := by
      rw [pow_mul, hnr]
      norm_num
    have hnz := (absLogHeight_pair_le (-x) (2 ^ (n + 1) * 2) (by positivity) hnroot).1
    refine ⟨-x, hnr, ?_⟩
    simp only [zhangZagierHeight, sub_neg_eq_add, hnz, zero_add]
    linarith

private theorem power_of_two_exponents_ne (x : AlgebraicClosure ℚ) (n m : ℕ) (hnm : n < m)
    (hn : x ^ (2 ^ (n + 1)) = -1) (hm : x ^ (2 ^ (m + 1)) = -1) : False := by
  have hd : 0 < m - n := Nat.sub_pos_of_lt hnm
  have he : Even (2 ^ (m - n)) := Nat.even_pow.mpr ⟨by decide, hd.ne'⟩
  have hsum : m + 1 = n + 1 + (m - n) := by omega
  have hx : x ^ (2 ^ (m + 1)) = 1 := by
    rw [hsum, Nat.pow_add, pow_mul, hn, he.neg_one_pow]
  rw [hm] at hx
  norm_num at hx

/-- Dresden's 2003 upper bound.

Source: Gregory P. Dresden, “Sums of heights of algebraic numbers,” Math. Comp. 72 (2003),
no. 243, 1487–1499, Section 7; also recorded in teorth/optimizationproblems,
`constants/82a.md`.
-/
public theorem zhangZagierEssentialMinimum_le_dresden2003 :
    zhangZagierEssentialMinimum ≤ 0.39679 := by
  classical
  choose f hf hheight using exists_power_of_two_witness
  have hinj : Function.Injective f := by
    intro n m h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact power_of_two_exponents_ne (f n) n m hlt (hf n) (h ▸ hf m)
    · exact power_of_two_exponents_ne (f m) m n hgt (hf m) (h.symm ▸ hf n)
  have hnumeric : Real.log 2 / 2 ≤ (0.39679 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  change sSup {H : ℝ | IsZhangZagierFiniteThreshold H} ≤ _
  apply csSup_le ⟨-1, isZhangZagierFiniteThreshold_of_neg (by norm_num)⟩
  intro H hH
  by_contra h
  have hlt : 0.39679 < H := lt_of_not_ge h
  apply (Set.infinite_range_of_injective hinj).not_finite
  apply hH.subset
  rintro x ⟨n, rfl⟩
  exact (hheight n).trans (hnumeric.trans hlt.le)

end MathlibExt.NumberTheory.Height
