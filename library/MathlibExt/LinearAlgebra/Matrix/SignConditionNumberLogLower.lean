/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SignConditionNumberDecay
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound on sign-matrix conditioning outside orders divisible by four

At least half the columns contain the same parity of minus signs. Their pairwise inner
products are congruent to the order modulo four, so one Gram column has many nonzero
integer entries away from its diagonal. Its Euclidean norm after a scalar shift gives
a lower bound on the spread of squared singular values.
-/

namespace Matrix.SignConditionNumber

open Finset LinearMap
open scoped RealInnerProductSpace

private def bit (b : Bool) : ℤ := if b then 1 else 0
private def weight {n : ℕ} (A : SignMatrix n) (j : Fin n) := ∑ k, bit (A k j)
private def corr {n : ℕ} (A : SignMatrix n) (i j : Fin n) : ℤ :=
  ∑ k, (1 - 2 * bit (A k i)) * (1 - 2 * bit (A k j))

private lemma corr_real {n : ℕ} (A : SignMatrix n) (i j : Fin n) :
    (A.realizeᵀ * A.realize) i j = (corr A i j : ℝ) := by
  rw [Matrix.mul_apply, corr, Int.cast_sum]; apply sum_congr rfl; intro k _
  by_cases ha : A k i <;> by_cases hb : A k j <;> simp [SignMatrix.realize, bit, ha, hb]

private lemma corr_diag {n : ℕ} (A : SignMatrix n) (j : Fin n) : corr A j j = n := by
  change (∑ k, (1 - 2 * bit (A k j)) * (1 - 2 * bit (A k j))) = _
  have h k : (1 - 2 * bit (A k j)) * (1 - 2 * bit (A k j)) = 1 := by
    cases A k j <;> norm_num [bit]
  simp [h]

-- Columns with equal weight parity have inner product congruent to the order modulo four.
private lemma corr_ne {n : ℕ} (hn : n % 4 ≠ 0) (A : SignMatrix n) (i j : Fin n)
    (h : weight A i % 2 = weight A j % 2) : corr A i j ≠ 0 := by
  have he : corr A i j = (n : ℤ) - 2 * (weight A i + weight A j) +
      4 * ∑ k, bit (A k i) * bit (A k j) := by
    unfold corr weight
    calc
      _ = ∑ k, (1 - 2 * bit (A k i) - 2 * bit (A k j) + 4 * (bit (A k i) * bit (A k j))) := by
        apply sum_congr rfl; intro k _; ring
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
                   Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  omega

private lemma large_parity_class {n : ℕ} (A : SignMatrix n) :
    ∃ s : Finset (Fin n), n ≤ 2 * s.card ∧ ∀ i ∈ s, ∀ j ∈ s, weight A i % 2 = weight A j % 2 := by
  classical
  let P (i : Fin n) := weight A i % 2 = 0
  let s := univ.filter P
  let t := univ.filter (fun i => ¬ P i)
  have hs : s.card + t.card = n := by
    simpa only [card_univ, Fintype.card_fin] using card_filter_add_card_filter_not (s := univ) P
  by_cases hc : t.card ≤ s.card
  · refine ⟨s, by omega, fun i hi j hj => ?_⟩
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  · refine ⟨t, by omega, fun i hi j hj => ?_⟩
    have hi' : weight A i % 2 ≠ 0 := (mem_filter.mp hi).2
    have hj' : weight A j % 2 ≠ 0 := (mem_filter.mp hj).2
    omega

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- In an eigenbasis of T* T the centered Gram operator has spectrum in [0, h-l],
-- where l and h are the squares of the extremal singular values.
private lemma gram_spread {n : ℕ} (T : Space n →ₗ[ℝ] Space n) (z : Space n) (hz : ‖z‖ = 1) :
    let l := T.singularValues (n - 1) ^ 2
    let h := T.singularValues 0 ^ 2
    let G := T.adjoint ∘ₗ T
    l ≤ inner ℝ z (G z) ∧ ‖G z - l • z‖ ^ 2 ≤ (h - l) ^ 2 := by
  intro l h G
  have dim : Module.finrank ℝ (Space n) = n := by simp [Space]
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis dim
  let ev (i : Fin n) := T.singularValues i ^ 2
  have he (i : Fin n) : b.repr (G z) i = ev i * b.repr z i := by
    rw [show ev i = _ from T.sq_singularValues_fin dim i]
    exact T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply dim z i
  have hb (i : Fin n) : l ≤ ev i ∧ ev i ≤ h := by
    constructor
    · exact pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone (by omega)) 2
    · exact pow_le_pow_left₀ (T.singularValues_nonneg _)
        (T.singularValues_antitone (Nat.zero_le _)) 2
  have hsum : ∑ i, (b.repr z i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, b.repr.norm_map, hz, one_pow]
  constructor
  · rw [← b.repr.inner_map_map, PiLp.inner_apply]
    calc l = ∑ i, l * (b.repr z i) ^ 2 := by rw [← mul_sum, hsum, mul_one]
         _ ≤ _ := by
          apply sum_le_sum; intro i _; rw [he]; simp only [RCLike.inner_apply, conj_trivial]
          nlinarith [mul_nonneg (sub_nonneg.mpr (hb i).1) (sq_nonneg (b.repr z i))]
  · rw [← b.repr.norm_map (G z - l • z), EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ i, (h - l) ^ 2 * (b.repr z i) ^ 2 := by
        apply sum_le_sum; intro i _
        have hs := pow_le_pow_left₀ (sub_nonneg.mpr (hb i).1) (sub_le_sub_right (hb i).2 l) 2
        have hcoord : b.repr (G z - l • z) i = (ev i - l) * b.repr z i := by
          simp [map_sub, map_smul, he, sub_mul]
        rw [hcoord, mul_pow]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = _ := by rw [← mul_sum, hsum, mul_one]

private lemma spread_lower {n : ℕ} (A : SignMatrix n) (hn : 4 ≤ n) (hn₄ : n % 4 ≠ 0) :
    let T := A.realize.toEuclideanLin
    let l := T.singularValues (n - 1) ^ 2
    let h := T.singularValues 0 ^ 2
    l ≤ n ∧ Real.sqrt n / 2 ≤ h - l := by
  classical
  intro T l h
  let G := T.adjoint ∘ₗ T
  obtain ⟨s, hcard, hs⟩ := large_parity_class A
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < s.card by omega)
  let z : Space n := EuclideanSpace.single j 1
  have hz : ‖z‖ = 1 := by simp [z, EuclideanSpace.single]
  have hG : G = (A.realizeᵀ * A.realize).toEuclideanLin := by
    change A.realize.toEuclideanLin.adjoint ∘ₗ A.realize.toEuclideanLin = _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]; exact (Matrix.toLpLin_mul_same ..).symm
  have hzG (i) : G z i = (corr A i j : ℝ) := by
    rw [hG, ← corr_real]; change ((A.realizeᵀ * A.realize) *ᵥ Pi.single j 1) i = _
    rw [Matrix.mulVec_single_one]; rfl
  have hd := gram_spread T z hz
  change l ≤ inner ℝ z (G z) ∧ ‖G z - l • z‖ ^ 2 ≤ (h - l) ^ 2 at hd
  have hii : inner ℝ z (G z) = n := by
    rw [EuclideanSpace.inner_single_left, hzG, corr_diag]; simp
  refine ⟨hd.1.trans_eq hii, ?_⟩
  have hterm (i) (hi : i ∈ s.erase j) : (1 : ℝ) ≤ ((G z - l • z) i) ^ 2 := by
    obtain ⟨hne, his⟩ := mem_erase.mp hi
    have hnz := corr_ne hn₄ A i j (hs i his j hj)
    have hab : (1 : ℤ) ≤ |corr A i j| := by have := abs_pos.mpr hnz; omega
    have hsq : (1 : ℤ) ≤ (corr A i j) ^ 2 := by
      simpa only [one_pow, sq_abs] using (pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 1) hab 2)
    have he : (G z - l • z) i = (corr A i j : ℝ) := by
      simp [hzG, z, EuclideanSpace.single, hne]
    rw [he]; exact_mod_cast hsq
  have hcount : ((s.erase j).card : ℝ) ≤ ‖G z - l • z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ = ∑ _i ∈ s.erase j, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ s.erase j, ((G z - l • z) i) ^ 2 := sum_le_sum fun i hi => hterm i hi
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hc : n ≤ 4 * (s.erase j).card := by rw [card_erase_of_mem hj]; omega
  have hc' : (n : ℝ) ≤ 4 * ((s.erase j).card : ℝ) := by exact_mod_cast hc
  have hdiff : 0 ≤ h - l := sub_nonneg.mpr <| pow_le_pow_left₀ (T.singularValues_nonneg _)
    (T.singularValues_antitone (Nat.zero_le _)) 2
  have hroot := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  apply le_of_sq_le_sq _ hdiff
  nlinarith [hd.2]

private lemma sign_log_bound {n : ℕ} (hn : 4 ≤ n) (hn₄ : n % 4 ≠ 0) (A : SignMatrix n) :
    1 + ENNReal.ofReal ((1 / 12 : ℝ) * Real.log n / n) ≤ conditionNumber A.realize := by
  let T := A.realize.toEuclideanLin
  let u := T.singularValues 0
  let v := T.singularValues (n - 1)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases hv : v = 0
  · rw [conditionNumber_eq_top_of_smallest_eq_zero A.realize hv]; exact le_top
  have hv₀ : 0 < v := (T.singularValues_pos_iff_ne_zero _).mpr hv
  rw [conditionNumber_eq_ratio_of_smallest_ne_zero A.realize hv]
  have hlog₀ := Real.log_nonneg hn₁
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change 1 + _ ≤ u / v
  have hratio : 1 ≤ u / v := (one_le_div hv₀).mpr (T.singularValues_antitone (Nat.zero_le _))
  have ⟨hv₂, hgap⟩ := spread_lower A hn hn₄
  change v ^ 2 ≤ (n : ℝ) at hv₂
  change Real.sqrt n / 2 ≤ u ^ 2 - v ^ 2 at hgap
  by_cases hlarge : 2 ≤ u / v
  · apply le_trans _ hlarge
    have hlog := Real.log_le_sub_one_of_pos hn₀
    have := (div_le_iff₀ hn₀).mpr (show (1 / 12 : ℝ) * Real.log n ≤ 1 * n by linarith)
    linarith
  · let q := u / v
    have he : u = q * v := (div_mul_cancel₀ u hv).symm
    have hg : u ^ 2 - v ^ 2 ≤ (q - 1) * (3 * n) := by
      calc _ = (q - 1) * ((q + 1) * v ^ 2) := by rw [he]; ring
           _ ≤ _ := by gcongr; linarith
    have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn₀)
    rw [Real.log_sqrt hn₀.le] at hlog
    have hlow : (1 / 12 : ℝ) * Real.log n / n ≤ q - 1 := (div_le_iff₀ hn₀).mpr (by
      linarith [hgap.trans hg])
    change 1 + _ ≤ q; linarith

/-- **A logarithmic lower bound for the condition numbers of sign matrices.**
There are constants $c>0$ and $N$ such that for every integer $n\ge N$ not divisible by four,
the minimum condition number among the $n\times n$ real matrices with entries $\pm1$
is at least $1+c\log(n)/n$. A singular matrix has infinite condition number.

Source: B. Alexeev, J. Jasper and D. G. Mixon, *Asymptotically optimal approximate Hadamard
matrices*, [arXiv:2511.14653v2, Theorem 6, p. 5](https://arxiv.org/pdf/2511.14653v2#page=5), for
the logarithmic lower bound with unspecified positive constant and threshold. The witnesses
$c=1/12$ and $N=4$ and the shifted-Gram-column proof are derived here. -/
public theorem exists_log_lower_bound_minimumConditionNumber :
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (n : ℕ) (hn : 0 < n), N ≤ n → n % 4 ≠ 0 →
    1 + ENNReal.ofReal (c * Real.log (n : ℝ) / (n : ℝ)) ≤
      minimumConditionNumber ⟨n, hn⟩ := by
  refine ⟨1 / 12, by norm_num, 4, ?_⟩
  intro n hn hN hn₄
  obtain ⟨A, hA⟩ := minimumConditionNumber_attained ⟨n, hn⟩
  rw [hA]; exact sign_log_bound hN hn₄ A

end Matrix.SignConditionNumber
