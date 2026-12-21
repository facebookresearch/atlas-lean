/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.BigOperators

/-!
# A spherical representation of Hamming words

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.4, Lemma 4.4.4, pp. 83–84.
-/

public section

namespace MathlibExt.Combinatorics.Coding.SphericalHamming

open Finset Real
open scoped RealInnerProductSpace

private def letter {q : ℕ} (a j : Fin q) : ℝ := (if j = a then (q : ℝ) else 0) - 1

private lemma letter_inner {q : ℕ} (a b : Fin q) :
    ∑ j, letter a j * letter b j = (q : ℝ) * (q - 1) - (if a ≠ b then (q : ℝ)^2 else 0) := by
  have term (j : Fin q) : letter a j * letter b j =
      (if j = a then (if j = b then (q : ℝ)^2 else 0) else 0) -
      (if j = a then (q : ℝ) else 0) - (if j = b then (q : ℝ) else 0) + 1 := by
    unfold letter
    split_ifs <;> ring
  simp only [term, sum_add_distrib, sum_sub_distrib]
  by_cases hab : a = b <;> simp [hab] <;> ring

/-- **A spherical model of Hamming distance.** For $q\ge2$, a $q$-ary word of positive length $n$
can be represented by a unit vector in $\mathbb R^{nq}$. For two words at relative distance
$\delta$, the fraction of positions at which they differ, their vectors have inner product
$1-q\delta/(q-1)$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.4, Lemma 4.4.4, pp. 83–84. -/
theorem exists_unit_representation {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    ∃ f : (Fin n → Fin q) → EuclideanSpace ℝ (Fin n × Fin q),
      (∀ x, ‖f x‖ = 1) ∧ ∀ x y, ⟪f x, f y⟫ =
        1 - ((q : ℝ) / (q - 1)) * ((hammingDist x y : ℝ) / n) := by
  let V := EuclideanSpace ℝ (Fin n × Fin q)
  let raw (x : Fin n → Fin q) : V := WithLp.toLp 2 (fun j ↦ letter (x j.1) j.2)
  let B : ℝ := n * q * (q - 1 : ℝ)
  have hq₁ : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hB : 0 < B := by dsimp [B]; positivity
  have dot (x y : Fin n → Fin q) : ⟪raw x, raw y⟫ = B - (hammingDist x y : ℝ) * q ^ 2 := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [raw, RCLike.inner_apply, conj_trivial]
    simp_rw [mul_comm (letter (y _) _), letter_inner]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
    simp only [hammingDist, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      sum_mul, ite_mul, one_mul, zero_mul, nsmul_eq_mul, B]
    ring
  let f (x : Fin n → Fin q) := (√B)⁻¹ • raw x
  have inner_f (x y : Fin n → Fin q) : ⟪f x, f y⟫ =
      1 - ((q : ℝ) / (q - 1)) * ((hammingDist x y : ℝ) / n) := by
    simp only [f, real_inner_smul_left, real_inner_smul_right, dot]
    have hsq : √B * √B = B := Real.mul_self_sqrt hB.le
    have hs : √B ≠ 0 := (sqrt_pos.mpr hB).ne'
    field_simp [hs, (sub_pos.mpr hq₁).ne']
    dsimp [B] at hsq ⊢
    nlinarith [congrArg (fun t : ℝ ↦ t * n * (q - 1)) hsq,
      congrArg (fun t : ℝ ↦ t * (hammingDist x y) * q) hsq]
  refine ⟨f, fun x ↦ ?_, inner_f⟩
  have h := inner_f x x
  rw [real_inner_self_eq_norm_sq] at h
  simp only [hammingDist_self, Nat.cast_zero, zero_div, mul_zero, sub_zero] at h
  nlinarith [norm_nonneg (f x)]

end MathlibExt.Combinatorics.Coding.SphericalHamming
