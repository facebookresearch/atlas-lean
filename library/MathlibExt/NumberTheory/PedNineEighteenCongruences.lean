/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import MathlibExt.NumberTheory.PedOverpartitionsDissectionsDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.EtaTransform
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPendCountTwentySevenMulAddNineteen
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesQEulerProductPowPrimePowCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionRatioFourOne

/-!
# Congruences modulo 9 and 27 for `[9, 18]`-overpartitions with even parts distinct

Write `fₖ` for the Euler product at `qᵏ`. We extract coefficients in progressions modulo 3,
clearing the denominators before each extraction. In the progression `9n + 7` a factor of 12
lets us reduce the remaining quotient modulo 9. The progression `81n + 61` then has series
`9 (f₃ f₆)²` modulo 27, so its classes 1 and 2 vanish. A last dissection of `(f₁ f₂)²`
settles the progression `729n + 547`.

## References

* [Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
  Even Parts Distinct* (equations (10)–(12), (14)–(15), (77)–(78), (81), and
  Theorem 7)][harishkumar2025overpartitions].
-/

open PowerSeries

namespace MetaMathlibExt
namespace PedNineEighteen

noncomputable section

local notation "𝔣" => qEulerProduct
local notation "σ" => expand (R := ℤ) 3 (by decide)

-- The three subsequences and the inverse operation of interleaving them.
private def part (i : ℕ) : ℤ⟦X⟧ →+ ℤ⟦X⟧ where
  toFun F := mk fun n => coeff (3 * n + i) F
  map_zero' := by ext; simp
  map_add' F G := by ext; simp

private lemma coeff_part (i n : ℕ) (F : ℤ⟦X⟧) :
    coeff n (part i F) = coeff (3 * n + i) F := coeff_mk n (fun m => coeff (3 * m + i) F)

private def interleave (A B C : ℤ⟦X⟧) : ℤ⟦X⟧ := σ A + X * σ B + X ^ 2 * σ C

private lemma part_interleave (i : ℕ) (hi : i < 3) (A B C : ℤ⟦X⟧) :
    part i (interleave A B C) = if i = 0 then A else if i = 1 then B else C := by
  ext n
  have pick (j : ℕ) (hj : j < 3) (F : ℤ⟦X⟧) :
      coeff (3 * n + i) (X ^ j * σ F) = if i = j then coeff n F else 0 := by
    by_cases h : i = j
    · subst j
      rw [coeff_X_pow_mul, coeff_expand_mul, ite_eq_left rfl]
    rw [ite_eq_right h, coeff_X_pow_mul']
    split
    · exact coeff_expand_of_not_dvd _ _ _ (by omega)
    · rfl
  have h₀ := pick 0 (by decide) A
  have h₁ := pick 1 (by decide) B
  rw [pow_zero, one_mul] at h₀
  rw [pow_one] at h₁
  rw [coeff_part, interleave, map_add, map_add, h₀, h₁, pick 2 (by decide)]
  interval_cases i <;> simp

private lemma decompose (F : ℤ⟦X⟧) : interleave (part 0 F) (part 1 F) (part 2 F) = F := by
  ext n
  have h := part_interleave (n % 3) (by omega) (part 0 F) (part 1 F) (part 2 F)
  have eq : (if n % 3 = 0 then part 0 F else if n % 3 = 1 then part 1 F else part 2 F) =
      part (n % 3) F := by
    split_ifs <;> exact congrArg (fun j => part j F) (by omega)
  rw [eq] at h
  simpa only [coeff_part, Nat.div_add_mod] using congrArg (coeff (n / 3)) h

private lemma part_mul (i : ℕ) (hi : i < 3) (D F : ℤ⟦X⟧) :
    part i (σ D * F) = D * part i F := by
  have h : σ D * F = interleave (D * part 0 F) (D * part 1 F) (D * part 2 F) := by
    conv_lhs => rhs; rw [← decompose F]
    simp only [interleave, map_mul]
    ring
  rw [h, part_interleave i hi]
  interval_cases i <;> simp

private lemma part_num (i : ℕ) {k : ℕ} [k.AtLeastTwo] (F : ℤ⟦X⟧) :
    part i (ofNat(k) * F) = ofNat(k) * part i F := by
  ext n
  simp only [coeff_part, coeff_ofNat_mul]

private lemma part_shift (i : ℕ) (F : ℤ⟦X⟧) : part (i + 1) (X * F) = part i F := by
  ext n
  simpa only [coeff_part, pow_one, add_assoc] using coeff_X_pow_mul F 1 (3 * n + i)

private lemma unit_f (k : ℕ) (hk : 1 ≤ k := by decide) : IsUnit (𝔣 k) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_qEulerProduct hk]
  exact isUnit_one

open QPochhammer one_div_f1_pow_four_eight_twelve_two_dissection

local notation "P" => PowerSeries.mk pedNineEighteen

-- Apply the analytic dissection (15) to (77), clearing the denominators of the three terms.
private lemma first_dissection :
    σ (𝔣 1 ^ 4 * 𝔣 3 * 𝔣 12 ^ 3) * P =
      interleave (𝔣 1 * 𝔣 4 * 𝔣 6 ^ 6) (𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 12 ^ 3)
        (2 * 𝔣 1 * 𝔣 2 * 𝔣 6 ^ 3 * 𝔣 12 ^ 3) := by
  apply (((unit_f 1).mul (unit_f 9)).mul (unit_f 36)).mul_left_cancel
  rw [mul_left_comm, pedNineEighteen_generatingFunction]
  simp (disch := decide) only [interleave, map_mul, map_pow, map_ofNat, expand_qEulerProduct]
  have r (k : ℕ) (hk : k ≠ 0 := by decide) := represents_euler k hk
  have two : Represents 2 (fun _ => 2) := by simpa using represents_const 2
  have lhs := (((r 3).pow 4 |>.mul (r 9)).mul ((r 36).pow 3)).mul ((r 4).mul ((r 18).pow 2))
  have rhs := (((r 1).mul (r 9)).mul (r 36)).mul <|
    ((((r 3).mul (r 12)).mul ((r 18).pow 6)).add <| represents_X.mul <|
      (((r 6).pow 2).mul ((r 9).pow 3)).mul ((r 36).pow 3)).add <|
    (represents_X.pow 2).mul <| (((two.mul (r 3)).mul (r 6)).mul ((r 18).pow 3)).mul
      ((r 36).pow 3)
  refine lhs.eq_of_eval rhs ?_
  intro q _ hq
  have lt (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have ne (k : ℕ) (hk : k ≠ 0) : eulerFunction (q ^ k) ≠ 0 := by
    rw [eulerFunction_eq_tprod (lt k hk)]
    exact ColoredPartitionsJensen.eulerP_ne_zero (lt k hk)
  have h := qPochhammer_three_dissection_ratio_four_one q hq
  have e (k : ℕ) (hk : k ≠ 0) := qPochhammerInfRaw_eq_eulerFunction (lt k hk)
  simp (disch := decide) only [e, qPochhammerInfRaw_eq_eulerFunction hq] at h
  have h₁ := ne 1 one_ne_zero
  rw [pow_one] at h₁
  field_simp [h₁, ne 3 (by decide), ne 18 (by decide), ne 36 (by decide)] at h
  simp only [id_eq, pow_one]
  linear_combination eulerFunction (q ^ 9) * eulerFunction (q ^ 36) * h

-- Equation (78) gives the series for the progression 3n + 1.
private lemma three_one : 𝔣 1 ^ 4 * part 1 P = 𝔣 2 ^ 2 * 𝔣 3 ^ 2 := by
  have h := congrArg (part 1) first_dissection
  rw [part_mul 1 (by decide), part_interleave 1 (by decide), ite_eq_right (by decide),
    ite_eq_left rfl] at h
  apply ((unit_f 3).mul ((unit_f 12).pow 3)).mul_left_cancel
  linear_combination h

-- The dissections of ψ(q) = f₂²/f₁ and φ(-q) = f₁²/f₂ use the same two series T and U.
-- Their denominators are σ Dψ and σ Dφ respectively.
local notation "T" => (𝔣 2 * 𝔣 3 ^ 3)
local notation "U" => (𝔣 1 * 𝔣 6 ^ 3)
local notation "Dψ" => (𝔣 1 * 𝔣 3 * 𝔣 6)
local notation "Dφ" => (𝔣 2 * 𝔣 3 * 𝔣 6)
local notation "R" => part 2 (part 1 P)

-- Only the pairs of residue indices (0, 2), (1, 1) and (2, 0) contribute to this class.
private lemma quadratic_square (A B C : ℤ⟦X⟧) :
    part 2 (interleave A B C ^ 2) = B ^ 2 + 2 * A * C := by
  have h : interleave A B C ^ 2 =
      interleave (A ^ 2 + 2 * X * B * C) (2 * A * B + X * C ^ 2) (B ^ 2 + 2 * A * C) := by
    simp only [interleave, map_add, map_mul, map_pow, map_ofNat, expand_X]
    ring
  rw [h, part_interleave 2 (by decide)]
  simp

-- The generating function in progression 9n + 7, equation (81).
private lemma nine_seven : 𝔣 1 ^ 12 * R = 12 * 𝔣 2 ^ 6 * 𝔣 3 ^ 6 := by
  let D := 𝔣 1 ^ 8 * 𝔣 6 ^ 3
  let H := interleave (T ^ 2) (2 * T * U) (4 * U ^ 2)
  have inv : σ D * 𝔣 2 = 𝔣 1 ^ 2 * σ (𝔣 2 ^ 2) * H := by
    simp (disch := decide) only [D, H, interleave, map_mul, map_pow, map_ofNat,
      expand_qEulerProduct]
    linear_combination f2_div_f1_sq_dissection
  have h : σ (D ^ 2) * part 1 P = σ (𝔣 1 ^ 2 * 𝔣 2 ^ 4) * H ^ 2 := by
    apply ((unit_f 1).pow 4).mul_left_cancel
    rw [mul_left_comm, three_one, map_pow]
    calc
      _ = (σ D * 𝔣 2) ^ 2 * 𝔣 3 ^ 2 := by ring
      _ = _ := by
        rw [inv]
        simp (disch := decide) only [map_pow, map_mul, expand_qEulerProduct]
        ring
  have he := congrArg (part 2) h
  rw [part_mul 2 (by decide), part_mul 2 (by decide), quadratic_square] at he
  apply (((unit_f 1).pow 4).mul ((unit_f 6).pow 6)).mul_left_cancel
  unfold D at he
  linear_combination he

private lemma psi : σ Dψ * 𝔣 2 ^ 2 = 𝔣 1 * (σ T + X * σ U) := by
  simp (disch := decide) only [map_pow, map_mul, expand_qEulerProduct]
  linear_combination f2_sq_div_f1_dissection

private lemma phi : σ Dφ * 𝔣 1 ^ 2 = 𝔣 2 * (σ T - 2 * X * σ U) := by
  simp (disch := decide) only [map_pow, map_mul, expand_qEulerProduct]
  linear_combination qEulerProduct_sq_div_three_dissection

-- Write the congruences for Euler products as divisibilities in the series ring.
private lemma euler_dvd (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (3 : ℤ⟦X⟧) ^ j ∣ 𝔣 (3 * k) ^ (3 ^ (j - 1)) - 𝔣 k ^ (3 ^ j) := by
  have h (n : ℕ) : (3 : ℤ) ^ j ∣ coeff n (𝔣 (3 * k) ^ (3 ^ (j - 1)) - 𝔣 k ^ (3 ^ j)) := by
    simpa only [map_sub, Nat.mul_one, Nat.cast_ofNat] using Int.modEq_iff_dvd.mp
      (qEulerProduct_pow_prime_pow_congruence 3 j 1 k (by decide) hj le_rfl hk n)
  choose w hw using h
  refine ⟨mk w, PowerSeries.ext fun n => ?_⟩
  rw [show (3 : ℤ⟦X⟧) ^ j = (↑(3 ^ j : ℕ) : ℤ⟦X⟧) by simp, coeff_natCast_mul, coeff_mk]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hw n

-- Modulo 27, the factor 12 in (81) lets us replace f₁⁹ by f₃³. Then cube (10).
private lemma dissect_nine_seven :
    27 ∣ σ (Dψ ^ 3) * R - σ (12 * 𝔣 1 ^ 3) *
      interleave (T ^ 3 + X * U ^ 3) (3 * T ^ 2 * U) (3 * T * U ^ 2) := by
  have cube (A B : ℤ⟦X⟧) :
      interleave (A ^ 3 + X * B ^ 3) (3 * A ^ 2 * B) (3 * A * B ^ 2) = (σ A + X * σ B) ^ 3 := by
    simp only [interleave, map_add, map_mul, map_pow, map_ofNat, expand_X]
    ring
  have hp : σ Dψ ^ 3 * 𝔣 2 ^ 6 = 𝔣 1 ^ 3 * (σ T + X * σ U) ^ 3 := by
    calc
      _ = (σ Dψ * 𝔣 2 ^ 2) ^ 3 := by ring
      _ = _ := by rw [psi, mul_pow]
  have he : σ (12 * 𝔣 1 ^ 3) = 12 * 𝔣 3 ^ 3 := by
    rw [map_mul, map_ofNat, map_pow, expand_qEulerProduct 3 1 (by decide) one_ne_zero]
  obtain ⟨W, hW⟩ : (9 : ℤ⟦X⟧) ∣ 𝔣 3 ^ 3 - 𝔣 1 ^ 9 := by
    rw [show (9 : ℤ⟦X⟧) = 3 ^ 2 by norm_num]
    exact euler_dvd 2 1 (by decide) le_rfl
  rw [cube, he, map_pow]
  apply ((unit_f 1).pow 12).dvd_mul_left.mp
  refine ⟨4 * σ Dψ ^ 3 * 𝔣 2 ^ 6 * 𝔣 3 ^ 3 * W, ?_⟩
  calc
    _ = σ Dψ ^ 3 * (𝔣 1 ^ 12 * R) -
        12 * 𝔣 1 ^ 9 * 𝔣 3 ^ 3 * (𝔣 1 ^ 3 * (σ T + X * σ U) ^ 3) := by ring
    _ = _ := by
      rw [nine_seven, ← hp]
      linear_combination 12 * σ Dψ ^ 3 * 𝔣 2 ^ 6 * 𝔣 3 ^ 3 * hW

private lemma twentySeven_seven :
    27 ∣ 𝔣 3 ^ 3 * 𝔣 6 ^ 3 * part 0 R - 12 * (T ^ 3 + X * U ^ 3) ∧
      9 ∣ part 1 R ∧ 9 ∣ part 2 R := by
  obtain ⟨W, hW⟩ := dissect_nine_seven
  have h₀ := congrArg (part 0) hW
  have h₁ := congrArg (part 1) hW
  have h₂ := congrArg (part 2) hW
  simp (disch := decide) only [map_sub, part_mul, part_interleave, part_num,
    ite_eq_left, ite_eq_right] at h₀ h₁ h₂
  have hd := (((unit_f 1).mul (unit_f 3)).mul (unit_f 6)).pow 3
  refine ⟨((unit_f 1).pow 3).dvd_mul_left.mp ?_, hd.dvd_mul_left.mp ?_, hd.dvd_mul_left.mp ?_⟩
  · exact ⟨part 0 W, by linear_combination h₀⟩
  · exact ⟨4 * 𝔣 1 ^ 3 * T ^ 2 * U + 3 * part 1 W, by linear_combination h₁⟩
  · exact ⟨4 * 𝔣 1 ^ 3 * T * U ^ 2 + 3 * part 2 W, by linear_combination h₂⟩

local notation "D" => (Dφ * Dψ)
local notation "J" => interleave (T ^ 2) (-(T * U)) (-2 * U ^ 2)

-- Multiplying the dissection of f₁ f₂ by φ or ψ recovers just the required parts of the
-- two cubes; squaring it handles the final progression.
private lemma cube_projections :
    part 1 (𝔣 1 ^ 3) = -3 * 𝔣 3 ^ 3 ∧ part 2 (𝔣 2 ^ 3) = -3 * 𝔣 6 ^ 3 ∧
      3 ∣ part 2 ((𝔣 1 * 𝔣 2) ^ 2) := by
  have prod : σ D * (𝔣 1 * 𝔣 2) = J := by
    simp (disch := decide) only [interleave, map_neg, map_ofNat, map_mul, map_pow,
      expand_qEulerProduct]
    linear_combination f1_f2_dissection
  have hφ := ((unit_f 2).mul (unit_f 3)).mul (unit_f 6)
  have hψ := ((unit_f 1).mul (unit_f 3)).mul (unit_f 6)
  have hd := hφ.mul hψ
  refine ⟨?_, ?_, ?_⟩
  · have h : σ (Dφ * D) * 𝔣 1 ^ 3 = σ T * J - 2 * (σ U * (X * J)) := by
      rw [← prod, map_mul]
      linear_combination σ D * 𝔣 1 * phi
    have e := congrArg (part 1) h
    rw [map_sub, part_num, part_mul 1 (by decide), part_mul 1 (by decide),
      part_mul 1 (by decide), part_shift 0] at e
    simp (disch := decide) only [part_interleave, ite_eq_left, ite_eq_right] at e
    apply (hφ.mul hd).mul_left_cancel
    linear_combination e
  · have h : σ (Dψ * D) * 𝔣 2 ^ 3 = σ T * J + σ U * (X * J) := by
      rw [← prod, map_mul]
      linear_combination σ D * 𝔣 2 * psi
    have e := congrArg (part 2) h
    rw [map_add, part_mul 2 (by decide), part_mul 2 (by decide), part_mul 2 (by decide),
      part_shift 1] at e
    simp (disch := decide) only [part_interleave, ite_eq_left, ite_eq_right] at e
    apply (hψ.mul hd).mul_left_cancel
    linear_combination e
  · apply (hd.pow 2).dvd_mul_left.mp
    rw [← part_mul 2 (by decide), map_pow, ← mul_pow, prod, quadratic_square]
    exact ⟨-(T ^ 2 * U ^ 2), by ring⟩

-- After extracting 3n + 2, the two surviving terms both have a multiple of 9 in front.
private lemma reduce_cubes (a b c d : ℤ⟦X⟧) (ha : 3 ∣ c - a ^ 3) (hb : 3 ∣ d - b ^ 3) :
    27 ∣ -36 * (a ^ 9 * d ^ 3 + b ^ 9 * c ^ 3) - a ^ 3 * b ^ 3 * (9 * (c * d) ^ 2) := by
  obtain ⟨u, hu⟩ := ha.trans (sub_dvd_pow_sub_pow _ _ 3)
  obtain ⟨v, hv⟩ := hb.trans (sub_dvd_pow_sub_pow _ _ 3)
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  refine ⟨4 * (u * d ^ 3 + v * c ^ 3) + (c * d) ^ 2 * (r * d + a ^ 3 * s) -
    3 * (c * d) ^ 3, ?_⟩
  linear_combination 36 * d ^ 3 * hu + 36 * c ^ 3 * hv +
    9 * (c * d) ^ 2 * d * hr + 9 * (c * d) ^ 2 * a ^ 3 * hs

local notation "L" => part 2 (part 0 R)

private lemma eightyOne_sixtyOne : 27 ∣ L - 9 * σ ((𝔣 1 * 𝔣 2) ^ 2) := by
  obtain ⟨W, hW⟩ := twentySeven_seven.1
  have h₁ : 𝔣 3 ^ 3 * 𝔣 6 ^ 3 = σ (𝔣 1 ^ 3 * 𝔣 2 ^ 3) := by
    simp (disch := decide) only [map_mul, map_pow, expand_qEulerProduct]
  have h₂ : T ^ 3 + X * U ^ 3 = σ (𝔣 1 ^ 9) * 𝔣 2 ^ 3 + σ (𝔣 2 ^ 9) * (X * 𝔣 1 ^ 3) := by
    simp (disch := decide) only [map_pow, expand_qEulerProduct]
    ring
  rw [h₁, h₂] at hW
  have h := congrArg (part 2) hW
  rw [map_sub, part_num, map_add, part_mul 2 (by decide), part_mul 2 (by decide),
    part_mul 2 (by decide), part_shift 1, cube_projections.1, cube_projections.2.1,
    part_num] at h
  have ha : (3 : ℤ⟦X⟧) ∣ 𝔣 3 - 𝔣 1 ^ 3 := by simpa using euler_dvd 1 1 le_rfl le_rfl
  have hb : (3 : ℤ⟦X⟧) ∣ 𝔣 6 - 𝔣 2 ^ 3 := by
    simpa using euler_dvd 1 2 le_rfl (by decide)
  obtain ⟨V, hV⟩ := reduce_cubes _ _ _ _ ha hb
  apply (((unit_f 1).pow 3).mul ((unit_f 2).pow 3)).dvd_mul_left.mp
  refine ⟨part 2 W + V, ?_⟩
  simp (disch := decide) only [map_pow, map_mul, expand_qEulerProduct]
  linear_combination h + hV

private lemma last_three : 27 ∣ part 1 L ∧ 27 ∣ part 2 L ∧ 27 ∣ part 2 (part 0 L) := by
  obtain ⟨W, hW⟩ := eightyOne_sixtyOne
  have h (A : ℤ⟦X⟧) : σ A = interleave A 0 0 := by simp [interleave]
  rw [h] at hW
  have h₀ := congrArg (part 0) hW
  have h₁ := congrArg (part 1) hW
  have h₂ := congrArg (part 2) hW
  simp (disch := decide) only [map_sub, part_num, part_interleave, ite_eq_left, ite_eq_right,
    mul_zero, sub_zero] at h₀ h₁ h₂
  refine ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ?_⟩
  obtain ⟨V, hV⟩ := cube_projections.2.2
  have e := congrArg (part 2) h₀
  rw [map_sub, part_num, hV, part_num] at e
  exact ⟨part 2 (part 0 W) + V, by linear_combination e⟩

private lemma coeff_congr_zero {F : ℤ⟦X⟧} {k : ℕ} [k.AtLeastTwo] (h : ofNat(k) ∣ F) (n : ℕ) :
    coeff n F ≡ 0 [ZMOD ofNat(k)] := by
  obtain ⟨W, rfl⟩ := h
  rw [coeff_ofNat_mul, Int.modEq_zero_iff_dvd]
  exact dvd_mul_right _ _

end
end PedNineEighteen

open PedNineEighteen

/-- **Congruences modulo 9 and 27 for [9, 18]-overpartitions with even parts distinct.** Let
$\mathrm{ped}_{9,18}(n)$ be the number of $[9, 18]$-overpartitions of $n$ with even parts
distinct. For every $n \ge 0$, $\mathrm{ped}_{9,18}(27n + 16)$ and $\mathrm{ped}_{9,18}(27n + 25)$
are divisible by $9$, and $\mathrm{ped}_{9,18}(243n + 142)$, $\mathrm{ped}_{9,18}(243n + 223)$ and
$\mathrm{ped}_{9,18}(729n + 547)$ are divisible by $27$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 7 (`integers-2025-A69-thm-7`). -/
public theorem pedNineEighteen_congruences_mod_nine_twentySeven (n : ℕ) :
    pedNineEighteen (27 * n + 16) ≡ 0 [ZMOD 9] ∧ pedNineEighteen (27 * n + 25) ≡ 0 [ZMOD 9] ∧
      pedNineEighteen (243 * n + 142) ≡ 0 [ZMOD 27] ∧
      pedNineEighteen (243 * n + 223) ≡ 0 [ZMOD 27] ∧
      pedNineEighteen (729 * n + 547) ≡ 0 [ZMOD 27] := by
  have h := And.intro (coeff_congr_zero twentySeven_seven.2.1 n) <|
    And.intro (coeff_congr_zero twentySeven_seven.2.2 n) <|
    And.intro (coeff_congr_zero last_three.1 n) <|
    And.intro (coeff_congr_zero last_three.2.1 n) (coeff_congr_zero last_three.2.2 n)
  simp only [coeff_part, coeff_mk] at h
  ring_nf at h ⊢
  exact h

end MetaMathlibExt
