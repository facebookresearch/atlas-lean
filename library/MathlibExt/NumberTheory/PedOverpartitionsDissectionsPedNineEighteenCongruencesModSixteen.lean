/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductFourthTwoDissection
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
public import MathlibExt.NumberTheory.RamanujanFiveDissection
public import MathlibExt.NumberTheory.PedOverpartitionsDissectionsQPochhammerInfSevenDissection
public import MathlibExt.NumberTheory.PedOverpartitionsDissectionsDefs

import Mathlib.RingTheory.Localization.FractionRing
import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.EtaTransform
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionCube
import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionRatioFourOne

/-!
# Congruences modulo 16 and 8 for `[9, 18]`-overpartitions

The 3-dissections of Euler quotients give a progression modulo 16 that recurs after four
coefficient extractions. Its even and odd subsequences give the two Euler powers modulo
16 and the pentagonal criterion modulo 8. The Euler powers yield the progressions at
powers of 5 and 7.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

namespace PedNineEighteenModSixteen

open MetaMathlibExt.QPochhammer
open one_div_f1_pow_four_eight_twelve_two_dissection

noncomputable section

local notation "S" => ℤ⟦X⟧
local notation "K" => FractionRing S
local notation "ι" => algebraMap S K
local notation "E₃" => expand 3 (by decide) (R := ℤ)

private def reciprocal (k : ℕ) : S := invOfUnit (𝔣 k) 1

@[simp] private lemma reciprocal_mul (k : ℕ) [NeZero k] : reciprocal k * 𝔣 k = 1 :=
  invOfUnit_mul _ _ (by simp [constantCoeff_qEulerProduct (Nat.pos_of_ne_zero (NeZero.ne k))])

private lemma euler_ne (k : ℕ) [NeZero k] : 𝔣 k ≠ 0 := by
  intro h
  simpa [h] using reciprocal_mul k

private lemma fraction_euler_ne (k : ℕ) [NeZero k] : ι (𝔣 k) ≠ 0 := by
  simpa only [map_zero] using (IsFractionRing.injective S K).ne (euler_ne k)

@[simp] private lemma fraction_reciprocal (k : ℕ) [NeZero k] :
    ι (reciprocal k) = (ι (𝔣 k))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, reciprocal_mul, map_one]

@[simp] private lemma expand_euler (p k : ℕ) (hp : p ≠ 0) [NeZero k] :
    expand p hp (𝔣 k) = 𝔣 (p * k) :=
  expand_qEulerProduct p k hp (NeZero.ne k)

@[simp] private lemma expand_reciprocal (p k : ℕ) (hp : p ≠ 0) [NeZero k] :
    expand p hp (reciprocal k) = reciprocal (p * k) := by
  have : NeZero (p * k) := ⟨mul_ne_zero hp (NeZero.ne k)⟩
  have h : expand p hp (reciprocal k) * 𝔣 (p * k) = 1 := by
    rw [← expand_euler p k hp, ← map_mul, reciprocal_mul, map_one]
  calc
    expand p hp (reciprocal k) =
        (expand p hp (reciprocal k) * 𝔣 (p * k)) * reciprocal (p * k) := by
      rw [mul_assoc, mul_comm (𝔣 (p * k)), reciprocal_mul, mul_one]
    _ = _ := by rw [h, one_mul]

private def extract {R : Type*} [Semiring R] (p r : ℕ) (A : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff (p * n + r) A

@[simp] private lemma coeff_extract {R : Type*} [Semiring R] (p r n : ℕ) (A : R⟦X⟧) :
    coeff n (extract p r A) = coeff (p * n + r) A := coeff_mk _ _

@[simp] private lemma extract_add {R : Type*} [Semiring R] (p r : ℕ) (A B : R⟦X⟧) :
    extract p r (A + B) = extract p r A + extract p r B := by
  ext n
  simp

@[simp] private lemma extract_C_mul {R : Type*} [CommSemiring R]
    (p r : ℕ) (c : R) (A : R⟦X⟧) :
    extract p r (C c * A) = C c * extract p r A := by
  ext n
  simp

private lemma extract_shift {R : Type*} [CommRing R] {p : ℕ}
    (hp : p ≠ 0) {r s : ℕ} (hr : r < p) (hs : s < p) (A : R⟦X⟧) :
    extract p r (X ^ s * expand p hp A) = if r = s then A else 0 := by
  ext n
  rw [coeff_extract, coeff_X_pow_mul']
  split_ifs with h hEq hEq
  · subst s
    rw [Nat.add_sub_cancel, coeff_expand_mul]
  · apply coeff_expand_of_not_dvd
    rintro ⟨j, hj⟩
    have h₁ : p * n ≤ p * j + s := by omega
    have h₂ : p * j ≤ p * n + r := by omega
    have h₃ : p * j < p * (n + 1) := by rw [Nat.mul_succ]; omega
    have h₄ : p * n < p * (j + 1) := by rw [Nat.mul_succ]; omega
    have hjn := Nat.lt_of_mul_lt_mul_left h₃
    have hnj := Nat.lt_of_mul_lt_mul_left h₄
    have : j = n := by omega
    subst j
    exact hEq (by omega)
  · subst s
    omega
  · simp

private lemma extract_shift_self {R : Type*} [CommRing R] {p s : ℕ}
    (hp : p ≠ 0) (hs : s < p) (A : R⟦X⟧) :
    extract p s (X ^ s * expand p hp A) = A := by simp [extract_shift hp hs hs]

private def reduce (m : ℕ) : S →+* (ZMod m)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod m))

private lemma coeff_reduce (m n : ℕ) (A : S) :
    coeff n (reduce m A) = ((coeff n A : ℤ) : ZMod m) := coeff_map _ _ _

private lemma reduce_extract (m p r : ℕ) (A : S) :
    reduce m (extract p r A) = extract p r (reduce m A) := by
  ext n
  simp only [coeff_reduce, coeff_extract]

private lemma reduce_C (m : ℕ) (c : ℤ) : reduce m (C c) = C (c : ZMod m) :=
  map_C _ _

private lemma reduce_scalar (m : ℕ) (a b : ℤ) (h : (a : ZMod m) = (b : ZMod m)) (A : S) :
    reduce m (C a * A) = reduce m (C b * A) := by
  rw [map_mul, map_mul, reduce_C, reduce_C, h]

private lemma reduce_scalars (m : ℕ) (a b c : ℤ)
    (h : ((a * b : ℤ) : ZMod m) = (c : ZMod m)) (A : S) :
    reduce m (C a * (C b * A)) = reduce m (C c * A) := by
  rw [← mul_assoc, ← map_mul]
  exact reduce_scalar m (a * b) c h A

private lemma scale_reduce (m d : ℕ) (c : ℤ) (hc : (d : ℤ) ∣ c) {A B : S}
    (h : reduce m A = reduce m B) :
    reduce (m * d) (C c * A) = reduce (m * d) (C c * B) := by
  ext n
  simp only [coeff_reduce, coeff_C_mul]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).2
  rw [Int.modEq_iff_dvd]
  rw [← mul_sub, Nat.cast_mul]
  rw [mul_comm (m : ℤ)]
  refine mul_dvd_mul hc (Int.modEq_iff_dvd.mp ?_)
  exact (ZMod.intCast_eq_intCast_iff _ _ m).mp (by
    simpa only [coeff_reduce] using congrArg (coeff n) h)

private lemma scale_four {A B : S} (h : reduce 4 A = reduce 4 B) :
    reduce 16 (12 * A) = reduce 16 (12 * B) := by
  simpa using scale_reduce 4 4 12 (by decide) h

private lemma scale_two {A B : S} (h : reduce 2 A = reduce 2 B) :
    reduce 16 (8 * A) = reduce 16 (8 * B) := by
  simpa using scale_reduce 2 8 8 (by decide) h

private lemma reduce_fourth (k : ℕ) (hk : 0 < k) :
    reduce 4 (𝔣 k) ^ 4 = reduce 4 (𝔣 (2 * k)) ^ 2 := by
  simpa [reduce] using map_qEulerProduct_pow_mul_four_zmod_four k 1 hk

private lemma reduce_square (k : ℕ) (hk : 0 < k) :
    reduce 2 (𝔣 k) ^ 2 = reduce 2 (𝔣 (2 * k)) := by
  ext n
  rw [← map_pow, coeff_reduce, coeff_reduce]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  simpa [mul_comm k] using qEulerProduct_iterated_primePower_congruence 2 1 k 1 1
    Nat.prime_two hk (by decide) (by decide) (by decide) n

private lemma reduce_reciprocal (m k : ℕ) [NeZero k] :
    reduce m (reciprocal k) * reduce m (𝔣 k) = 1 := by
  rw [← map_mul, reciprocal_mul, map_one]

private lemma raw_euler (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    eulerFunction (q ^ k) = qPochhammerInfRaw (q ^ k) (q ^ k) := by
  have h : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hk
  exact (qPochhammerInfRaw_eq_eulerFunction h).symm

private lemma complex_euler_ne (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    eulerFunction (q ^ k) ≠ 0 := by
  have h : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hk
  rw [eulerFunction_eq_tprod h]
  exact ColoredPartitionsJensen.eulerP_ne_zero h

private lemma raw_euler_one (q : ℂ) (hq : ‖q‖ < 1) :
    eulerFunction q = qPochhammerInfRaw q q := by
  simpa only [pow_one] using raw_euler q hq 1 (by decide)

private lemma complex_euler_one_ne (q : ℂ) (hq : ‖q‖ < 1) : eulerFunction q ≠ 0 := by
  simpa only [pow_one] using complex_euler_ne q hq 1 (by decide)

private lemma ratio_cleared :
    𝔣 4 * (𝔣 3 ^ 4 * 𝔣 36 ^ 2 * 𝔣 18 ^ 2) =
      𝔣 1 * (𝔣 12 * 𝔣 3 * 𝔣 18 ^ 6 + X * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 36 ^ 3 +
        2 * X ^ 2 * 𝔣 3 * 𝔣 6 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3) := by
  have h (k : ℕ) (hk : k ≠ 0) := represents_euler k hk
  have h₁ := h 1 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  have h₆ := h 6 (by decide)
  have h₉ := h 9 (by decide)
  have h₁₂ := h 12 (by decide)
  have h₁₈ := h 18 (by decide)
  have h₃₆ := h 36 (by decide)
  have hc : Represents 2 (fun _ ↦ 2) := by simpa using represents_const 2
  have hleft := h₄.mul (((h₃.pow 4).mul (h₃₆.pow 2)).mul (h₁₈.pow 2))
  have hmain := (h₁₂.mul h₃).mul (h₁₈.pow 6)
  have hlinear := ((represents_X.mul (h₆.pow 2)).mul (h₉.pow 3)).mul (h₃₆.pow 3)
  have hquad := ((((hc.mul (represents_X.pow 2)).mul h₃).mul h₆).mul
    (h₁₈.pow 3)).mul (h₃₆.pow 3)
  apply hleft.eq_of_eval (h₁.mul ((hmain.add hlinear).add hquad))
  intro q _ hq
  have he := qPochhammer_three_dissection_ratio_four_one q hq
  simp only [← raw_euler_one q hq, ← raw_euler q hq 3 (by decide),
    ← raw_euler q hq 4 (by decide), ← raw_euler q hq 6 (by decide),
    ← raw_euler q hq 9 (by decide), ← raw_euler q hq 12 (by decide),
    ← raw_euler q hq 18 (by decide), ← raw_euler q hq 36 (by decide)] at he
  field_simp [complex_euler_one_ne q hq, complex_euler_ne q hq 3 (by decide),
    complex_euler_ne q hq 36 (by decide), complex_euler_ne q hq 18 (by decide)] at he
  simp only [id_eq, pow_one]
  linear_combination he

private lemma first_extraction :
    extract 3 1 (PowerSeries.mk pedNineEighteen) =
      𝔣 3 ^ 2 * (𝔣 2 * reciprocal 1 ^ 2) ^ 2 := by
  have h : PowerSeries.mk pedNineEighteen =
      X ^ 0 * E₃ (𝔣 4 * 𝔣 6 ^ 6 * reciprocal 1 ^ 3 * reciprocal 3 * reciprocal 12 ^ 3) +
      X ^ 1 * E₃ (𝔣 3 ^ 2 * (𝔣 2 * reciprocal 1 ^ 2) ^ 2) +
      X ^ 2 * E₃ (2 * 𝔣 2 * 𝔣 6 ^ 3 * reciprocal 1 ^ 3 * reciprocal 3) := by
    apply IsFractionRing.injective S K
    have hp := congrArg ι pedNineEighteen_generatingFunction
    have hd := congrArg ι ratio_cleared
    simp only [map_mul, map_pow, map_add, map_ofNat] at hp hd
    simp only [map_mul, map_pow, map_add, map_ofNat, expand_euler, expand_reciprocal,
      fraction_reciprocal]
    norm_num [map_ofNat]
    linear_combination (norm := skip)
      (ι (𝔣 1) * ι (𝔣 9) * ι (𝔣 36))⁻¹ * hp +
      (ι (𝔣 18) ^ 2 /
        ((ι (𝔣 1) * ι (𝔣 9) * ι (𝔣 36)) * (ι (𝔣 3) ^ 4 * ι (𝔣 36) ^ 2 * ι (𝔣 18) ^ 2))) * hd
    field_simp [fraction_euler_ne 1, fraction_euler_ne 3,
      fraction_euler_ne 9, fraction_euler_ne 18, fraction_euler_ne 36]
    ring
  rw [h]
  simp only [extract_add,
    extract_shift (p := 3) (by decide) (r := 1) (s := 0) (by decide) (by decide),
    extract_shift (p := 3) (by decide) (r := 1) (s := 1) (by decide) (by decide),
    extract_shift (p := 3) (by decide) (r := 1) (s := 2) (by decide) (by decide)]
  simp

private def squareMain : S := 𝔣 2 ^ 4 * 𝔣 3 ^ 6 * reciprocal 1 ^ 8 * reciprocal 6 ^ 3
private def squareMiddle : S := 𝔣 2 ^ 3 * 𝔣 3 ^ 3 * reciprocal 1 ^ 7
private def squareLast : S := 𝔣 2 ^ 2 * 𝔣 6 ^ 3 * reciprocal 1 ^ 6

private lemma inverse_square_split :
    𝔣 2 * reciprocal 1 ^ 2 =
      E₃ squareMain + C 2 * (X * E₃ squareMiddle) + C 4 * (X ^ 2 * E₃ squareLast) := by
  apply IsFractionRing.injective S K
  have h := congrArg ι f2_div_f1_sq_dissection
  simp only [map_mul, map_add, map_pow, map_ofNat] at h
  simp only [squareMain, squareMiddle, squareLast, map_mul, map_add, map_pow,
    expand_euler, expand_reciprocal, fraction_reciprocal]
  norm_num [map_ofNat]
  linear_combination (norm := skip)
    h / (ι (𝔣 1) ^ 2 * ι (𝔣 3) ^ 8 * ι (𝔣 18) ^ 3)
  field_simp [fraction_euler_ne 1, fraction_euler_ne 3,
    fraction_euler_ne 18]
  ring

private lemma middle_product : squareMain * squareLast = squareMiddle ^ 2 := by
  calc
    _ = squareMiddle ^ 2 * (reciprocal 6 * 𝔣 6) ^ 3 := by
      unfold squareMain squareLast squareMiddle
      ring
    _ = _ := by rw [reciprocal_mul, one_pow, mul_one]

private lemma middle_mod_four :
    reduce 4 (𝔣 1 ^ 2 * squareMiddle ^ 2) = reduce 4 (𝔣 3 ^ 6) := by
  have h : reduce 4 (𝔣 2) ^ 2 * reduce 4 (reciprocal 1) ^ 4 = 1 := by
    rw [← reduce_fourth 1 (by decide), ← mul_pow, mul_comm, reduce_reciprocal, one_pow]
  simp only [squareMiddle, map_mul, map_pow]
  have h' : reduce 4 (reciprocal 1) ^ 2 * reduce 4 (𝔣 1) ^ 2 = 1 := by
    rw [← mul_pow, reduce_reciprocal, one_pow]
  calc
    _ = (reduce 4 (𝔣 2) ^ 2 * reduce 4 (reciprocal 1) ^ 4) ^ 3 *
        (reduce 4 (reciprocal 1) ^ 2 * reduce 4 (𝔣 1) ^ 2) *
        reduce 4 (𝔣 3) ^ 6 := by ring
    _ = _ := by rw [h, h', one_pow, one_mul, one_mul]

private lemma second_extraction :
    reduce 16 (extract 3 2 (extract 3 1 (PowerSeries.mk pedNineEighteen))) =
      reduce 16 (12 * 𝔣 3 ^ 6) := by
  rw [first_extraction, inverse_square_split]
  have h : 𝔣 3 ^ 2 * (E₃ squareMain + C 2 * (X * E₃ squareMiddle) +
      C 4 * (X ^ 2 * E₃ squareLast)) ^ 2 =
      X ^ 0 * E₃ (𝔣 1 ^ 2 * squareMain ^ 2) +
      C 4 * (X ^ 1 * E₃ (𝔣 1 ^ 2 * squareMain * squareMiddle)) +
      C 12 * (X ^ 2 * E₃ (𝔣 1 ^ 2 * squareMiddle ^ 2)) +
      C 16 * (X ^ 0 * E₃ (X * 𝔣 1 ^ 2 * squareMiddle * squareLast)) +
      C 16 * (X ^ 1 * E₃ (X * 𝔣 1 ^ 2 * squareLast ^ 2)) := by
    simp only [map_mul, map_pow, expand_X, expand_euler]
    norm_num
    have hmiddle := congrArg E₃ middle_product
    simp only [map_mul, map_pow] at hmiddle
    linear_combination 8 * X ^ 2 * 𝔣 3 ^ 2 * hmiddle
  rw [h]
  simp only [extract_add, extract_C_mul,
    extract_shift (p := 3) (by decide) (r := 2) (s := 0) (by decide) (by decide),
    extract_shift (p := 3) (by decide) (r := 2) (s := 1) (by decide) (by decide),
    extract_shift (p := 3) (by decide) (r := 2) (s := 2) (by decide) (by decide)]
  norm_num
  simpa using scale_four middle_mod_four

private def cubeMain : S :=
  𝔣 2 * 𝔣 3 ^ 6 * reciprocal 1 * reciprocal 6 ^ 3 +
    C 4 * (X * 𝔣 1 ^ 2 * 𝔣 6 ^ 6 * reciprocal 2 ^ 2 * reciprocal 3 ^ 3)

private lemma cube_cleared :
    𝔣 1 ^ 3 * (𝔣 3 * 𝔣 18 ^ 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3) =
      𝔣 6 ^ 3 * 𝔣 9 ^ 9 +
      4 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9 +
      C (-3) * X * 𝔣 3 * 𝔣 18 ^ 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 := by
  have h₁ := represents_euler 1 (by decide)
  have h₃ := represents_euler 3 (by decide)
  have h₆ := represents_euler 6 (by decide)
  have h₉ := represents_euler 9 (by decide)
  have h₁₈ := represents_euler 18 (by decide)
  have hc : Represents 4 (fun _ ↦ 4) := by simpa using represents_const 4
  have hleft := (h₁.pow 3).mul ((((h₃.mul (h₁₈.pow 3)).mul (h₆.pow 2))).mul (h₉.pow 3))
  have hmain := (h₆.pow 3).mul (h₉.pow 9)
  have hhigh := ((hc.mul (represents_X.pow 3)).mul (h₃.pow 3)).mul (h₁₈.pow 9)
  have hlinear := (((((represents_const (-3)).mul represents_X).mul h₃).mul (h₁₈.pow 3)).mul
    (h₆.pow 2)).mul (h₉.pow 6)
  apply hleft.eq_of_eval ((hmain.add hhigh).add hlinear)
  intro q _ hq
  have h := qPochhammer_three_dissection_cube q hq
  simp only [← raw_euler_one q hq, ← raw_euler q hq 3 (by decide),
    ← raw_euler q hq 6 (by decide), ← raw_euler q hq 9 (by decide),
    ← raw_euler q hq 18 (by decide)] at h
  field_simp [complex_euler_ne q hq 3 (by decide), complex_euler_ne q hq 6 (by decide),
    complex_euler_ne q hq 9 (by decide), complex_euler_ne q hq 18 (by decide)] at h
  simp only [pow_one, id_eq, Int.cast_neg, Int.cast_ofNat]
  linear_combination h

private lemma cube_split :
    𝔣 1 ^ 3 = E₃ cubeMain + C (-3) * (X * E₃ (𝔣 3 ^ 3)) := by
  apply IsFractionRing.injective S K
  have h := congrArg ι cube_cleared
  simp only [map_mul, map_add, map_pow] at h
  norm_num [map_ofNat] at h
  simp only [cubeMain, map_add, map_mul, map_pow, expand_X, expand_euler,
    expand_reciprocal, fraction_reciprocal]
  norm_num [map_ofNat]
  linear_combination (norm := skip)
    h / (ι (𝔣 3) * ι (𝔣 18) ^ 3 * ι (𝔣 6) ^ 2 * ι (𝔣 9) ^ 3)
  field_simp [fraction_euler_ne 3, fraction_euler_ne 6,
    fraction_euler_ne 9, fraction_euler_ne 18]
  ring

private lemma sixth_split (r : ℕ) (hr : r < 3) :
    extract 3 r (𝔣 1 ^ 6) =
      if r = 0 then cubeMain ^ 2
      else if r = 1 then C (-6) * (cubeMain * 𝔣 3 ^ 3)
      else C 9 * 𝔣 3 ^ 6 := by
  rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, cube_split]
  have h :
      (E₃ cubeMain + C (-3) * (X * E₃ (𝔣 3 ^ 3))) ^ 2 =
      X ^ 0 * E₃ (cubeMain ^ 2) + C (-6) * (X ^ 1 * E₃ (cubeMain * 𝔣 3 ^ 3)) +
      C 9 * (X ^ 2 * E₃ (𝔣 3 ^ 6)) := by
    simp only [map_pow, map_mul, map_neg, map_ofNat]
    ring
  rw [h]
  simp only [extract_add, extract_C_mul,
    extract_shift (p := 3) (by decide) (s := 0) hr (by decide),
    extract_shift (p := 3) (by decide) (s := 1) hr (by decide),
    extract_shift (p := 3) (by decide) (s := 2) hr (by decide)]
  interval_cases r <;> simp

private lemma extract_euler_multiple {p : ℕ} (hp : p ≠ 0) (k s : ℕ) [NeZero k] :
    extract p 0 (𝔣 (p * k) ^ s) = 𝔣 k ^ s := by
  rw [← expand_euler p k hp, ← map_pow]
  simpa using extract_shift_self hp (s := 0) (Nat.pos_of_ne_zero hp) (𝔣 k ^ s)

private lemma extract_numeral_mul (p r c : ℕ) (A : S) :
    extract p r ((c : S) * A) = (c : S) * extract p r A := by
  simpa using extract_C_mul p r (c : ℤ) A

private lemma scaled_section (p r : ℕ) {A B : S}
    (h : reduce 16 A = reduce 16 B) :
    reduce 16 (extract p r A) = reduce 16 (extract p r B) := by
  simpa only [reduce_extract] using congrArg (extract p r) h

private lemma section_six (r : ℕ) (hr : r < 3) :
    extract 3 r (12 * 𝔣 1 ^ 6) =
      (12 : S) * (if r = 0 then cubeMain ^ 2
        else if r = 1 then C (-6) * (cubeMain * 𝔣 3 ^ 3) else C 9 * 𝔣 3 ^ 6) := by
  rw [show (12 : S) = (12 : ℕ) by norm_num, extract_numeral_mul, sixth_split r hr]

private lemma section_zero_three :
    extract 3 0 (12 * 𝔣 3 ^ 6) = 12 * 𝔣 1 ^ 6 := by
  rw [show (12 : S) = (12 : ℕ) by norm_num, extract_numeral_mul]
  exact congrArg ((12 : S) * ·) (extract_euler_multiple (p := 3) (by decide) 1 6)

private lemma section_two_six :
    reduce 16 (extract 3 2 (12 * 𝔣 1 ^ 6)) = reduce 16 (12 * 𝔣 3 ^ 6) := by
  rw [section_six 2 (by decide)]
  have h := reduce_scalars 16 12 9 12 (by decide) (𝔣 3 ^ 6)
  simpa using h

private def progression (a : ℕ) : S :=
  PowerSeries.mk fun n => pedNineEighteen (3 ^ (4 * a + 2) * n + (3 ^ (4 * a + 3) + 1) / 4)

private lemma progression_succ (a : ℕ) :
    progression (a + 1) =
      extract 3 2 (extract 3 0 (extract 3 2 (extract 3 0 (progression a)))) := by
  ext n
  simp only [progression, coeff_mk, coeff_extract]
  have h₂ : 4 * (a + 1) + 2 = (4 * a + 2) + 4 := by omega
  have h₃ : 4 * (a + 1) + 3 = (4 * a + 2) + 5 := by omega
  have h₁ : 4 * a + 3 = (4 * a + 2) + 1 := by omega
  rw [h₂, h₃, h₁, pow_add 3 (4 * a + 2) 4, pow_add 3 (4 * a + 2) 5,
    pow_add 3 (4 * a + 2) 1]
  congr 1
  generalize 3 ^ (4 * a + 2) = d
  norm_num
  rw [show d * 243 + 1 = (d * 3 + 1) + (60 * d) * 4 by ring,
    Nat.add_mul_div_right _ _ (by decide : 0 < 4)]
  ring

private lemma progression_mod (a : ℕ) :
    reduce 16 (progression a) = reduce 16 (12 * 𝔣 3 ^ 6) := by
  induction a with
  | zero =>
    convert second_extraction using 2
    ext n
    simp only [progression, coeff_extract, coeff_mk]
    congr 1
    ring
  | succ a ih =>
    rw [progression_succ]
    have h₁ := scaled_section 3 0 ih
    rw [section_zero_three] at h₁
    have h₂ := (scaled_section 3 2 h₁).trans section_two_six
    have h₃ := scaled_section 3 0 h₂
    rw [section_zero_three] at h₃
    exact (scaled_section 3 2 h₃).trans section_two_six

private lemma cube_main_square_mod_four :
    reduce 4 (cubeMain ^ 2) = reduce 4 (𝔣 1 ^ 2) := by
  have h₁ : reduce 4 (reciprocal 1) ^ 2 * reduce 4 (𝔣 1) ^ 2 = 1 := by
    rw [← mul_pow, reduce_reciprocal, one_pow]
  have h₆ : reduce 4 (reciprocal 6) ^ 2 * reduce 4 (𝔣 6) ^ 2 = 1 := by
    rw [← mul_pow, reduce_reciprocal, one_pow]
  have hz : reduce 4 (C 4) = 0 := by
    rw [reduce_C, show ((4 : ℤ) : ZMod 4) = 0 by decide, map_zero]
  simp only [cubeMain, map_pow, map_add, map_mul, hz, zero_mul, add_zero]
  calc
    _ = reduce 4 (𝔣 2) ^ 2 * (reduce 4 (𝔣 3) ^ 4) ^ 3 *
        reduce 4 (reciprocal 1) ^ 2 * reduce 4 (reciprocal 6) ^ 6 := by ring
    _ = (reduce 4 (reciprocal 1) ^ 2 * reduce 4 (𝔣 1) ^ 2) *
        (reduce 4 (reciprocal 6) ^ 2 * reduce 4 (𝔣 6) ^ 2) ^ 3 *
        reduce 4 (𝔣 1) ^ 2 := by
      rw [← reduce_fourth 1 (by decide), ← reduce_fourth 3 (by decide)]
      ring
    _ = _ := by rw [h₁, h₆, one_pow, one_mul, one_mul]

private lemma progression_zero_zero (a : ℕ) :
    reduce 16 (extract 3 0 (extract 3 0 (progression a))) = reduce 16 (12 * 𝔣 1 ^ 2) := by
  have h := scaled_section 3 0 (progression_mod a)
  rw [section_zero_three] at h
  refine (scaled_section 3 0 h).trans ?_
  rw [section_six 0 (by decide)]
  simpa using scale_four cube_main_square_mod_four

private lemma cube_main_mod_two :
    reduce 2 cubeMain = reduce 2 (𝔣 1) := by
  have hz : reduce 2 (C 4) = 0 := by
    rw [reduce_C, show ((4 : ℤ) : ZMod 2) = 0 by decide, map_zero]
  simp only [cubeMain, map_add, map_mul, map_pow, hz, zero_mul, add_zero]
  calc
    _ = (reduce 2 (reciprocal 1) * reduce 2 (𝔣 1)) *
        (reduce 2 (reciprocal 6) * reduce 2 (𝔣 6)) ^ 3 * reduce 2 (𝔣 1) := by
      rw [← reduce_square 1 (by decide), ← reduce_square 3 (by decide)]
      ring
    _ = _ := by rw [reduce_reciprocal, reduce_reciprocal, one_pow, one_mul, one_mul]

private lemma progression_one_zero (a : ℕ) :
    reduce 16 (extract 3 1 (extract 3 0 (progression a))) =
      reduce 16 (8 * (𝔣 1 * 𝔣 3 ^ 3)) := by
  have h := scaled_section 3 0 (progression_mod a)
  rw [section_zero_three] at h
  refine (scaled_section 3 1 h).trans ?_
  rw [section_six 1 (by decide)]
  have he : reduce 16 (12 * (C (-6) * (cubeMain * 𝔣 3 ^ 3))) =
      reduce 16 (8 * (cubeMain * 𝔣 3 ^ 3)) :=
    reduce_scalars 16 12 (-6) 8 (by decide) _
  refine he.trans (scale_two ?_)
  simp only [map_mul, cube_main_mod_two]

local notation "E₂" => expand 2 (by decide) (R := ℤ)

private def oddSquare : S := 𝔣 2 ^ 2 * 𝔣 8 ^ 2 * reciprocal 1 ^ 3 * reciprocal 4

private lemma square_two_split :
    𝔣 2 ^ 2 * reciprocal 1 ^ 2 =
      X ^ 0 * E₂ (𝔣 4 ^ 5 * reciprocal 1 ^ 3 * reciprocal 8 ^ 2) +
      C 2 * (X ^ 1 * E₂ oddSquare) := by
  apply IsFractionRing.injective S K
  have h := congrArg ι one_div_f1_sq_two_dissection
  simp only [map_mul, map_add, map_pow, map_ofNat] at h
  simp only [oddSquare, map_add, map_mul, map_pow, expand_euler, expand_reciprocal,
    fraction_reciprocal]
  norm_num [map_ofNat]
  linear_combination (norm := skip)
    h / (ι (𝔣 1) ^ 2 * ι (𝔣 2) ^ 3 * ι (𝔣 8) * ι (𝔣 16) ^ 2)
  field_simp [fraction_euler_ne 1, fraction_euler_ne 2,
    fraction_euler_ne 8, fraction_euler_ne 16]
  ring

private lemma odd_square_mod_two : reduce 2 oddSquare = reduce 2 (𝔣 1 ^ 13) := by
  have h₁ : reduce 2 (reciprocal 1) * reduce 2 (𝔣 1) = 1 := reduce_reciprocal 2 1
  have h₄ : reduce 2 (reciprocal 4) * reduce 2 (𝔣 4) = 1 := reduce_reciprocal 2 4
  simp only [oddSquare, map_pow, map_mul]
  rw [reduce_square 2 (by decide)]
  have h₈ : reduce 2 (𝔣 8) = reduce 2 (𝔣 1) ^ 8 := by
    rw [← reduce_square 4 (by decide), ← reduce_square 2 (by decide),
      ← reduce_square 1 (by decide)]
    ring
  rw [h₈]
  calc
    _ = (reduce 2 (reciprocal 4) * reduce 2 (𝔣 4)) *
        (reduce 2 (reciprocal 1) * reduce 2 (𝔣 1)) ^ 3 * reduce 2 (𝔣 1) ^ 13 := by ring
    _ = _ := by rw [h₁, h₄, one_pow, one_mul, one_mul]

private lemma odd_section_square :
    reduce 16 (extract 2 1 (12 * 𝔣 1 ^ 2)) = reduce 16 (8 * 𝔣 1 ^ 13) := by
  have h : reduce 4 (𝔣 1 ^ 2) = reduce 4 (𝔣 2 ^ 2 * reciprocal 1 ^ 2) := by
    simp only [map_mul, map_pow, ← reduce_fourth 1 (by decide)]
    have h₁ := reduce_reciprocal 4 1
    calc
      _ = reduce 4 (𝔣 1) ^ 2 * (reduce 4 (reciprocal 1) * reduce 4 (𝔣 1)) ^ 2 := by
        rw [h₁, one_pow, mul_one]
      _ = _ := by ring
  have e := congrArg (extract 2 1) h
  rw [← reduce_extract, ← reduce_extract] at e
  rw [square_two_split] at e
  simp only [extract_add, extract_C_mul,
    extract_shift (p := 2) (by decide) (r := 1) (s := 0) (by decide) (by decide),
    extract_shift (p := 2) (by decide) (r := 1) (s := 1) (by decide) (by decide)] at e
  norm_num at e
  have h₄ := scale_four (B := C 2 * oddSquare) (by simpa using e)
  rw [show (12 : S) = (12 : ℕ) by norm_num, extract_numeral_mul]
  apply h₄.trans
  have h₈ : reduce 16 (12 * (C 2 * oddSquare)) = reduce 16 (8 * oddSquare) :=
    reduce_scalars 16 12 2 8 (by decide) _
  exact h₈.trans (scale_two odd_square_mod_two)

private def evenMix : S := 𝔣 1 * 𝔣 4 ^ 2 * 𝔣 6 ^ 4 * reciprocal 2 ^ 2 * reciprocal 12 ^ 2

private lemma mix_split :
    𝔣 6 * (𝔣 1 * 𝔣 3) =
      X ^ 0 * E₂ evenMix + C (-1) * (X ^ 1 * E₂ (𝔣 2 ^ 4 * 𝔣 3 ^ 2 * 𝔣 12 ^ 2 *
        reciprocal 1 * reciprocal 4 ^ 2 * reciprocal 6 ^ 2)) := by
  apply IsFractionRing.injective S K
  have h := congrArg ι f1_mul_f3_two_dissection
  simp only [map_mul, map_sub, map_pow] at h
  simp only [evenMix, map_add, map_mul, map_pow, expand_euler, expand_reciprocal,
    fraction_reciprocal]
  norm_num [map_ofNat]
  linear_combination (norm := skip)
    h / (ι (𝔣 2) * ι (𝔣 4) ^ 2 * ι (𝔣 8) ^ 2 * ι (𝔣 12) ^ 2 * ι (𝔣 24) ^ 2)
  field_simp [fraction_euler_ne 2, fraction_euler_ne 4,
    fraction_euler_ne 8, fraction_euler_ne 12, fraction_euler_ne 24]
  ring

private lemma even_mix_mod_two : reduce 2 evenMix = reduce 2 (𝔣 1 ^ 5) := by
  have h₂ := reduce_reciprocal 2 2
  have h₁₂ := reduce_reciprocal 2 12
  simp only [evenMix, map_mul, map_pow]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, reduce_square 6 (by decide)]
  calc
    _ = reduce 2 (𝔣 1) * reduce 2 (𝔣 4) *
        (reduce 2 (reciprocal 2) * reduce 2 (𝔣 2)) ^ 2 *
        (reduce 2 (reciprocal 12) * reduce 2 (𝔣 12)) ^ 2 := by
      rw [← reduce_square 2 (by decide)]
      ring
    _ = _ := by
      rw [h₂, h₁₂, one_pow, mul_one, mul_one, ← reduce_square 2 (by decide),
        ← reduce_square 1 (by decide)]
      ring

private lemma even_section_mix :
    reduce 2 (extract 2 0 (𝔣 1 * 𝔣 3 ^ 3)) = reduce 2 (𝔣 1 ^ 5) := by
  have h : reduce 2 (𝔣 1 * 𝔣 3 ^ 3) = reduce 2 (𝔣 6 * (𝔣 1 * 𝔣 3)) := by
    simp only [map_mul, map_pow, ← reduce_square 3 (by decide)]
    ring
  have e := congrArg (extract 2 0) h
  rw [← reduce_extract, ← reduce_extract] at e
  apply e.trans
  have hsplit : extract 2 0 (𝔣 6 * (𝔣 1 * 𝔣 3)) = evenMix := by
    rw [mix_split]
    simp only [extract_add, extract_C_mul,
      extract_shift (p := 2) (by decide) (r := 0) (s := 0) (by decide) (by decide),
      extract_shift (p := 2) (by decide) (r := 0) (s := 1) (by decide) (by decide)]
    simp
  exact (congrArg (reduce 2) hsplit).trans even_mix_mod_two

private lemma base_thirteen (a : ℕ) :
    reduce 16 (extract 2 1 (extract 3 0 (extract 3 0 (progression a)))) =
      reduce 16 (8 * 𝔣 1 ^ 13) :=
  (scaled_section 2 1 (progression_zero_zero a)).trans odd_section_square

private lemma base_five (a : ℕ) :
    reduce 16 (extract 2 0 (extract 3 1 (extract 3 0 (progression a)))) =
      reduce 16 (8 * 𝔣 1 ^ 5) := by
  refine (scaled_section 2 0 (progression_one_zero a)).trans ?_
  rw [show (8 : S) = (8 : ℕ) by norm_num, extract_numeral_mul]
  exact scale_two even_section_mix

private lemma base_pentagonal (a : ℕ) :
    reduce 8 (extract 2 0 (extract 3 0 (extract 3 0 (progression a)))) =
      reduce 8 (4 * 𝔣 1) := by
  have h := scaled_section 2 0 (progression_zero_zero a)
  have h₈ := congrArg (PowerSeries.map (ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8))) h
  have comp (A : S) :
      PowerSeries.map (ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8)) (reduce 16 A) =
        reduce 8 A := by
    ext n
    simp only [coeff_map, coeff_reduce, map_intCast]
  simp only [comp] at h₈
  refine h₈.trans ?_
  have h₂ : reduce 2 (extract 2 0 (𝔣 1 ^ 2)) = reduce 2 (𝔣 1) := by
    rw [reduce_extract, map_pow, reduce_square 1 (by decide), ← reduce_extract]
    exact congrArg (reduce 2) (by simpa using extract_euler_multiple (p := 2) (by decide) 1 1)
  have e := scale_reduce 2 4 12 (by decide) h₂
  rw [show (12 : S) = (12 : ℕ) by norm_num, extract_numeral_mul]
  exact e.trans (reduce_scalar 8 12 4 (by decide) _)

/-! Prime-power descent for the two Euler powers modulo two. -/

local notation "T" => (ZMod 2)⟦X⟧

private def stretch (d r : ℕ) (hd : d ≠ 0) (A : T) : T := X ^ r * expand d hd A

private lemma coeff_stretch (d r n : ℕ) (hd : d ≠ 0) (A : T) :
    coeff (d * n + r) (stretch d r hd A) = coeff n A := by
  rw [stretch, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel, coeff_expand_mul]

private lemma stretch_support {d r n : ℕ} {hd : d ≠ 0} {A : T}
    (h : coeff n (stretch d r hd A) ≠ 0) :
    ∃ j, n = d * j + r ∧ coeff j A ≠ 0 := by
  by_cases hr : r ≤ n
  · by_cases hn : d ∣ n - r
    · obtain ⟨j, hj⟩ := hn
      have he : n = d * j + r := by omega
      refine ⟨j, he, ?_⟩
      rw [he, coeff_stretch] at h
      exact h
    · exact (h (by rw [stretch, coeff_X_pow_mul', ite_eq_left hr]; exact
        coeff_expand_of_not_dvd _ _ _ hn)).elim
  · exact (h (by simp [stretch, coeff_X_pow_mul', hr])).elim

private lemma pentagonal_square (z : ℤ) :
    24 * (pentagonal z : ℤ) + 1 = (6 * z - 1) ^ 2 := by
  linear_combination 12 * two_mul_natCast_pentagonal z

private lemma pentagonal_mod_two (z : ℤ) : coeff (pentagonal z) (reduce 2 (𝔣 1)) = 1 := by
  rw [coeff_reduce, qEulerProduct_one, coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
  push_cast
  simp [show (-1 : ZMod 2) = 1 by decide]

private lemma euler_support {j : ℕ} (h : coeff j (reduce 2 (𝔣 1)) ≠ 0) :
    ∃ z : ℤ, pentagonal z = j := by
  by_contra hc
  apply h
  rw [coeff_reduce, qEulerProduct_one, coeff_pentagonalSeries_eq_zero ℤ hc]
  simp

private def pentSquares (k : ℕ) [NeZero k] : T :=
  stretch (24 * k) k (mul_ne_zero (by decide) (NeZero.ne k)) (reduce 2 (𝔣 1))

private lemma pentSquares_support (k : ℕ) [NeZero k] (n : ℕ) :
    coeff n (pentSquares k) ≠ 0 ↔ ∃ z : ℤ, (n : ℤ) = (k : ℤ) * (6 * z - 1) ^ 2 := by
  constructor
  · intro h
    obtain ⟨j, rfl, hj⟩ := stretch_support h
    obtain ⟨z, rfl⟩ := euler_support hj
    refine ⟨z, ?_⟩
    push_cast
    rw [← pentagonal_square]
    ring
  · rintro ⟨z, hz⟩
    have he : n = (24 * k) * pentagonal z + k := by
      rw [← pentagonal_square] at hz
      exact_mod_cast (show (n : ℤ) = (24 * k) * (pentagonal z : ℤ) + k by
        linear_combination hz)
    rw [he, pentSquares, coeff_stretch, pentagonal_mod_two]
    decide

private def triangle (t : ℕ) : ℕ := (t + 1).choose 2

private lemma cube_at_triangle (t : ℕ) :
    coeff (triangle t) (reduce 2 (𝔣 1 ^ 3)) = 1 := by
  rw [triangle, coeff_reduce, qEulerProduct_one, pentagonalSeries_pow_three,
    coeff_jacobiCubeSeries_triangle]
  push_cast
  simp [show (-1 : ZMod 2) = 1 by decide, show (2 : ZMod 2) = 0 by decide]

private lemma cube_support {j : ℕ} (h : coeff j (reduce 2 (𝔣 1 ^ 3)) ≠ 0) :
    ∃ t : ℕ, triangle t = j := by
  by_contra hc
  apply h
  rw [coeff_reduce, qEulerProduct_one, pentagonalSeries_pow_three,
    coeff_jacobiCubeSeries_eq_zero (fun t ht => hc ⟨t, ht⟩)]
  simp

private def triSquares : T := stretch 96 12 (by decide) (reduce 2 (𝔣 1 ^ 3))

private lemma triSquares_support (n : ℕ) :
    coeff n triSquares ≠ 0 ↔ ∃ t : ℕ, n = 12 * (2 * t + 1) ^ 2 := by
  have htri (t : ℕ) : 96 * triangle t + 12 = 12 * (2 * t + 1) ^ 2 := by
    have h := two_mul_choose_two_succ t
    change 2 * triangle t = _ at h
    nlinarith
  constructor
  · intro h
    obtain ⟨j, rfl, hj⟩ := stretch_support h
    obtain ⟨t, rfl⟩ := cube_support hj
    exact ⟨t, htri t⟩
  · rintro ⟨t, rfl⟩
    rw [← htri, triSquares, coeff_stretch, cube_at_triangle]
    decide

private lemma binary_value {a b : ZMod 2} (h : a ≠ 0 ↔ b ≠ 0) : a = b := by
  have key : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
  exact key _ _ h

private lemma pentSquares_scale (p k : ℕ) [Fact p.Prime] [NeZero k]
    (hk : (k : ZMod p) ≠ 0) (s : ℤ) (hs : s = p ∨ s = -(p : ℤ))
    (b : ℤ) (hb : s = 6 * b + 1) (n : ℕ) :
    coeff (p ^ 2 * n) (pentSquares k) = coeff n (pentSquares k) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hs₂ : s ^ 2 = (p : ℤ) ^ 2 := by
    rcases hs with rfl | rfl
    · rfl
    · ring
  apply binary_value
  rw [pentSquares_support, pentSquares_support]
  constructor
  · rintro ⟨z, hz⟩
    push_cast at hz
    have hmod : (k : ZMod p) * ((6 * z - 1 : ℤ) : ZMod p) ^ 2 = 0 := by
      have h := congrArg (Int.castRingHom (ZMod p)) hz.symm
      simp only [map_mul, map_pow, Int.coe_castRingHom, Int.cast_natCast,
        ZMod.natCast_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at h
      exact h
    have hd : (p : ℤ) ∣ 6 * z - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmod).resolve_left hk)
    have hd' : s ∣ 6 * z - 1 := by rcases hs with h | h <;> simpa [h] using hd
    obtain ⟨w, hw⟩ := hd'
    refine ⟨z - b * w, ?_⟩
    have he : 6 * (z - b * w) - 1 = w := by rw [hb] at hw; linarith
    rw [he]
    rw [hw, mul_pow, hs₂] at hz
    apply mul_left_cancel₀ (by positivity : (p : ℤ) ^ 2 ≠ 0)
    calc
      _ = (k : ℤ) * ((p : ℤ) ^ 2 * w ^ 2) := hz
      _ = _ := by ring
  · rintro ⟨z, hz⟩
    refine ⟨s * z - b, ?_⟩
    have he : 6 * (s * z - b) - 1 = s * (6 * z - 1) := by rw [hb]; ring
    push_cast
    rw [he, mul_pow, hs₂, hz]
    ring

private lemma triSquares_scale (n : ℕ) :
    coeff (5 ^ 2 * n) triSquares = coeff n triSquares := by
  have h₀ : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
  have h₁₂ : (12 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply binary_value
  rw [triSquares_support, triSquares_support]
  constructor
  · rintro ⟨t, ht⟩
    have hd : 5 ∣ 2 * t + 1 := by
      have h : (12 : ZMod 5) * ((2 * t + 1 : ℕ) : ZMod 5) ^ 2 = 0 := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h₀,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
          congrArg (fun v : ℕ => (v : ZMod 5)) ht.symm
      exact (ZMod.natCast_eq_zero_iff _ _).mp
        (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left h₁₂))
    obtain ⟨w, hw⟩ := hd
    refine ⟨w / 2, ?_⟩
    have hodd : w = 2 * (w / 2) + 1 := by omega
    rw [hw, mul_pow] at ht
    rw [← hodd]
    omega
  · rintro ⟨t, rfl⟩
    refine ⟨5 * t + 2, ?_⟩
    ring

private lemma anisotropic_descent (p : ℕ) (hp : p ≠ 0) (A B : T)
    (hA : ∀ n, coeff (p ^ 2 * n) A = coeff n A)
    (hB : ∀ n, coeff (p ^ 2 * n) B = coeff n B)
    (h : ∀ i j, p ∣ i + j → coeff i A ≠ 0 → coeff j B ≠ 0 → p ^ 2 ∣ i ∧ p ^ 2 ∣ j)
    (n : ℕ) (hn : p ∣ n) :
    coeff n (A * B) = coeff n (expand (p ^ 2) (pow_ne_zero _ hp) (A * B)) := by
  rw [map_mul (expand (p ^ 2) _) A B, coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  by_cases hdiv : p ^ 2 ∣ i ∧ p ^ 2 ∣ j
  · obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hdiv
    rw [coeff_expand_mul, coeff_expand_mul, hA, hB]
  · have hz : coeff i A * coeff j B = 0 := by
      by_contra hnz
      exact hdiv (h i j ((Finset.mem_antidiagonal.mp hij).symm ▸ hn)
        (left_ne_zero_of_mul hnz) (right_ne_zero_of_mul hnz))
    rw [hz]
    by_cases hi : p ^ 2 ∣ i
    · rw [coeff_expand_of_not_dvd _ _ _ (fun hj => hdiv ⟨hi, hj⟩), mul_zero]
    · rw [coeff_expand_of_not_dvd _ _ _ hi, zero_mul]

private lemma norm_divisible (p k : ℕ) [Fact p.Prime]
    (hp : ∀ x y : ZMod p, x ^ 2 + (k : ZMod p) * y ^ 2 = 0 → x = 0 ∧ y = 0)
    (i j : ℕ) (hij : p ∣ i + j) (x y : ℤ)
    (hi : (i : ℤ) = x ^ 2) (hj : (j : ℤ) = (k : ℤ) * y ^ 2) :
    p ^ 2 ∣ i ∧ p ^ 2 ∣ j := by
  have hz : ((i + j : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hij
  have hz' : (x : ZMod p) ^ 2 + (k : ZMod p) * (y : ZMod p) ^ 2 = 0 := by
    have h := congrArg (Int.castRingHom (ZMod p)) (congrArg₂ (· + ·) hi hj)
    simp only [map_add, map_mul, map_pow, Int.coe_castRingHom, Int.cast_natCast] at h
    push_cast at hz
    exact h.symm.trans hz
  obtain ⟨hx, hy⟩ := hp _ _ hz'
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  have hd₁ : ((p : ℤ) ^ 2) ∣ (i : ℤ) := ⟨a ^ 2, by rw [hi, ha, mul_pow]⟩
  have hd₂ : ((p : ℤ) ^ 2) ∣ (j : ℤ) := ⟨(k : ℤ) * b ^ 2, by rw [hj, hb]; ring⟩
  exact ⟨by exact_mod_cast hd₁, by exact_mod_cast hd₂⟩

private lemma descend_five (n : ℕ) (hn : 5 ∣ n) :
    coeff n (pentSquares 1 * triSquares) =
      coeff n (expand 25 (by decide) (pentSquares 1 * triSquares)) := by
  have hnorm : ∀ x y : ZMod 5, x ^ 2 + (12 : ℕ) * y ^ 2 = 0 → x = 0 ∧ y = 0 :=
    by decide
  have h₁ : ((1 : ℕ) : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply anisotropic_descent 5 (by decide) _ _
    (pentSquares_scale 5 1 h₁ (-5) (by decide) (-1) (by decide)) triSquares_scale _ n hn
  intro i j hij hi hj
  obtain ⟨z, hz⟩ := (pentSquares_support 1 i).mp hi
  obtain ⟨t, ht⟩ := (triSquares_support j).mp hj
  apply norm_divisible 5 12 hnorm i j hij (6 * z - 1) (2 * (t : ℤ) + 1)
  · simpa using hz
  · exact_mod_cast ht

private lemma descend_seven (n : ℕ) (hn : 7 ∣ n) :
    coeff n (pentSquares 1 * pentSquares 4) =
      coeff n (expand 49 (by decide) (pentSquares 1 * pentSquares 4)) := by
  have hnorm : ∀ x y : ZMod 7, x ^ 2 + (4 : ℕ) * y ^ 2 = 0 → x = 0 ∧ y = 0 :=
    by decide
  have h₁ : ((1 : ℕ) : ZMod 7) ≠ 0 := by decide
  have h₄ : ((4 : ℕ) : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply anisotropic_descent 7 (by decide) _ _
    (pentSquares_scale 7 1 h₁ 7 (by decide) 1 (by decide))
    (pentSquares_scale 7 4 h₄ 7 (by decide) 1 (by decide)) _ n hn
  intro i j hij hi hj
  obtain ⟨z, hz⟩ := (pentSquares_support 1 i).mp hi
  obtain ⟨w, hw⟩ := (pentSquares_support 4 j).mp hj
  exact norm_divisible 7 4 hnorm i j hij (6 * z - 1) (6 * w - 1) (by simpa using hz) hw

private lemma reduce_expand (m d : ℕ) (hd : d ≠ 0) (A : S) :
    reduce m (expand d hd A) = expand d hd (reduce m A) :=
  map_expand d hd _ A

private lemma stretch_mul (d r s : ℕ) (hd : d ≠ 0) (A B : T) :
    stretch d r hd A * stretch d s hd B = stretch d (r + s) hd (A * B) := by
  simp only [stretch, map_mul, pow_add]
  ring

private lemma norm_thirteen (n : ℕ) :
    coeff (24 * n + 13) (pentSquares 1 * triSquares) = coeff n (reduce 2 (𝔣 1 ^ 13)) := by
  have h₄ : reduce 2 (𝔣 1) ^ 4 = reduce 2 (𝔣 4) := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, reduce_square 1 (by decide),
      reduce_square 2 (by decide)]
  have h : reduce 2 (𝔣 1 ^ 13) = reduce 2 (𝔣 1 * (𝔣 4 ^ 3)) := by
    simp only [map_mul, map_pow, ← h₄]
    ring
  have e : expand 4 (by decide) (reduce 2 (𝔣 1 ^ 3)) = reduce 2 (𝔣 4 ^ 3) := by
    rw [← reduce_expand, map_pow, expand_euler]
  rw [h, map_mul (reduce 2), ← e, pentSquares, triSquares]
  have he : stretch 96 12 (by decide) (reduce 2 (𝔣 1 ^ 3)) =
      stretch 24 12 (by decide) (expand 4 (by decide) (reduce 2 (𝔣 1 ^ 3))) := by
    unfold stretch
    exact congrArg (X ^ 12 * ·) (expand_mul 24 (by decide) 4 (by decide) _)
  rw [he]
  change coeff (24 * n + 13)
    (stretch 24 1 (by decide) (reduce 2 (𝔣 1)) *
      stretch 24 12 (by decide) (expand 4 (by decide) (reduce 2 (𝔣 1 ^ 3)))) = _
  rw [stretch_mul, coeff_stretch]

private lemma norm_five (n : ℕ) :
    coeff (24 * n + 5) (pentSquares 1 * pentSquares 4) = coeff n (reduce 2 (𝔣 1 ^ 5)) := by
  have h₄ : reduce 2 (𝔣 1) ^ 4 = reduce 2 (𝔣 4) := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, reduce_square 1 (by decide),
      reduce_square 2 (by decide)]
  have h : reduce 2 (𝔣 1 ^ 5) = reduce 2 (𝔣 1) * reduce 2 (𝔣 4) := by
    simp only [map_pow, ← h₄]
    ring
  have he : pentSquares 4 = stretch 24 4 (by decide) (reduce 2 (𝔣 4)) := by
    rw [← expand_euler 4 1 (by decide), reduce_expand]
    unfold pentSquares stretch
    exact congrArg (X ^ 4 * ·) (expand_mul 24 (by decide) 4 (by decide) _)
  rw [h, he]
  change coeff (24 * n + 5)
    (stretch 24 1 (by decide) (reduce 2 (𝔣 1)) *
      stretch 24 4 (by decide) (reduce 2 (𝔣 4))) = _
  rw [stretch_mul, coeff_stretch]

private lemma thirteen_recur (n : ℕ) :
    coeff (25 * n + 13) (reduce 2 (𝔣 1 ^ 13)) = coeff n (reduce 2 (𝔣 1 ^ 13)) := by
  rw [← norm_thirteen, ← norm_thirteen,
    show 24 * (25 * n + 13) + 13 = 25 * (24 * n + 13) by omega,
    descend_five _ ⟨5 * (24 * n + 13), by ring⟩, coeff_expand_mul]

private lemma five_recur (n : ℕ) :
    coeff (49 * n + 10) (reduce 2 (𝔣 1 ^ 5)) = coeff n (reduce 2 (𝔣 1 ^ 5)) := by
  rw [← norm_five, ← norm_five,
    show 24 * (49 * n + 10) + 5 = 49 * (24 * n + 5) by omega,
    descend_seven _ ⟨7 * (24 * n + 5), by ring⟩, coeff_expand_mul]

private lemma thirteen_zero (n i : ℕ) (hi : i ∈ ({0, 1, 3, 4} : Finset ℕ)) :
    coeff (5 * (5 * n + i) + 3) (reduce 2 (𝔣 1 ^ 13)) = 0 := by
  rw [← norm_thirteen, descend_five _ ⟨120 * n + 24 * i + 17, by ring⟩]
  apply coeff_expand_of_not_dvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  omega

private lemma five_zero (n j : ℕ) (hj : j ∈ ({0, 2, 3, 4, 5, 6} : Finset ℕ)) :
    coeff (7 * (7 * n + j) + 3) (reduce 2 (𝔣 1 ^ 5)) = 0 := by
  rw [← norm_five, descend_seven _ ⟨168 * n + 24 * j + 11, by ring⟩]
  apply coeff_expand_of_not_dvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  omega

private def index (a c e n : ℕ) : ℕ :=
  2 * 3 ^ (4 * a + 4) * e * n + (c * 3 ^ (4 * a + 3) * e + 1) / 4

private lemma index_one (a c r n : ℕ) (h : 3 * c = 3 + 4 * r) :
    index a c 1 n =
      3 ^ (4 * a + 2) * (18 * n + r) + (3 ^ (4 * a + 3) + 1) / 4 := by
  unfold index
  rw [show 4 * a + 4 = (4 * a + 2) + 2 by omega,
    show 4 * a + 3 = (4 * a + 2) + 1 by omega,
    pow_add 3 (4 * a + 2) 2, pow_add 3 (4 * a + 2) 1]
  generalize 3 ^ (4 * a + 2) = d
  norm_num
  rw [show c * (d * 3) + 1 = (d * 3 + 1) + (d * r) * 4 by
    calc
      _ = d * (3 * c) + 1 := by ring
      _ = _ := by rw [h]; ring,
    Nat.add_mul_div_right _ _ (by decide : 0 < 4)]
  ring

private lemma index_step (a c c' e t δ n : ℕ) (h : c' * t = c + 24 * δ) :
    index a c' (e * t) n = index a c e (t * n + δ) := by
  unfold index
  have he :
      c' * 3 ^ (4 * a + 3) * (e * t) + 1 =
        c * 3 ^ (4 * a + 3) * e + 1 + (2 * 3 ^ (4 * a + 4) * e * δ) * 4 := by
    rw [show 4 * a + 4 = (4 * a + 3) + 1 by omega, pow_succ]
    calc
      _ = (c' * t) * 3 ^ (4 * a + 3) * e + 1 := by ring
      _ = _ := by rw [h]; ring
  rw [he, Nat.add_mul_div_right _ _ (by decide : 0 < 4)]
  ring

private lemma mod_of_series {m : ℕ} {A B : S} (h : reduce m A = reduce m B) (n : ℕ) :
    coeff n A ≡ coeff n B [ZMOD (m : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  simpa only [coeff_reduce] using congrArg (coeff n) h

private lemma eight_coeff (A B : S) (i j : ℕ)
    (h : coeff i (reduce 2 A) = coeff j (reduce 2 B)) :
    coeff i (8 * A) ≡ coeff j (8 * B) [ZMOD 16] := by
  simp only [coeff_reduce] at h
  have h' := (ZMod.intCast_eq_intCast_iff _ _ 2).mp h
  obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp h'
  apply Int.modEq_iff_dvd.mpr
  refine ⟨w, ?_⟩
  rw [coeff_ofNat_mul, coeff_ofNat_mul]
  norm_num at hw
  linear_combination 8 * hw

private lemma iterate (a c p δ : ℕ) (A : S) (h : c * p ^ 2 = c + 24 * δ)
    (hbase : ∀ n, pedNineEighteen (index a c 1 n) ≡ coeff n (8 * A) [ZMOD 16])
    (hstep : ∀ n, coeff (p ^ 2 * n + δ) (reduce 2 A) = coeff n (reduce 2 A)) :
    ∀ b n, pedNineEighteen (index a c (p ^ (2 * b)) n) ≡ coeff n (8 * A) [ZMOD 16] := by
  intro b
  induction b with
  | zero => simpa using hbase
  | succ b ih =>
    intro n
    rw [show 2 * (b + 1) = 2 * b + 2 by omega, pow_add, index_step a c c _ _ δ n h]
    exact (ih _).trans (eight_coeff A A _ _ (hstep n))

private lemma thirteen_family (a b n : ℕ) :
    pedNineEighteen (index a 13 (5 ^ (2 * b)) n) ≡ coeff n (8 * 𝔣 1 ^ 13) [ZMOD 16] := by
  apply iterate a 13 5 13 (𝔣 1 ^ 13) (by decide) _ thirteen_recur b n
  intro j
  have hj := mod_of_series (base_thirteen a) j
  simpa [progression, coeff_extract, index_one a 13 9 j (by decide),
    show 3 * (3 * (2 * j + 1)) = 18 * j + 9 by omega] using hj

private lemma five_family (a b n : ℕ) :
    pedNineEighteen (index a 5 (7 ^ (2 * b)) n) ≡ coeff n (8 * 𝔣 1 ^ 5) [ZMOD 16] := by
  apply iterate a 5 7 10 (𝔣 1 ^ 5) (by decide) _ five_recur b n
  intro j
  have hj := mod_of_series (base_five a) j
  simpa [progression, coeff_extract, index_one a 5 3 j (by decide),
    show 3 * (3 * (2 * j) + 1) = 18 * j + 3 by omega] using hj

private lemma thirteen_family_zero (a b n i : ℕ) (hi : i ∈ ({0, 1, 3, 4} : Finset ℕ)) :
    pedNineEighteen (index a 17 (5 ^ (2 * b + 1)) (5 * n + i)) ≡ 0 [ZMOD 16] := by
  rw [pow_succ, index_step a 13 17 _ 5 3 _ (by decide)]
  refine (thirteen_family a b _).trans ?_
  have h := eight_coeff (𝔣 1 ^ 13) 0 _ 0 (by simpa using thirteen_zero n i hi)
  simpa using h

private lemma five_family_zero (a b n j : ℕ) (hj : j ∈ ({0, 2, 3, 4, 5, 6} : Finset ℕ)) :
    pedNineEighteen (index a 11 (7 ^ (2 * b + 1)) (7 * n + j)) ≡ 0 [ZMOD 16] := by
  rw [pow_succ, index_step a 5 11 _ 7 3 _ (by decide)]
  refine (five_family a b _).trans ?_
  have h := eight_coeff (𝔣 1 ^ 5) 0 _ 0 (by simpa using five_zero n j hj)
  simpa using h

private lemma pentagonal_family (a n : ℕ) :
    pedNineEighteen (index a 1 1 n) ≡ coeff n (4 * 𝔣 1) [ZMOD 8] := by
  have h := mod_of_series (base_pentagonal a) n
  simpa [progression, coeff_extract, index_one a 1 0 n (by decide),
    show 3 * (3 * (2 * n)) = 18 * n by omega] using h

private lemma pentagonal_iff (n : ℕ) :
    (∃ m : ℤ, 2 * (n : ℤ) = m * (3 * m - 1)) ↔ n ∈ Set.range pentagonal := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h := two_mul_natCast_pentagonal m
    exact_mod_cast (show (pentagonal m : ℤ) = n by omega)
  · rintro ⟨m, rfl⟩
    exact ⟨m, two_mul_natCast_pentagonal m⟩

private lemma pentagonal_coeff (n : ℕ) (h : n ∈ Set.range pentagonal) :
    coeff n (4 * 𝔣 1) ≡ 4 [ZMOD 8] := by
  obtain ⟨m, rfl⟩ := h
  rw [coeff_ofNat_mul, qEulerProduct_one, coeff_pentagonalSeries_pentagonal]
  rcases Int.units_eq_one_or m.negOnePow with h | h <;> rw [h] <;> decide

private lemma other_coeff (n : ℕ) (h : n ∉ Set.range pentagonal) :
    coeff n (4 * 𝔣 1) ≡ 0 [ZMOD 8] := by
  rw [coeff_ofNat_mul, qEulerProduct_one, coeff_pentagonalSeries_eq_zero ℤ h, mul_zero]

end

end PedNineEighteenModSixteen

open PedNineEighteenModSixteen in
/-- **Congruences modulo 16 and 8 for [9, 18]-overpartitions with even parts distinct.** Let
$\mathrm{ped}_{9,18}(n)$ be the number of $[9, 18]$-overpartitions of $n$ with even parts
distinct, let $f_k = \prod_{m \ge 1} (1 - q^{km})$, and read congruences between integer power
series in $q$ coefficientwise. For all $\alpha, \beta, \gamma \ge 0$ the following hold, where the
statements about single values hold for every $n \ge 0$:
(105) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+4} 5^{2\beta} n +
(13 \cdot 3^{4\alpha+3} 5^{2\beta} + 1)/4\bigr) q^n \equiv 8 f_1^{13} \pmod{16}$;
(106) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+4} 5^{2\beta+1} (5n + i) +
(17 \cdot 3^{4\alpha+3} 5^{2\beta+1} + 1)/4\bigr) \equiv 0 \pmod{16}$ for $i \in \{0, 1, 3, 4\}$;
(107) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+4} 7^{2\gamma} n +
(5 \cdot 3^{4\alpha+3} 7^{2\gamma} + 1)/4\bigr) q^n \equiv 8 f_1^5 \pmod{16}$;
(108) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+4} 7^{2\gamma+1} (7n + j) +
(11 \cdot 3^{4\alpha+3} 7^{2\gamma+1} + 1)/4\bigr) \equiv 0 \pmod{16}$ for
$j \in \{0, 2, 3, 4, 5, 6\}$;
(109) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+4} n + (3^{4\alpha+3} + 1)/4\bigr)$ is congruent
to $4$ modulo $8$ if $n = m(3m-1)/2$ for some integer $m$ (a generalized pentagonal number), and
to $0$ modulo $8$ otherwise.
All divisions by $4$ are exact.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 6 (`integers-2025-A69-thm-6`). -/
public theorem pedNineEighteen_congruences_mod_sixteen (α β γ n : ℕ) :
    pedNineEighteen
        (2 * 3 ^ (4 * α + 4) * 5 ^ (2 * β) * n + (13 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) + 1) / 4)
      ≡ coeff n (8 * 𝔣 1 ^ 13) [ZMOD 16] ∧
    (∀ i ∈ ({0, 1, 3, 4} : Finset ℕ),
      pedNineEighteen (2 * 3 ^ (4 * α + 4) * 5 ^ (2 * β + 1) * (5 * n + i) +
        (17 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) + 1) / 4) ≡ 0 [ZMOD 16]) ∧
    pedNineEighteen
        (2 * 3 ^ (4 * α + 4) * 7 ^ (2 * γ) * n + (5 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ) + 1) / 4)
      ≡ coeff n (8 * 𝔣 1 ^ 5) [ZMOD 16] ∧
    (∀ j ∈ ({0, 2, 3, 4, 5, 6} : Finset ℕ),
      pedNineEighteen (2 * 3 ^ (4 * α + 4) * 7 ^ (2 * γ + 1) * (7 * n + j) +
        (11 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ + 1) + 1) / 4) ≡ 0 [ZMOD 16]) ∧
    ((∃ m : ℤ, 2 * (n : ℤ) = m * (3 * m - 1)) →
      pedNineEighteen (2 * 3 ^ (4 * α + 4) * n + (3 ^ (4 * α + 3) + 1) / 4) ≡ 4 [ZMOD 8]) ∧
    ((¬ ∃ m : ℤ, 2 * (n : ℤ) = m * (3 * m - 1)) →
      pedNineEighteen (2 * 3 ^ (4 * α + 4) * n + (3 ^ (4 * α + 3) + 1) / 4) ≡ 0 [ZMOD 8])
    := by
  refine ⟨thirteen_family α β n, thirteen_family_zero α β n, five_family α γ n,
    five_family_zero α γ n, ?_, ?_⟩
  · intro h
    simpa [index] using
      (pentagonal_family α n).trans (pentagonal_coeff n ((pentagonal_iff n).mp h))
  · intro h
    simpa [index] using
      (pentagonal_family α n).trans (other_coeff n (h ∘ (pentagonal_iff n).mpr))

end MetaMathlibExt
