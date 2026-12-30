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
import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionRatioFourOne
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

/-!
# Further congruences modulo 16 for overpartitions with even parts distinct

`MetaMathlibExt.pedNineNine_more_congruences_mod_sixteen` gives the eight progressions
of Theorem 3 of Harishkumar, Menezes and Mahadeva Naika.
-/

open PowerSeries

namespace MetaMathlibExt

open MetaMathlibExt.QPochhammer

@[expose] public section

local notation "𝔣" => qEulerProduct

namespace pedNineNine_more_congruences_mod_sixteen

open one_div_f1_pow_four_eight_twelve_two_dissection

private lemma raw_ne {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInfRaw q q ≠ 0 := by
  simp only [qPochhammerInfRaw, sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have h : q ^ (n + 1) = 1 := by rw [pow_succ']; linear_combination -he
    have hn : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    simp [h] at hn
  · simpa [norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖

private lemma power_lt {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

set_option maxHeartbeats 1200000 in
-- Clearing the analytic denominators produces high powers in several variables.
lemma ratio :
    𝔣 4 * 𝔣 3 ^ 4 * 𝔣 36 ^ 2 * 𝔣 18 ^ 2 =
      𝔣 1 * 𝔣 12 * 𝔣 18 ^ 6 * 𝔣 3 +
      X * 𝔣 1 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 36 ^ 3 +
      2 * X ^ 2 * 𝔣 1 * 𝔣 6 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3 * 𝔣 3 := by
  have h1 := represents_euler 1 (by decide)
  have h3 := represents_euler 3 (by decide)
  have h4 := represents_euler 4 (by decide)
  have h6 := represents_euler 6 (by decide)
  have h9 := represents_euler 9 (by decide)
  have h12 := represents_euler 12 (by decide)
  have h18 := represents_euler 18 (by decide)
  have h36 := represents_euler 36 (by decide)
  have hc : Represents 2 (fun _ ↦ 2) := by simpa using represents_const 2
  have a0 := (((h4.mul (h3.pow 4)).mul (h36.pow 2)).mul (h18.pow 2))
  have a1 := (((h1.mul h12).mul (h18.pow 6)).mul h3)
  have a2 := ((((represents_X.mul h1).mul (h6.pow 2)).mul (h9.pow 3)).mul (h36.pow 3))
  have a3 := ((((((hc.mul (represents_X.pow 2)).mul h1).mul h6).mul (h18.pow 3)).mul
    (h36.pow 3)).mul h3)
  apply a0.eq_of_eval ((a1.add a2).add a3)
  intro q _ hq
  have h := qPochhammer_three_dissection_ratio_four_one q hq
  simp only [id_eq, pow_one]
  rw [← qPochhammerInfRaw_eq_eulerFunction hq,
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 3 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 4 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 6 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 9 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 12 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 18 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 36 (by decide))]
  have z1 := raw_ne hq
  have z3 := raw_ne (power_lt hq 3 (by decide))
  have z18 := raw_ne (power_lt hq 18 (by decide))
  have z36 := raw_ne (power_lt hq 36 (by decide))
  field_simp at h
  linear_combination h

set_option maxHeartbeats 1200000 in
-- Clearing the analytic denominators produces high powers in several variables.
lemma pair :
    𝔣 1 * 𝔣 2 * 𝔣 3 * 𝔣 18 ^ 2 * 𝔣 6 * 𝔣 9 ^ 2 +
      X * 𝔣 9 ^ 3 * 𝔣 18 ^ 3 * 𝔣 3 * 𝔣 6 +
      2 * X ^ 2 * 𝔣 3 ^ 2 * 𝔣 18 ^ 6 =
      𝔣 6 ^ 2 * 𝔣 9 ^ 6 := by
  have h1 := represents_euler 1 (by decide)
  have h2 := represents_euler 2 (by decide)
  have h3 := represents_euler 3 (by decide)
  have h6 := represents_euler 6 (by decide)
  have h9 := represents_euler 9 (by decide)
  have h18 := represents_euler 18 (by decide)
  have hc : Represents 2 (fun _ ↦ 2) := by simpa using represents_const 2
  have a0 := (((((h1.mul h2).mul h3).mul (h18.pow 2)).mul h6).mul (h9.pow 2))
  have a1 := ((((represents_X.mul (h9.pow 3)).mul (h18.pow 3)).mul h3).mul h6)
  have a2 := (((hc.mul (represents_X.pow 2)).mul (h3.pow 2)).mul (h18.pow 6))
  have a3 := ((h6.pow 2).mul (h9.pow 6))
  apply ((a0.add a1).add a2).eq_of_eval a3
  intro q _ hq
  have h := qPochhammer_three_dissection_product_one_two q hq
  simp only [id_eq, pow_one]
  rw [← qPochhammerInfRaw_eq_eulerFunction hq,
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 2 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 3 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 6 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 9 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (power_lt hq 18 (by decide))]
  have z3 := raw_ne (power_lt hq 3 (by decide))
  have z6 := raw_ne (power_lt hq 6 (by decide))
  have z9 := raw_ne (power_lt hq 9 (by decide))
  have z18 := raw_ne (power_lt hq 18 (by decide))
  field_simp at h
  linear_combination h

local notation "S" => (ZMod 16)⟦X⟧
local notation "π₀" => PowerSeries.map (Int.castRingHom (ZMod 16))

-- The reductions modulo 16 of `f_k` and of the generating series of `ped_{9,9}`.
noncomputable def F (k : ℕ) : S := π₀ (𝔣 k)

lemma red (k : ℕ) : π₀ (𝔣 k) = F k := rfl

noncomputable def P : S := π₀ (PowerSeries.mk pedNineNine)

lemma unitF (k : ℕ) (hk : 1 ≤ k) : IsUnit (F k) := by
  apply IsUnit.map
  rw [isUnit_iff_constantCoeff, constantCoeff_qEulerProduct hk]
  exact isUnit_one

lemma expF (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    expand a ha (F b) = F (a * b) := by
  unfold F
  rw [← map_expand, expand_qEulerProduct a b ha hb]

private lemma zero16 : (16 : S) = 0 := by
  have h : (16 : ZMod 16) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (PowerSeries.C : ZMod 16 →+* S) h

private lemma square (k : ℕ) (hk : k ≠ 0) : ∃ t : S, F k ^ 2 = F (2 * k) + 2 * t := by
  obtain ⟨h, e⟩ := qEulerProduct_square_theta_identity
  rw [e] at h
  have g := congrArg (expand k hk) (congrArg π₀ h)
  simp only [map_mul, map_add, map_one, map_ofNat, map_pow, red] at g
  rw [expF k 1 hk (by decide), expF k 2 hk (by decide), mul_one, mul_comm k 2] at g
  rw [g]
  exact ⟨F (2 * k) * expand k hk (π₀ (positiveUnilateralSeries (fun m => m ^ 2)
    (fun m => (-1 : ℤ) ^ m))), by ring⟩

private lemma sq (k : ℕ) (hk : k ≠ 0) : 8 * F k ^ 2 = 8 * F (2 * k) := by
  obtain ⟨t, h⟩ := square k hk
  rw [h]
  linear_combination t * zero16

lemma fourth (k : ℕ) (hk : k ≠ 0) : 4 * F k ^ 4 = 4 * F (2 * k) ^ 2 := by
  obtain ⟨t, h⟩ := square k hk
  rw [show 4 = 2 * 2 from rfl, pow_mul, h]
  linear_combination (F (2 * k) * t + t ^ 2) * zero16

-- The series of the coefficients of `A` at the indices `d * n + r`.
noncomputable def part (d r : ℕ) (A : S) : S :=
  PowerSeries.mk fun n => coeff (d * n + r) A

lemma cp (d r n : ℕ) (A : S) : coeff n (part d r A) = coeff (d * n + r) A :=
  coeff_mk _ _

private lemma part_mul (d r : ℕ) (hd : d ≠ 0) (hr : r < d) (A B : S) :
    part d r (expand d hd B * A) = B * part d r A := by
  ext n
  rw [cp, coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  let f := fun i : ℕ => coeff i (expand d hd B) * coeff (d * n + r - i) A
  trans ∑ i ∈ (Finset.range (n + 1)).image (d * ·), f i
  · rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := by simpa using hi
    dsimp [f]
    rw [cp, coeff_expand_mul, Nat.mul_sub, show d * n + r - d * i = d * n - d * i + r by
      have := Nat.mul_le_mul_left d hi'
      omega]
  · apply Finset.sum_subset
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have := Nat.mul_le_mul_left d (show j ≤ n by simpa using hj)
      simp only [Finset.mem_range]
      omega
    · intro i hi ho
      have h : ¬ d ∣ i := by
        rintro ⟨j, rfl⟩
        apply ho
        refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        by_contra! hj
        have := Nat.mul_le_mul_left d hj
        rw [Nat.mul_add, mul_one] at this
        simp only [Finset.mem_range] at hi
        omega
      simp [f, coeff_expand_of_not_dvd _ _ _ h]

private lemma term (d r i : ℕ) (hd : d ≠ 0) (hr : r < d) (hi : i < d) (B : S) :
    part d r (X ^ i * expand d hd B) = if r = i then B else 0 := by
  ext n
  rw [cp, coeff_X_pow_mul']
  split_ifs with h e
  · subst i
    rw [Nat.add_sub_cancel, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd, map_zero]
    rintro ⟨j, hj⟩
    rcases lt_trichotomy j n with l | l | l
    · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt l)
      rw [Nat.mul_succ] at this
      omega
    · subst j
      omega
    · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt l)
      rw [Nat.mul_succ] at this
      omega
  · omega
  · rw [map_zero]

private lemma addPart (d r : ℕ) (A B : S) :
    part d r (A + B) = part d r A + part d r B := by
  ext
  simp only [cp, map_add]

local notation "E" => expand 3 (by decide : 3 ≠ 0)

lemma triple {A D U V W : S}
    (h : E D * A = E U + X * E V + X ^ 2 * E W) :
    D * part 3 0 A = U ∧ D * part 3 1 A = V ∧ D * part 3 2 A = W := by
  have g (r : ℕ) := congrArg (part 3 r) h
  have e (r : ℕ) (hr : r < 3) :
      D * part 3 r A = (if r = 0 then U else 0) + (if r = 1 then V else 0) +
        (if r = 2 then W else 0) := by
    have h' := g r
    rw [part_mul _ _ _ hr, addPart, addPart] at h'
    rw [← term 3 r 0 (by decide) hr (by decide),
      ← term 3 r 1 (by decide) hr (by decide), ← term 3 r 2 (by decide) hr (by decide)]
    simpa only [pow_zero, one_mul, pow_one] using h'
  exact ⟨by simpa using e 0 (by decide), by simpa using e 1 (by decide),
    by simpa using e 2 (by decide)⟩

private lemma weighted {c a b : S} (h : c * a = c * b) (n : ℕ) :
    c * a ^ n = c * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc, ih]; linear_combination b ^ n * h

private lemma fourthPow (k n : ℕ) (hk : k ≠ 0) :
    4 * F k ^ (4 * n) = 4 * F (2 * k) ^ (2 * n) := by
  rw [pow_mul, pow_mul]
  exact weighted (fourth k hk) n

private lemma ratioPart {A B D : S} (h : F 1 * E D * A = F 4 * E B) :
    (F 1 ^ 3 * F 12 ^ 2 * D) * part 3 0 A = B * F 4 * F 6 ^ 4 ∧
    (F 1 ^ 4 * F 6 ^ 2 * D) * part 3 1 A = B * F 2 ^ 2 * F 3 ^ 3 * F 12 := by
  have g := congrArg π₀ ratio
  simp only [map_mul, map_add, map_pow, map_ofNat, map_X, red] at g
  have e : E (F 1 ^ 4 * F 12 ^ 2 * F 6 ^ 2 * D) * A =
      E (B * F 4 * F 6 ^ 6 * F 1) +
      X * E (B * F 2 ^ 2 * F 3 ^ 3 * F 12 ^ 3) +
      X ^ 2 * E (2 * B * F 2 * F 6 ^ 3 * F 12 ^ 3 * F 1) := by
    apply (unitF 1 (by decide)).mul_left_cancel
    simp only [map_mul, map_pow, map_ofNat, expF 3 1 _ (by decide), expF 3 2 _ (by decide),
      expF 3 3 _ (by decide), expF 3 4 _ (by decide), expF 3 6 _ (by decide),
      expF 3 12 _ (by decide)]
    linear_combination F 3 ^ 4 * F 36 ^ 2 * F 18 ^ 2 * h + E B * g
  obtain ⟨u, v, -⟩ := triple e
  constructor
  · apply ((unitF 1 (by decide)).mul ((unitF 6 (by decide)).pow 2)).mul_left_cancel
    linear_combination u
  · apply ((unitF 12 (by decide)).pow 2).mul_left_cancel
    linear_combination v

-- The generating series modulo 16 of `ped_{9,9}` at `3n + 1`, `9n + 4`, `27n + 4` and `27n + 13`.
noncomputable def R := part 3 1 P
noncomputable def T := part 3 1 R
noncomputable def U := part 3 0 T
noncomputable def V := part 3 1 T

private lemma first : F 1 ^ 4 * F 6 * R = F 2 ^ 2 * F 3 ^ 2 * F 12 := by
  have h := congrArg π₀ pedNineNine_generatingFunction
  simp only [map_mul, red] at h
  have g : F 1 * E (F 3) * P = F 4 * E (F 6) := by
    rw [expF 3 3 _ (by decide), expF 3 6 _ (by decide)]
    exact h
  apply ((unitF 6 (by decide)).mul (unitF 3 (by decide))).mul_left_cancel
  unfold R
  linear_combination (ratioPart g).2

private lemma squarePart {A B C D H Y : S}
    (h : E D * Y = E H * (E A + 2 * X * E B + 4 * X ^ 2 * E C) ^ 2) :
    D * part 3 1 Y = 4 * H * A * B := by
  have e : E D * Y =
      E (H * A ^ 2) + X * E (4 * H * A * B) +
      X ^ 2 * E (H * (4 * B ^ 2 + 8 * A * C)) := by
    rw [h]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination (E H * (X ^ 3 * E B * E C + X ^ 4 * E C ^ 2)) * zero16
  exact (triple e).2.1

set_option maxHeartbeats 1600000 in
-- The squared dissection requires polynomial normalization through degree sixteen.
lemma second : F 1 * T = 4 * F 4 * F 3 * F 6 := by
  have g := congrArg π₀ f2_div_f1_sq_dissection
  simp only [map_mul, map_add, map_pow, map_ofNat, map_X, red] at g
  have h : E (F 1 ^ 16 * F 6 ^ 6 * F 2) * R =
      E (F 1 ^ 2 * F 4) * (E (F 2 ^ 4 * F 3 ^ 6) +
        2 * X * E (F 1 * F 2 ^ 3 * F 3 ^ 3 * F 6 ^ 3) +
        4 * X ^ 2 * E (F 1 ^ 2 * F 2 ^ 2 * F 6 ^ 6)) ^ 2 := by
    apply ((unitF 1 (by decide)).pow 4).mul_left_cancel
    simp only [map_mul, map_pow, expF 3 1 _ (by decide), expF 3 2 _ (by decide),
      expF 3 3 _ (by decide), expF 3 4 _ (by decide), expF 3 6 _ (by decide)]
    have g' := congrArg (fun x : S => x ^ 2) g
    linear_combination F 3 ^ 16 * F 18 ^ 6 * first + F 3 ^ 2 * F 12 * g'
  have e := squarePart h
  apply (((unitF 1 (by decide)).pow 15).mul
    (((unitF 6 (by decide)).pow 6).mul (unitF 2 (by decide)))).mul_left_cancel
  unfold T
  linear_combination e +
    F 1 ^ 3 * F 4 * F 2 ^ 7 * F 3 * F 6 ^ 3 * fourthPow 3 2 (by decide) -
    F 1 ^ 3 * F 4 * F 2 * F 3 * F 6 ^ 7 * fourthPow 1 3 (by decide)

lemma branches :
    F 1 ^ 2 * U = 4 * F 2 * F 4 ∧ F 3 * V = 4 * F 1 * F 2 * F 12 := by
  have h : F 1 * E 1 * T = F 4 * E (4 * F 1 * F 2) := by
    rw [map_one, mul_one, second, map_mul, map_mul, map_ofNat,
      expF 3 1 _ (by decide), expF 3 2 _ (by decide)]
    ring
  obtain ⟨u, v⟩ := ratioPart h
  constructor
  · apply ((unitF 1 (by decide)).mul ((unitF 12 (by decide)).pow 2)).mul_left_cancel
    unfold U
    linear_combination u + F 1 * F 2 * F 4 * fourth 6 (by decide)
  · apply (((unitF 1 (by decide)).pow 4).mul ((unitF 6 (by decide)).pow 2)).mul_left_cancel
    unfold V
    linear_combination F 3 * v + F 1 * F 2 ^ 3 * F 12 * fourth 3 (by decide) -
      F 1 * F 2 * F 12 * F 6 ^ 2 * fourth 1 (by decide)

lemma sqPow (k n : ℕ) (hk : k ≠ 0) :
    8 * F k ^ (2 * n) = 8 * F (2 * k) ^ n := by
  rw [pow_mul]
  exact weighted (sq k hk) n

lemma cycle : part 3 1 V = -T ∧ part 3 2 V = 8 * F 2 * F 6 ^ 3 := by
  have g := congrArg π₀ pair
  simp only [map_mul, map_add, map_pow, map_ofNat, map_X, red] at g
  have h : E (F 1 ^ 2 * F 6 ^ 2 * F 2 * F 3 ^ 2) * V =
      E (4 * F 4 * F 2 ^ 2 * F 3 ^ 6) +
      X * E (-(4 * F 4 * F 3 ^ 3 * F 6 ^ 3 * F 1 * F 2)) +
      X ^ 2 * E (-(8 * F 4 * F 1 ^ 2 * F 6 ^ 6)) := by
    simp only [map_mul, map_pow, map_ofNat, map_neg, expF 3 1 _ (by decide),
      expF 3 2 _ (by decide), expF 3 3 _ (by decide), expF 3 4 _ (by decide),
      expF 3 6 _ (by decide)]
    linear_combination F 3 * F 18 ^ 2 * F 6 * F 9 ^ 2 * branches.2 + 4 * F 12 * g
  obtain ⟨-, a, b⟩ := triple h
  have u := (((unitF 1 (by decide)).pow 2).mul ((unitF 6 (by decide)).pow 2)).mul
    ((unitF 2 (by decide)).mul ((unitF 3 (by decide)).pow 2))
  constructor
  · apply u.mul_left_cancel
    linear_combination a + F 1 * F 6 ^ 2 * F 2 * F 3 ^ 2 * second
  · apply u.mul_left_cancel
    linear_combination b - F 1 ^ 2 * F 6 ^ 6 * F 4 * zero16 -
      F 1 ^ 2 * F 6 ^ 5 * F 2 ^ 2 * sq 3 (by decide) -
      F 1 ^ 2 * F 6 ^ 6 * sq 2 (by decide)

local notation "L" => expand 2 two_ne_zero

private lemma splitTwo {A D B C : S} (h : L D * A = L B + X * L C) :
    D * part 2 0 A = B ∧ D * part 2 1 A = C := by
  have e (r : ℕ) (hr : r < 2) :
      D * part 2 r A = (if r = 0 then B else 0) + (if r = 1 then C else 0) := by
    have g := congrArg (part 2 r) h
    rw [part_mul _ _ _ hr, addPart] at g
    rw [← term 2 r 0 two_ne_zero hr (by decide), ← term 2 r 1 two_ne_zero hr (by decide)]
    simpa only [pow_zero, one_mul, pow_one] using g
  exact ⟨by simpa using e 0 (by decide), by simpa using e 1 (by decide)⟩

private lemma halves (A : S) : part 2 0 (L A) = A ∧ part 2 1 (L A) = 0 := by
  constructor
  · simpa using term 2 0 0 two_ne_zero (by decide) (by decide) A
  · simpa using term 2 1 0 two_ne_zero (by decide) (by decide) A

private lemma evenOdd :
    F 2 * part 2 0 U = 4 * F 4 ∧ part 2 1 U = L (8 * F 1 ^ 7) := by
  have g := congrArg π₀ one_div_f1_sq_two_dissection
  simp only [map_mul, map_add, map_pow, map_ofNat, map_X, red] at g
  have h : L (F 1 ^ 5 * F 4 * F 8 ^ 2) * U =
      L (4 * F 1 * F 2 * F 4 ^ 6) + X * L (8 * F 1 * F 2 ^ 3 * F 8 ^ 4) := by
    apply ((unitF 1 (by decide)).pow 2).mul_left_cancel
    simp only [map_mul, map_pow, map_ofNat, expF 2 1 _ (by decide), expF 2 2 _ (by decide),
      expF 2 4 _ (by decide), expF 2 8 _ (by decide)]
    linear_combination F 2 ^ 5 * F 8 * F 16 ^ 2 * branches.1 + 4 * F 2 * F 4 * g
  obtain ⟨a, b⟩ := splitTwo h
  have u := (((unitF 1 (by decide)).pow 5).mul (unitF 4 (by decide))).mul
    ((unitF 8 (by decide)).pow 2)
  constructor
  · apply u.mul_left_cancel
    linear_combination F 2 * a + F 1 * F 2 ^ 2 * F 4 ^ 2 * fourth 4 (by decide) -
      F 1 * F 4 ^ 2 * F 8 ^ 2 * fourth 1 (by decide)
  · apply u.mul_left_cancel
    rw [map_mul, map_ofNat, map_pow, expF 2 1 _ (by decide)]
    linear_combination b - F 1 * F 2 ^ 7 * F 4 * F 8 ^ 2 * sqPow 1 2 (by decide) -
      F 1 * F 2 ^ 3 * F 4 * F 8 ^ 2 * sqPow 2 3 (by decide) -
      F 1 * F 2 ^ 3 * F 8 ^ 2 * sqPow 4 2 (by decide)

private lemma fourParts :
    part 2 1 (part 2 0 U) = 0 ∧ part 2 0 (part 2 1 U) = 8 * F 1 ^ 7 ∧
      part 2 1 (part 2 1 U) = 0 := by
  have h : L (F 1) * part 2 0 U = L (4 * F 2) + X * L 0 := by
    rw [map_zero, mul_zero, add_zero, map_mul, map_ofNat, expF 2 1 _ (by decide),
      expF 2 2 _ (by decide)]
    exact evenOdd.1
  rw [evenOdd.2]
  refine ⟨?_, halves _⟩
  apply (unitF 1 (by decide)).mul_left_cancel
  rw [mul_zero]
  exact (splitTwo h).2

private lemma fifth :
    part 2 0 (part 2 0 (part 3 2 V)) = 8 * F 1 ^ 5 := by
  have h : part 3 2 V = L (8 * F 1 * F 3 ^ 3) := by
    rw [cycle.2, map_mul, map_mul, map_ofNat, map_pow, expF 2 1 _ (by decide),
      expF 2 3 _ (by decide)]
  rw [h, (halves _).1]
  have g := congrArg π₀ f1_mul_f3_two_dissection
  simp only [map_mul, map_sub, map_pow, map_X, red] at g
  have e : L (F 1 * F 2 ^ 2 * F 3 * F 4 ^ 2 * F 6 ^ 2 * F 12 ^ 2) *
        (8 * F 1 * F 3 ^ 3) =
      L (8 * F 1 ^ 2 * F 4 ^ 4 * F 6 ^ 6 * F 3) +
      X * L (-(8 * F 2 ^ 6 * F 3 ^ 3 * F 12 ^ 4)) := by
    simp only [map_mul, map_pow, map_ofNat, map_neg, expF 2 1 _ (by decide),
      expF 2 2 _ (by decide), expF 2 3 _ (by decide), expF 2 4 _ (by decide),
      expF 2 6 _ (by decide), expF 2 12 _ (by decide)]
    linear_combination 8 * F 6 * g +
      F 1 * F 3 * F 2 * F 4 ^ 2 * F 6 * F 8 ^ 2 * F 12 ^ 2 * F 24 ^ 2 * sq 3 (by decide)
  apply ((((((unitF 1 (by decide)).mul ((unitF 2 (by decide)).pow 2)).mul
    (unitF 3 (by decide))).mul ((unitF 4 (by decide)).pow 2)).mul
    ((unitF 6 (by decide)).pow 2)).mul ((unitF 12 (by decide)).pow 2)).mul_left_cancel
  linear_combination (splitTwo e).1 -
    F 1 ^ 2 * F 2 ^ 2 * F 3 * F 4 ^ 2 * F 6 ^ 2 * F 12 ^ 2 * sqPow 1 2 (by decide) -
    F 1 ^ 2 * F 3 * F 4 ^ 2 * F 6 ^ 2 * F 12 ^ 2 * sqPow 2 2 (by decide) +
    F 1 ^ 2 * F 3 * F 4 ^ 4 * F 6 ^ 2 * sqPow 6 2 (by decide)

private def Good (a n : ℕ) : Prop := ∃ x : ℕ, x ^ 2 = a * n + 1

private def Shape (A : S) (a : ℕ) : Prop :=
  ∀ n, (Good a n → 8 * coeff n A = 8) ∧ (¬ Good a n → 8 * coeff n A = 0)

private lemma pent (n : ℕ) : Good 24 n ↔ ∃ k : ℤ, pentagonal k = n := by
  constructor
  · rintro ⟨x, hx⟩
    have h : x % 6 = 1 ∨ x % 6 = 5 := by
      have e := congrArg (· % 6) hx
      rw [pow_two, Nat.mul_mod] at e
      have l := Nat.mod_lt x (by decide : 0 < 6)
      interval_cases x % 6 <;> norm_num at e <;> omega
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (6 * k - 1) ^ 2 = (x : ℤ) ^ 2 := by
      rcases h with h | h
      · exact ⟨-((x / 6 : ℕ) : ℤ), by rw [show 6 * (-((x / 6 : ℕ) : ℤ)) - 1 =
          -(x : ℤ) by omega, neg_sq]⟩
      · exact ⟨((x / 6 : ℕ) : ℤ) + 1, by congr 1; omega⟩
    refine ⟨k, ?_⟩
    have ex : (x : ℤ) ^ 2 = 24 * (n : ℤ) + 1 := by exact_mod_cast hx
    have he : (pentagonal k : ℤ) = n := by
      nlinarith only [two_mul_natCast_pentagonal k, hk, ex]
    exact_mod_cast he
  · rintro ⟨k, rfl⟩
    refine ⟨(6 * k - 1).natAbs, ?_⟩
    have h : ((6 * k - 1).natAbs : ℤ) ^ 2 = 24 * (pentagonal k : ℤ) + 1 := by
      rw [Int.natCast_natAbs, sq_abs]
      nlinarith only [two_mul_natCast_pentagonal k]
    exact_mod_cast h

private lemma pentShape : Shape (F 1) 24 := by
  intro n
  rw [pent, F, qEulerProduct_one, coeff_map]
  constructor
  · rintro ⟨k, rfl⟩
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.units_eq_one_or k.negOnePow with h | h <;> rw [h] <;> decide
  · intro h
    rw [coeff_pentagonalSeries_eq_zero ℤ h, map_zero, mul_zero]

private lemma fourShape : Shape (F 4) 6 := by
  intro n
  by_cases h : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h
    have e : Good 6 (4 * m) ↔ Good 24 m := by unfold Good; ring_nf
    rw [e, show F 4 = expand 4 (by decide) (F 1) from
      (expF 4 1 (by decide) (by decide)).symm, coeff_expand_mul]
    exact pentShape m
  · have ng : ¬ Good 6 n := by
      rintro ⟨x, hx⟩
      have e := congrArg (· % 8) hx
      rw [pow_two, Nat.mul_mod] at e
      have l := Nat.mod_lt x (by decide : 0 < 8)
      interval_cases x % 8 <;> norm_num at e <;> omega
    rw [show F 4 = expand 4 (by decide) (F 1) from
      (expF 4 1 (by decide) (by decide)).symm, coeff_expand_of_not_dvd _ _ _ h]
    simp [ng]

private lemma tri (n : ℕ) : Good 8 n ↔
    n ∈ (Finset.range (n + 1)).image (fun m => m * (m + 1) / 2) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx⟩
    have ho : x % 2 = 1 := by
      have e := congrArg (· % 2) hx
      rw [pow_two, Nat.mul_mod] at e
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [h] at e
        omega
      · exact h
    obtain ⟨m, hm⟩ : ∃ m, x = 2 * m + 1 := ⟨x / 2, by omega⟩
    rw [hm] at hx
    refine ⟨m, Finset.mem_range.mpr ?_, ?_⟩
    · nlinarith
    · have : m * (m + 1) = 2 * n := by nlinarith
      omega
  · rintro ⟨m, _, rfl⟩
    refine ⟨2 * m + 1, ?_⟩
    have h : m * (m + 1) % 2 = 0 := by
      rw [Nat.mul_mod, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one m with e | e <;> rw [e]
    have e : 2 * (m * (m + 1) / 2) = m * (m + 1) := by omega
    nlinarith

private lemma cubeShape : Shape (F 1 ^ 3) 8 := by
  have h := triangularThetaSeries_mul_pentagonal
  rw [← qEulerProduct_eq_expand 2 two_ne_zero, ← qEulerProduct_one] at h
  have e := congrArg π₀ h
  simp only [map_mul, red, map_pow] at e
  have g : 8 * F 1 ^ 3 = 8 * π₀ triangularThetaSeries := by
    apply (unitF 1 (by decide)).mul_right_cancel
    linear_combination sqPow 1 2 (by decide) - 8 * e
  intro n
  have b := congrArg (coeff n) g
  rw [coeff_ofNat_mul, coeff_ofNat_mul, coeff_map, coeff_triangularThetaSeries] at b
  rw [b, tri]
  split <;> simp_all only [not_true_eq_false, not_false_eq_true, map_one, mul_one,
    map_zero, mul_zero, false_implies, implies_true, and_self]

private noncomputable def shift (p c : ℕ) (hp : p.Prime) (A : S) : S :=
  X ^ c * expand (p ^ 2) (pow_ne_zero _ hp.ne_zero) A

private lemma shiftAt {p c : ℕ} (hp : p.Prime) (A : S) (m : ℕ) :
    coeff (p ^ 2 * m + c) (shift p c hp A) = coeff m A := by
  rw [shift, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel, coeff_expand_mul]

private lemma shiftOff {p c n : ℕ} (hp : p.Prime) (A : S)
    (h : ¬ ∃ m, n = p ^ 2 * m + c) : coeff n (shift p c hp A) = 0 := by
  rw [shift, coeff_X_pow_mul']
  split
  · apply coeff_expand_of_not_dvd
    rintro ⟨m, hm⟩
    exact h ⟨m, by omega⟩
  · rfl

private lemma goodScale {p a c : ℕ} (hp : p.Prime) (ha : 0 < a) (hc : a * c + 1 = p ^ 2)
    (n : ℕ) (hd : p ∣ a * n + 1) :
    Good a n ↔ ∃ m, n = p ^ 2 * m + c ∧ Good a m := by
  constructor
  · rintro ⟨x, hx⟩
    rw [← hx] at hd
    obtain ⟨y, rfl⟩ := hp.dvd_of_dvd_pow hd
    have hy : y ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y ^ 2 by
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hy))
    rw [mul_pow, hz, ← hc] at hx
    have e : a * n = a * (c * z + c) + z := by nlinarith
    have ez : z = a * (n - (c * z + c)) := by rw [Nat.mul_sub, e]; omega
    refine ⟨n - (c * z + c), ?_, y, by omega⟩
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [mul_add, mul_left_comm a, ← ez, ← hc]
    nlinarith
  · rintro ⟨m, rfl, y, hy⟩
    exact ⟨p * y, by rw [mul_pow, hy]; nlinarith⟩

private lemma filterCoeff {p a c : ℕ} {A : S} (hp : p.Prime) (ha : 0 < a)
    (hc : a * c + 1 = p ^ 2) (hA : Shape A a) (n : ℕ) :
    8 * coeff n (shift p c hp A) = if p ∣ a * n + 1 then 8 * coeff n A else 0 := by
  by_cases h : ∃ m, n = p ^ 2 * m + c
  · obtain ⟨m, rfl⟩ := h
    have hd : p ∣ a * (p ^ 2 * m + c) + 1 :=
      ⟨p * (a * m + 1), by nlinarith⟩
    rw [ite_eq_left hd, shiftAt]
    have e := goodScale hp ha hc _ hd
    by_cases hg : Good a m
    · rw [(hA m).1 hg, (hA _).1 (e.mpr ⟨m, rfl, hg⟩)]
    · rw [(hA m).2 hg, (hA _).2]
      rw [e]
      rintro ⟨k, hk, g⟩
      have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (Nat.add_right_cancel hk)
      exact hg (this.symm ▸ g)
  · rw [shiftOff hp A h, mul_zero]
    split
    · next hd =>
        symm
        apply (hA _).2
        rw [goodScale hp ha hc _ hd]
        exact fun ⟨m, hm, _⟩ => h ⟨m, hm⟩
    · rfl

private lemma selectProduct {p a c d n : ℕ} {A : S}
    (hp : p.Prime) (ha : 0 < a) (hc : a * c + 1 = p ^ 2) (hd : 6 * d + 1 = p ^ 2)
    (hA : Shape A a)
    (key : ∀ i j, i + j = n → Good a i → Good 6 j → p ∣ a * i + 1 ∧ p ∣ 6 * j + 1) :
    coeff n (8 * (A * F 4)) = coeff n (shift p (c + d) hp (8 * (A * F 4))) := by
  have e : shift p (c + d) hp (8 * (A * F 4)) = 8 * (shift p c hp A * shift p d hp (F 4)) := by
    simp only [shift, pow_add, map_mul, map_ofNat]
    ring
  rw [e, coeff_ofNat_mul, coeff_ofNat_mul, coeff_mul, coeff_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  have h : i + j = n := Finset.mem_antidiagonal.mp hij
  have f := filterCoeff hp ha hc hA i
  have g := filterCoeff hp (by decide : 0 < 6) hd fourShape j
  dsimp only
  rw [← mul_assoc, ← mul_assoc, f]
  by_cases hi : Good a i
  · by_cases hj : Good 6 j
    · obtain ⟨u, v⟩ := key i j h hi hj
      rw [ite_eq_left u, mul_right_comm, mul_right_comm 8 (coeff i A), g, ite_eq_left v]
    · rw [(fourShape j).2 hj] at g
      simp only [ite_self] at g
      split
      · rw [mul_right_comm, mul_right_comm 8 (coeff i A), g, (fourShape j).2 hj]
      · rw [mul_right_comm, (fourShape j).2 hj, zero_mul, zero_mul]
  · rw [(hA i).2 hi, ite_self, zero_mul, zero_mul]

private lemma primeFive (n : ℕ) (h : 5 ∣ 24 * n + 7) :
    coeff n (8 * F 1 ^ 7) = coeff n (shift 5 7 (by decide) (8 * F 1 ^ 7)) := by
  have e : 8 * F 1 ^ 7 = 8 * (F 1 ^ 3 * F 4) := by
    linear_combination F 1 ^ 3 * sqPow 1 2 (by decide) + F 1 ^ 3 * sq 2 (by decide)
  rw [e]
  apply selectProduct (c := 3) (d := 4) _ (by decide : 0 < 8) (by decide) (by decide) cubeShape
  rintro i j hij ⟨x, hx⟩ ⟨y, hy⟩
  have he : 5 ∣ 3 * x ^ 2 + 4 * y ^ 2 := by rw [hx, hy]; omega
  rw [← ZMod.natCast_eq_zero_iff] at he
  push_cast at he
  have key : ∀ x y : ZMod 5, 3 * x ^ 2 + 4 * y ^ 2 = 0 → x ^ 2 = 0 ∧ y ^ 2 = 0 := by decide
  rw [← hx, ← hy, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  exact key _ _ he

private lemma primeSeven (n : ℕ) (h : 7 ∣ 24 * n + 5) :
    coeff n (8 * F 1 ^ 5) = coeff n (shift 7 10 (by decide) (8 * F 1 ^ 5)) := by
  have e : 8 * F 1 ^ 5 = 8 * (F 1 * F 4) := by
    linear_combination F 1 * sqPow 1 2 (by decide) + F 1 * sq 2 (by decide)
  rw [e]
  apply selectProduct (c := 2) (d := 8) _ (by decide : 0 < 24) (by decide) (by decide) pentShape
  rintro i j hij ⟨x, hx⟩ ⟨y, hy⟩
  have he : 7 ∣ x ^ 2 + 4 * y ^ 2 := by rw [hx, hy]; omega
  rw [← ZMod.natCast_eq_zero_iff] at he
  push_cast at he
  have key : ∀ x y : ZMod 7, x ^ 2 + 4 * y ^ 2 = 0 → x ^ 2 = 0 ∧ y ^ 2 = 0 := by decide
  rw [← hx, ← hy, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  exact key _ _ he

private lemma iterate {p k c : ℕ} (hp : p.Prime) (hc : 24 * c + k = p ^ 2 * k)
    {A : S} (h : ∀ n, p ∣ 24 * n + k → coeff n A = coeff n (shift p c hp A))
    (b n : ℕ) : ∃ m, 24 * m + k = p ^ (2 * b) * (24 * n + k) ∧ coeff m A = coeff n A := by
  induction b with
  | zero => exact ⟨n, by simp, rfl⟩
  | succ b ih =>
    obtain ⟨m, hm, he⟩ := ih
    have e : 24 * (p ^ 2 * m + c) + k = p ^ 2 * (24 * m + k) := by
      linear_combination hc
    refine ⟨p ^ 2 * m + c, ?_, ?_⟩
    · rw [e, hm, Nat.mul_succ, pow_add]
      ring
    · rw [h _ (by rw [e]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _),
        shiftAt, he]

lemma negStep (n : ℕ) : coeff (9 * n + 4) T = -coeff n T := by
  have h := congrArg (coeff n) cycle.1
  rw [V, cp, cp, map_neg] at h
  rwa [show 9 * n + 4 = 3 * (3 * n + 1) + 1 by omega]

lemma index (α k i : ℕ) (h : 2 * i + 1 = 3 ^ (4 * α + 2) * (2 * k + 1)) :
    (pedNineNine i : ZMod 16) = coeff k T := by
  induction α generalizing k with
  | zero =>
    have e : i = 3 * (3 * k + 1) + 1 := by norm_num at h; omega
    rw [T, R, cp, cp, P, coeff_map, coeff_mk, e]
    rfl
  | succ α ih =>
    have e : 2 * i + 1 = 3 ^ (4 * α + 2) * (2 * (9 * (9 * k + 4) + 4) + 1) := by
      rw [h, show 4 * (α + 1) + 2 = 4 * α + 2 + 4 by omega, pow_add]
      ring
    rw [ih _ e, negStep, negStep, neg_neg]

private lemma progression (α k a b : ℕ) (hb : Odd b)
    (h : 2 * a + b = 3 ^ (4 * α + 2) * (2 * k + 1)) :
    (pedNineNine (a + (b - 1) / 2) : ZMod 16) = coeff k T := by
  apply index α
  rw [← h]
  obtain ⟨l, hl⟩ := hb
  omega

private lemma vanishing (n : ℕ) : coeff (12 * n + 6) T = 0 ∧ coeff (12 * n + 9) T = 0 := by
  have a := congrArg (coeff n) fourParts.1
  have b := congrArg (coeff n) fourParts.2.2
  simp only [U, cp, map_zero] at a b
  rw [show 12 * n + 6 = 3 * (2 * (2 * n + 1) + 0) + 0 by omega,
    show 12 * n + 9 = 3 * (2 * (2 * n + 1) + 1) + 0 by omega]
  exact ⟨a, b⟩

private lemma stable (n : ℕ) : -coeff (6 * n + 3) T = coeff (6 * n + 3) T := by
  have h : -(part 2 1 U) = part 2 1 U := by
    rw [evenOdd.2, ← map_neg]
    congr 1
    linear_combination -(F 1 ^ 7) * zero16
  have e := congrArg (coeff n) h
  rw [map_neg, U, cp, cp] at e
  rwa [show 6 * n + 3 = 3 * (2 * n + 1) + 0 by omega]

private lemma seventhCoeff (n : ℕ) : coeff (12 * n + 3) T = coeff n (8 * F 1 ^ 7) := by
  have h := congrArg (coeff n) fourParts.2.1
  rw [U, cp, cp, cp] at h
  rwa [show 12 * n + 3 = 3 * (2 * (2 * n + 0) + 1) + 0 by omega]

private lemma fifthCoeff (n : ℕ) : coeff (36 * n + 7) T = coeff n (8 * F 1 ^ 5) := by
  have h := congrArg (coeff n) fifth
  rw [V, cp, cp, cp, cp] at h
  rwa [show 36 * n + 7 = 3 * (3 * (2 * (2 * n + 0) + 0) + 2) + 1 by omega]

private lemma castCoeff (n k : ℕ) :
    ((coeff n (8 * 𝔣 1 ^ k) : ℤ) : ZMod 16) = coeff n (8 * F 1 ^ k) := by
  rw [F, ← map_pow, ← map_ofNat π₀, ← map_mul, coeff_map]
  rfl

end pedNineNine_more_congruences_mod_sixteen

open pedNineNine_more_congruences_mod_sixteen in
/-- **Further congruences modulo 16 for $\mathrm{ped}_{9,9}$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, an integer power series in $q$, and let
$\mathrm{ped}_{9,9}(n)$ be the coefficient of $q^n$ in $f_4 f_{18} / (f_1 f_9)$. Then for all
natural numbers $\alpha$, $\beta$, $\gamma$ and $n$ the following congruences modulo $16$ hold,
where every division is exact.

(58) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} n + (13 \cdot 3^{4\alpha+2} - 1)/2) \equiv 0$.

(59) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} n + (19 \cdot 3^{4\alpha+2} - 1)/2) \equiv 0$.

(60) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} \cdot 5^{2\beta} n +
(7 \cdot 3^{4\alpha+2} \cdot 5^{2\beta} - 1)/2)$ is congruent to the coefficient of $q^n$ in
$8 f_1^7$.

(61) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} \cdot 5^{2\beta+1} (5n + i) +
(11 \cdot 3^{4\alpha+2} \cdot 5^{2\beta+1} - 1)/2) \equiv 0$ for $i \in \{0, 2, 3, 4\}$.

(62) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+5} n + (13 \cdot 3^{4\alpha+4} - 1)/2) \equiv 0$.

(63) $\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+5} n + (7 \cdot 3^{4\alpha+4} - 1)/2) \equiv
\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+3} n + (7 \cdot 3^{4\alpha+2} - 1)/2)$.

(64) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} \cdot 7^{2\gamma} n +
(5 \cdot 3^{4\alpha+3} \cdot 7^{2\gamma} - 1)/2)$ is congruent to the coefficient of $q^n$ in
$8 f_1^5$.

(65) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} \cdot 7^{2\gamma+1} (7n + j) +
(11 \cdot 3^{4\alpha+3} \cdot 7^{2\gamma+1} - 1)/2) \equiv 0$ for $j \in \{0, 2, 3, 4, 5, 6\}$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 3 (`integers-2025-A69-thm-3`). -/
public theorem pedNineNine_more_congruences_mod_sixteen (α β γ n : ℕ) :
    pedNineNine (4 * 3 ^ (4 * α + 3) * n + (13 * 3 ^ (4 * α + 2) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 3) * n + (19 * 3 ^ (4 * α + 2) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * n +
      (7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) - 1) / 2)
      ≡ coeff n (8 * 𝔣 1 ^ 7) [ZMOD 16] ∧
    (∀ i ∈ ({0, 2, 3, 4} : Finset ℕ),
      pedNineNine (4 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) * (5 * n + i) +
        (11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β + 1) - 1) / 2) ≡ 0 [ZMOD 16]) ∧
    pedNineNine (4 * 3 ^ (4 * α + 5) * n + (13 * 3 ^ (4 * α + 4) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (2 * 3 ^ (4 * α + 5) * n + (7 * 3 ^ (4 * α + 4) - 1) / 2) ≡
      pedNineNine (2 * 3 ^ (4 * α + 3) * n + (7 * 3 ^ (4 * α + 2) - 1) / 2) [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 4) * 7 ^ (2 * γ) * n +
      (5 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ) - 1) / 2)
      ≡ coeff n (8 * 𝔣 1 ^ 5) [ZMOD 16] ∧
    ∀ j ∈ ({0, 2, 3, 4, 5, 6} : Finset ℕ),
      pedNineNine (4 * 3 ^ (4 * α + 4) * 7 ^ (2 * γ + 1) * (7 * n + j) +
        (11 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ + 1) - 1) / 2) ≡ 0 [ZMOD 16] := by
  have o3 : ∀ k : ℕ, Odd (3 ^ k) := fun _ => (by decide : Odd (3 : ℕ)).pow
  have o5 : ∀ k : ℕ, Odd (5 ^ k) := fun _ => (by decide : Odd (5 : ℕ)).pow
  have o7 : ∀ k : ℕ, Odd (7 ^ k) := fun _ => (by decide : Odd (7 : ℕ)).pow
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
    rw [Int.cast_zero, progression α (12 * n + 6) _ _ ((by decide : Odd (13 : ℕ)).mul (o3 _))
      (by ring), (vanishing n).1]
  · apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
    rw [Int.cast_zero, progression α (12 * n + 9) _ _ ((by decide : Odd (19 : ℕ)).mul (o3 _))
      (by ring), (vanishing n).2]
  · obtain ⟨m, hm, he⟩ := iterate (by decide : Nat.Prime 5) (by decide) primeFive β n
    apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
    rw [castCoeff, progression α (12 * m + 3) _ _
      (((by decide : Odd (7 : ℕ)).mul (o3 _)).mul (o5 _)) (by
        linear_combination 3 ^ (4 * α + 2) * hm.symm), seventhCoeff, he]
  · intro i hi
    obtain ⟨m, hm, he⟩ := iterate (by decide : Nat.Prime 5) (by decide) primeFive β
      (5 * (5 * n + i) + 2)
    apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
    rw [Int.cast_zero, progression α (12 * m + 3) _ _
      (((by decide : Odd (11 : ℕ)).mul (o3 _)).mul (o5 _)) (by
        linear_combination 3 ^ (4 * α + 2) * hm.symm), seventhCoeff, he, primeFive _ (by omega)]
    apply shiftOff
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rintro ⟨l, hl⟩
    norm_num at hl
    omega
  · apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
    rw [Int.cast_zero, progression α (9 * (12 * n + 6) + 4) _ _
      ((by decide : Odd (13 : ℕ)).mul (o3 _)) (by ring), negStep, (vanishing n).1, neg_zero]
  · apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
    rw [progression α (9 * (6 * n + 3) + 4) _ _
      ((by decide : Odd (7 : ℕ)).mul (o3 _)) (by ring),
      progression α (6 * n + 3) _ _ ((by decide : Odd (7 : ℕ)).mul (o3 _)) (by ring),
      negStep, stable]
  · obtain ⟨m, hm, he⟩ := iterate (by decide : Nat.Prime 7) (by decide) primeSeven γ n
    apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
    rw [castCoeff, progression α (36 * m + 7) _ _
      (((by decide : Odd (5 : ℕ)).mul (o3 _)).mul (o7 _)) (by
        linear_combination 3 ^ (4 * α + 3) * hm.symm), fifthCoeff, he]
  · intro j hj
    obtain ⟨m, hm, he⟩ := iterate (by decide : Nat.Prime 7) (by decide) primeSeven γ
      (7 * (7 * n + j) + 3)
    apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
    rw [Int.cast_zero, progression α (36 * m + 7) _ _
      (((by decide : Odd (11 : ℕ)).mul (o3 _)).mul (o7 _)) (by
        linear_combination 3 ^ (4 * α + 3) * hm.symm), fifthCoeff, he, primeSeven _ (by omega)]
    apply shiftOff
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rintro ⟨l, hl⟩
    norm_num at hl
    omega

end

end MetaMathlibExt
