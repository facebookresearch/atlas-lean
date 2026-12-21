/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PedOverpartitionsDissectionsDefs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.EtaTransform
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection
import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionRatioFourOne

/-!
# Cubic coefficient congruences for `[9,18]`-overpartitions

Write `part i` for extraction of coefficients at `3n+i`. Starting with the generating
function, `part 1` followed by `part 2` gives `12 A`. Modulo nine, `part 0` sends `A`
to `B` and `part 2` sends `B` to `3 A`. Thus the next three extractions (0, 2, 0)
give `9 B` modulo 27, and one more (2) gives zero. Modulo three, `B` is the cubic
quotient. On the vector side, every entry after the initial vector is divisible by
three, so multiplying by nine leaves only the initial case to match.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

namespace PedCubic

noncomputable section

local notation "S" => ℤ⟦X⟧
local notation "E" => expand 3 (by decide) (R := ℤ)
local notation "K" => FractionRing S
local notation "ι" => algebraMap S K

open one_div_f1_pow_four_eight_twelve_two_dissection QPochhammer

-- Clear the denominators in the analytic dissection before transferring it.
private lemma first_identity :
    𝔣 3 ^ 4 * 𝔣 36 ^ 2 * 𝔣 4 * 𝔣 18 ^ 2 =
      𝔣 1 * (𝔣 3 * 𝔣 12 * 𝔣 18 ^ 6 + X * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 36 ^ 3 +
        2 * X ^ 2 * 𝔣 3 * 𝔣 6 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3) := by
  have h2 : Represents 2 (fun _ ↦ 2) := by simpa using represents_const 2
  apply Represents.eq_of_eval
  · repeat' first | apply Represents.pow | apply Represents.mul | apply represents_euler | decide
  · repeat' first | apply Represents.pow | apply Represents.mul | apply Represents.add
                  | apply represents_euler | exact represents_X | exact h2 | decide
  intro q _ hq
  let f (k : ℕ) := eulerFunction (q ^ k)
  have hp (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 := by
    rw [show f k = _ from eulerFunction_eq_tprod (hp k hk)]
    exact ColoredPartitionsJensen.eulerP_ne_zero (hp k hk)
  have he (k : ℕ) (hk : k ≠ 0) : f k = qPochhammerInfRaw (q ^ k) (q ^ k) := by
    simp only [f, eulerFunction_eq_tprod (hp k hk), qPochhammerInfRaw_eq_tprod, ← pow_succ']
  have h : f 4 / f 1 = f 12 * f 18 ^ 4 / (f 3 ^ 3 * f 36 ^ 2) +
      q * f 6 ^ 2 * f 9 ^ 3 * f 36 / (f 3 ^ 4 * f 18 ^ 2) +
      2 * q ^ 2 * f 6 * f 18 * f 36 / f 3 ^ 3 := by
    simpa only [he 1 (by decide), he 3 (by decide), he 4 (by decide), he 6 (by decide),
      he 9 (by decide), he 12 (by decide), he 18 (by decide), he 36 (by decide), pow_one] using
      qPochhammer_three_dissection_ratio_four_one q hq
  field_simp [hn 1 (by decide), hn 3 (by decide), hn 18 (by decide), hn 36 (by decide)] at h
  dsimp only [f] at h
  simp only [id_eq]
  linear_combination h

private def invF (k : ℕ) : S := invOfUnit (𝔣 k) 1

private lemma invF_mul (k : ℕ) [NeZero k] : invF k * 𝔣 k = 1 :=
  invOfUnit_mul _ _ (constantCoeff_qEulerProduct (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)))

private lemma f_ne (k : ℕ) [NeZero k] : 𝔣 k ≠ 0 := by
  exact right_ne_zero_of_mul (by rw [invF_mul]; exact one_ne_zero : invF k * 𝔣 k ≠ 0)

private lemma map_f_ne (k : ℕ) [NeZero k] : ι (𝔣 k) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr (f_ne k)

private lemma map_invF (k : ℕ) [NeZero k] : ι (invF k) = (ι (𝔣 k))⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, invF_mul, map_one])

private lemma expand_f (k : ℕ) [NeZero k] : E (𝔣 k) = 𝔣 (3 * k) :=
  expand_qEulerProduct _ _ _ (NeZero.ne k)

private lemma expand_invF (k : ℕ) [NeZero k] : E (invF k) = invF (3 * k) := by
  apply mul_right_cancel₀ (f_ne (3 * k))
  rw [invF_mul, ← expand_f, ← map_mul, invF_mul, map_one]

private def part (r : ℕ) (g : S) : S := mk fun n => coeff (3 * n + r) g

private lemma coeff_part (n r : ℕ) (g : S) : coeff n (part r g) = coeff (3 * n + r) g :=
  coeff_mk _ _

private lemma parts (a b c : S) :
    let g := E a + X * E b + X ^ 2 * E c
    part 0 g = a ∧ part 1 g = b ∧ part 2 g = c := by
  dsimp only
  have hx (g : S) : X * E g = X ^ 1 * E g := by rw [pow_one]
  rw [hx b]
  refine ⟨?_, ?_, ?_⟩ <;> ext n <;>
    simp only [coeff_part, map_add, coeff_X_pow_mul', coeff_expand] <;>
    split_ifs <;> first | omega | (simp only [zero_add, add_zero]; congr 2; omega)

-- All the denominators below are products of positive-index Euler products.
local macro "clearProducts" : tactic => `(tactic| (
  apply IsFractionRing.injective S K
  simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, map_one, map_invF]
  field_simp [map_f_ne 1, map_f_ne 2, map_f_ne 3, map_f_ne 6, map_f_ne 9,
    map_f_ne 12, map_f_ne 18, map_f_ne 36]))

private def p : S := 𝔣 2 * invF 1 ^ 2
private def psi : S := 𝔣 2 ^ 2 * invF 1
private def a : S := 𝔣 2 ^ 4 * 𝔣 3 ^ 6 * invF 1 ^ 8 * invF 6 ^ 3
private def v : S := 𝔣 3 ^ 2 * invF 6
private def w : S := 𝔣 2 * 𝔣 3 ^ 2 * invF 1 * invF 6
private def r : S := 𝔣 1 * 𝔣 6 ^ 3 * invF 2 * invF 3 ^ 3
private def t : S := X * E r
private def y : S := X * r ^ 3

private lemma first_part : part 1 (mk pedNineEighteen) = 𝔣 3 ^ 2 * p ^ 2 := by
  let b := 𝔣 4 * 𝔣 6 ^ 6 * invF 1 ^ 3 * invF 3 * invF 12 ^ 3
  let c := 2 * 𝔣 2 * 𝔣 6 ^ 3 * invF 1 ^ 3 * invF 3
  suffices mk pedNineEighteen = E b + X * E (𝔣 3 ^ 2 * p ^ 2) + X ^ 2 * E c by
    rw [this, (parts _ _ _).2.1]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (f_ne 1) (f_ne 9)) (f_ne 36))
  rw [pedNineEighteen_generatingFunction]
  simp only [b, c, p, map_mul, map_pow, map_ofNat, expand_f, expand_invF]
  norm_num only
  have h := congrArg ι first_identity
  simp only [map_mul, map_pow, map_add, map_ofNat] at h
  clearProducts
  linear_combination h

private lemma p_split : p = E a * (1 + 2 * t + 4 * t ^ 2) := by
  have h := congrArg ι f2_div_f1_sq_dissection
  simp only [map_mul, map_pow, map_add, map_ofNat] at h
  simp only [p, t, a, r, map_mul, map_pow, expand_f, expand_invF]
  norm_num only
  clearProducts
  linear_combination h

private lemma psi_split : psi = E w * (1 + t) := by
  have h := congrArg ι f2_sq_div_f1_dissection
  simp only [map_mul, map_pow, map_add] at h
  simp only [psi, t, w, r, map_mul, map_pow, expand_f, expand_invF]
  norm_num only
  clearProducts
  linear_combination h

private lemma phi_split : 𝔣 1 ^ 2 * invF 2 = E v * (1 - 2 * t) := by
  have h := congrArg ι qEulerProduct_sq_div_three_dissection
  simp only [map_mul, map_pow, map_sub, map_ofNat] at h
  simp only [v, t, r, map_mul, map_pow, expand_f, expand_invF]
  norm_num only
  clearProducts
  linear_combination h

private lemma expand_y : E y = t ^ 3 := by simp [t, y, mul_pow]

-- The dissection of the reciprocal times that of the original series is one.
private lemma geometric : a * v * (1 - 8 * y) = 1 := by
  have h : p * (𝔣 1 ^ 2 * invF 2) = 1 := by
    unfold p
    clearProducts
  rw [p_split, phi_split] at h
  have he : E (a * v * (1 - 8 * y)) = E 1 := by
    rw [map_mul, map_mul, map_sub, map_mul, map_one, map_ofNat, expand_y]
    linear_combination h
  ext n
  simpa only [coeff_expand_mul] using congrArg (coeff (3 * n)) he

private lemma polynomial_parts (d u b c : S) :
    let g := E d * (E u + t * E b + t ^ 2 * E c)
    part 0 g = d * u ∧ part 2 g = d * r ^ 2 * c := by
  have h : E d * (E u + t * E b + t ^ 2 * E c) =
      E (d * u) + X * E (d * r * b) + X ^ 2 * E (d * r ^ 2 * c) := by
    simp only [t, map_mul, map_pow]
    ring
  dsimp only
  rw [h]
  exact ⟨(parts _ _ _).1, (parts _ _ _).2.2⟩

private def A : S := 𝔣 3 ^ 6 * p ^ 6
private def B : S := 𝔣 3 ^ 4 * invF 6 ^ 2 * p ^ 4 * psi ^ 2

private lemma second_part : part 2 (part 1 (mk pedNineEighteen)) = 12 * A := by
  let d := 𝔣 1 ^ 2 * a ^ 2
  have h : 𝔣 3 ^ 2 * p ^ 2 = E d *
      (E (1 + 16 * y) + t * E (4 + 16 * y) + t ^ 2 * E 12) := by
    rw [p_split]
    simp only [d, map_add, map_ofNat, map_one, map_mul, map_pow, expand_y, expand_f]
    norm_num only
    ring
  have hd : d * r ^ 2 = A := by
    unfold d A a p r
    clearProducts
  rw [first_part, h, (polynomial_parts _ _ _ _).2, hd, mul_comm]

-- Sort the powers of t by residue modulo three, using t³ = E y. Only one
-- residue in each expansion is needed. Keep the multiples of nine explicit.
private lemma sixth_power :
    (1 + 2 * t + 4 * t ^ 2) ^ 6 =
      E ((1 - 8 * y) ^ 4 + 9 * (48 * y + 960 * y ^ 2 + 3072 * y ^ 3)) +
      t * E (12 + 1440 * y + 16128 * y ^ 2 + 21504 * y ^ 3) +
      t ^ 2 * E (84 + 4032 * y + 23040 * y ^ 2 + 12288 * y ^ 3) := by
  simp only [map_add, map_sub, map_one, map_ofNat, map_mul, map_pow, expand_y]
  ring

private lemma mixed_power :
    (1 + 2 * t + 4 * t ^ 2) ^ 4 * (1 + t) ^ 2 =
      E (1 + 216 * y + 1968 * y ^ 2 + 1024 * y ^ 3) +
      t * E (10 + 600 * y + 2304 * y ^ 2 + 256 * y ^ 3) +
      t ^ 2 * E (3 * (1 - 8 * y) ^ 2 + 9 * (6 + 144 * y + 192 * y ^ 2)) := by
  simp only [map_add, map_sub, map_one, map_ofNat, map_mul, map_pow, expand_y]
  ring

private lemma part_zero_A : ∃ g : S, part 0 A = B + 9 * g := by
  let d := 𝔣 1 ^ 6 * a ^ 6
  have h : A = E d * (1 + 2 * t + 4 * t ^ 2) ^ 6 := by
    simp only [d, A, p_split, map_mul, map_pow, expand_f, mul_pow, mul_assoc]
  have hd : 𝔣 1 ^ 6 * a ^ 2 = B * v ^ 4 := by
    unfold B v a p psi
    clearProducts
  refine ⟨d * (48 * y + 960 * y ^ 2 + 3072 * y ^ 3), ?_⟩
  rw [h, sixth_power, (polynomial_parts _ _ _ _).1, mul_add]
  have hd' : d * (1 - 8 * y) ^ 4 = B := by
    calc
      _ = 𝔣 1 ^ 6 * a ^ 2 * a ^ 4 * (1 - 8 * y) ^ 4 := by unfold d; ring
      _ = B * (a * v * (1 - 8 * y)) ^ 4 := by rw [hd]; ring
      _ = B := by rw [geometric, one_pow, mul_one]
  rw [hd']
  ring

private lemma part_two_B : ∃ g : S, part 2 B = 3 * A + 9 * g := by
  let d := 𝔣 1 ^ 4 * invF 2 ^ 2 * a ^ 4 * w ^ 2
  have h : B = E d * ((1 + 2 * t + 4 * t ^ 2) ^ 4 * (1 + t) ^ 2) := by
    simp only [d, B, p_split, psi_split, map_mul, map_pow, expand_f, expand_invF]
    norm_num only
    ring
  have hd : d * r ^ 2 = A * (a * v) ^ 2 := by
    unfold d A v a r w p
    clearProducts
  refine ⟨d * r ^ 2 * (6 + 144 * y + 192 * y ^ 2), ?_⟩
  rw [h, mixed_power, (polynomial_parts _ _ _ _).2, mul_add, hd]
  have ht : A * (a * v) ^ 2 * (3 * (1 - 8 * y) ^ 2) = 3 * A := by
    rw [show A * (a * v) ^ 2 * (3 * (1 - 8 * y) ^ 2) =
      3 * A * (a * v * (1 - 8 * y)) ^ 2 by ring, geometric]
    ring
  rw [ht]
  ring

private def cubic : S := 𝔣 3 * 𝔣 6 * invOfUnit (𝔣 1 * 𝔣 2) 1

-- The extra factor in B is (f₃ f₂³ / (f₁³ f₆))³, which disappears modulo three.
private lemma B_mod_three (n : ℕ) : coeff n B ≡ coeff n cubic [ZMOD 3] := by
  let m := map (Int.castRingHom (ZMod 3))
  have hm (k : ℕ) [NeZero k] : m (𝔣 k) ≠ 0 := by
    exact right_ne_zero_of_mul (show m (invF k) * m (𝔣 k) ≠ 0 by
      rw [← map_mul, invF_mul, map_one]; exact one_ne_zero)
  have hc (k : ℕ) [NeZero k] : m (𝔣 (3 * k)) = m (𝔣 k) ^ 3 := by
    rw [← expand_f]
    simpa only [m, map_expand, ZMod.card] using FiniteField.PowerSeries.expand_card (m (𝔣 k))
  have hi : invOfUnit (𝔣 1 * 𝔣 2) 1 = invF 1 * invF 2 := by
    apply mul_right_cancel₀ (mul_ne_zero (f_ne 1) (f_ne 2))
    rw [invOfUnit_mul _ _ (by simp [constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 2)]), mul_mul_mul_comm, invF_mul, invF_mul,
      one_mul]
  have h : B * (𝔣 1 ^ 3 * 𝔣 6) ^ 3 = cubic * (𝔣 3 * 𝔣 2 ^ 3) ^ 3 := by
    rw [cubic, hi]
    unfold B p psi
    clearProducts
  have h' := congrArg m h
  simp only [map_mul, map_pow, show m (𝔣 3) = _ from hc 1,
    show m (𝔣 6) = _ from hc 2] at h'
  have he : m B = m cubic := mul_right_cancel₀
    (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 3 (hm 1)) (pow_ne_zero 3 (hm 2)))) h'
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  simpa only [m, coeff_map, Int.coe_castRingHom] using congrArg (coeff n) he

private lemma progression (n : ℕ) : pedNineEighteen (243 * n + 61) ≡ 9 * coeff n B [ZMOD 27] := by
  obtain ⟨g, hg⟩ := part_zero_A
  obtain ⟨h, hh⟩ := part_two_B
  have ha (m : ℕ) : coeff (3 * m) A = coeff m B + 9 * coeff m g := by
    simpa only [coeff_part, add_zero, map_add, coeff_ofNat_mul] using congrArg (coeff m) hg
  have hb (m : ℕ) : coeff (3 * m + 2) B = 3 * coeff m A + 9 * coeff m h := by
    simpa only [coeff_part, map_add, coeff_ofNat_mul] using congrArg (coeff m) hh
  have he := congrArg (coeff (3 * (3 * (3 * n) + 2))) second_part
  rw [coeff_part, coeff_part, coeff_mk, coeff_ofNat_mul, ha, hb, ha,
    show 3 * (3 * (3 * (3 * (3 * n) + 2)) + 2) + 1 = 243 * n + 61 by ring] at he
  rw [he, Int.ModEq]
  omega

private lemma initial (n : ℕ) :
    pedNineEighteen (243 * n + 61) ≡ coeff n (9 * cubic) [ZMOD 27] := by
  have h := B_mod_three n
  have hp := progression n
  rw [coeff_ofNat_mul]
  unfold Int.ModEq at *
  omega

private lemma vanish (n : ℕ) : pedNineEighteen (729 * n + 547) ≡ 0 [ZMOD 27] := by
  obtain ⟨g, hg⟩ := part_two_B
  have he := progression (3 * n + 2)
  rw [show 243 * (3 * n + 2) + 61 = 729 * n + 547 by ring, ← coeff_part, hg, map_add,
    coeff_ofNat_mul, coeff_ofNat_mul] at he
  unfold Int.ModEq at *
  omega

-- The odd progression is the 3n+2 part of the even one; moving back to an
-- even exponent takes the 3n part. Thus they all vanish from exponent six on.
private lemma odd_vanish (α n : ℕ) :
    pedNineEighteen (3 ^ (2 * α + 6) * n + (3 ^ (2 * α + 7) + 1) / 4) ≡ 0 [ZMOD 27] := by
  induction α generalizing n with
  | zero => simpa using vanish n
  | succ α ih =>
    convert ih (9 * n + 6) using 2
    rw [show 2 * (α + 1) + 6 = 2 * α + 6 + 2 by omega,
      show 2 * (α + 1) + 7 = 2 * α + 6 + 3 by omega,
      show 2 * α + 7 = 2 * α + 6 + 1 by omega, pow_add 3 (2 * α + 6) 2,
      pow_add 3 (2 * α + 6) 3, pow_succ 3 (2 * α + 6), mul_add, ← mul_assoc _ 9,
      show (3 : ℕ) ^ 2 = 9 by decide, show (3 : ℕ) ^ 3 = 27 by decide]
    omega

private lemma even_vanish (α n : ℕ) :
    pedNineEighteen (3 ^ (2 * (α + 1) + 5) * n + (3 ^ (2 * (α + 1) + 5) + 1) / 4) ≡
      0 [ZMOD 27] := by
  rw [show 2 * (α + 1) + 5 = 2 * α + 7 by omega]
  simpa only [show 2 * α + 7 = 2 * α + 6 + 1 by omega, pow_succ, mul_assoc] using
    odd_vanish α (3 * n)

private lemma vector_dvd (k j : ℕ) : 3 ∣ cubicCoeffVector (k + 1) j := by
  induction k generalizing j with
  | zero =>
    have hz (i : ℕ) : chanCubicMatrix 0 i = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => cases i <;> simp [chanCubicMatrix, ih]
    simp only [cubicCoeffVector, pow_zero, Finset.sum_range_one, ↓reduceIte, one_mul,
      mul_zero, zero_add, show Even (0 : ℕ) by decide]
    cases j <;> simp [chanCubicMatrix, hz]
  | succ k ih =>
    rw [cubicCoeffVector]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (ih i) _

private lemma sum_vanish (k n l : ℕ) (hk : 0 < k) :
    coeff n (9 * ∑ i ∈ Finset.range (3 ^ k), (cubicCoeffVector k i : S) * X ^ i *
      (𝔣 3 * 𝔣 6) ^ (4 * i + l) * invOfUnit ((𝔣 1 * 𝔣 2) ^ (4 * i + l)) 1) ≡ 0 [ZMOD 27] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Int.modEq_zero_iff_dvd, coeff_ofNat_mul, map_sum, Finset.mul_sum]
  apply Finset.dvd_sum
  intro i _
  rw [mul_assoc _ _ (invOfUnit _ _), mul_assoc _ (X ^ i), coeff_intCast_mul, Int.cast_id]
  obtain ⟨d, hd⟩ := vector_dvd j i
  rw [hd, ← mul_assoc, ← mul_assoc, show (9 : ℤ) * 3 = 27 by decide, mul_assoc]
  exact dvd_mul_right _ _

end

end PedCubic

open PedCubic

/-- **Congruences modulo 27 for [9, 18]-overpartitions from the cubic coefficient vectors.** Let
$\mathrm{ped}_{9,18}(n)$ be the number of $[9, 18]$-overpartitions of $n$ with even parts
distinct, let $f_k = \prod_{m \ge 1} (1 - q^{km})$, let
$X_\alpha = (x_{\alpha,1}, x_{\alpha,2}, \dots)$ be the coefficient vectors built from Chan's
matrix, and read congruences between integer power series in $q$ coefficientwise. For all
$\alpha \ge 0$, modulo $27$,
(124) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(3^{2\alpha+5} n + (3^{2\alpha+5} + 1)/4\bigr) q^n
\equiv 9 \sum_{i=1}^{3^{2\alpha}} x_{2\alpha,i} \, q^{i-1}
\left(\frac{f_3 f_6}{f_1 f_2}\right)^{4i-3}$ and
(125) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(3^{2\alpha+6} n + (3^{2\alpha+7} + 1)/4\bigr) q^n
\equiv 9 \sum_{i=1}^{3^{2\alpha+1}} x_{2\alpha+1,i} \, q^{i-1}
\left(\frac{f_3 f_6}{f_1 f_2}\right)^{4i-1}$.
All divisions by $4$ are exact, and $f_1 f_2$ is invertible as a power series because its
constant term is $1$.

The quotient $f_3 f_6 / (f_1 f_2)$ is the generating function of 3-regular cubic partitions.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 8 (`integers-2025-A69-thm-8`). -/
public theorem pedNineEighteen_cubicCoeffVector_congruences (α n : ℕ) :
    pedNineEighteen (3 ^ (2 * α + 5) * n + (3 ^ (2 * α + 5) + 1) / 4) ≡
      coeff n (9 * ∑ i ∈ Finset.range (3 ^ (2 * α)), (cubicCoeffVector (2 * α) i : ℤ⟦X⟧) *
        X ^ i * (𝔣 3 * 𝔣 6) ^ (4 * i + 1) * invOfUnit ((𝔣 1 * 𝔣 2) ^ (4 * i + 1)) 1) [ZMOD 27] ∧
    pedNineEighteen (3 ^ (2 * α + 6) * n + (3 ^ (2 * α + 7) + 1) / 4) ≡
      coeff n (9 * ∑ i ∈ Finset.range (3 ^ (2 * α + 1)),
        (cubicCoeffVector (2 * α + 1) i : ℤ⟦X⟧) * X ^ i * (𝔣 3 * 𝔣 6) ^ (4 * i + 3) *
          invOfUnit ((𝔣 1 * 𝔣 2) ^ (4 * i + 3)) 1) [ZMOD 27] := by
  constructor
  · cases α with
    | zero =>
      simpa [cubicCoeffVector, cubic] using initial n
    | succ α => exact (even_vanish α n).trans (sum_vanish _ n 1 (by omega)).symm
  · exact (odd_vanish α n).trans (sum_vanish _ n 3 (by omega)).symm

end MetaMathlibExt
