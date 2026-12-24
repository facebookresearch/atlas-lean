/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriples
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
public import MathlibExt.NumberTheory.QuadraticForms.SqrtNeg2Count
import MathlibExt.NumberTheory.DivisorCountParity
import MathlibExt.NumberTheory.SquareModEight
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Congruences for overcubic partition triples at even arguments

The signed square theta series reduces the overcubic generating function modulo sixteen.
Representation counts for `x² + 2y²` then give character divisor sums, whose multiplicativity
and parity imply the congruences. Tripling `192n + 8` doubles its character divisor sum,
so the congruence for the count at `192n + 8` modulo four gives one at `576n + 24` modulo eight.

## References

* S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility Properties for
  Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 4, eqs. (9)-(15) and (17).
-/

open PowerSeries
namespace MetaMathlibExt
@[expose] public section
local notation "S" => (ZMod 16)⟦X⟧
private lemma sixteen_zero : (16 : S) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (C (R := ZMod 16)) (show (16 : ZMod 16) = 0 by decide)
private lemma inverse_cube (a : S) :
    (1 + 2 * a) ^ 3 * (1 + 10 * a + 8 * a ^ 2) = 1 := by
  linear_combination (a + 5 * a ^ 2 + 11 * a ^ 3 + 11 * a ^ 4 + 4 * a ^ 5) * sixteen_zero
/-- **Positive half of the square theta series.** The power series whose coefficient of $q^n$ is
$1$ when $n>0$ is a perfect square and $0$ otherwise. -/
noncomputable def halfTheta : ℤ⟦X⟧ :=
  mk fun n => if n = 0 then 0 else if IsSquare n then 1 else 0
private lemma theta_eq : squareThetaSeries = 1 + 2 * halfTheta := by
  ext n
  rw [coeff_squareThetaSeries]
  by_cases hn : n = 0
  · subst n
    simp [halfTheta]
  have hs : n ∈ (Finset.Icc 1 n).image (fun m => m ^ 2) ↔ IsSquare n := by
    constructor
    · rintro h
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨m, pow_two m⟩
    · rintro ⟨m, rfl⟩
      apply Finset.mem_image.mpr
      refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, pow_two m⟩
      · by_contra! h
        simp [show m = 0 by omega] at hn
      · exact Nat.le_mul_self m
  simp [halfTheta, hn, hs]
private abbrev roots (k n : ℕ) : Type := {x : ℤ // (k : ℤ) * x ^ 2 = n}
private lemma root_bound (k n : ℕ) (hk : 0 < k) (x : ℤ)
    (hx : (k : ℤ) * x ^ 2 = n) : -(n : ℤ) ≤ x ∧ x ≤ n := by
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hle : x ^ 2 ≤ n := by nlinarith [sq_nonneg x]
  constructor <;> nlinarith [Int.le_self_sq x, Int.le_self_sq (-x)]
private def rootEquiv (k n : ℕ) (hk : 0 < k) :
    roots k n ≃ ↥((Finset.Icc (-(n : ℤ)) n).filter fun x : ℤ => (k : ℤ) * x ^ 2 = n) where
  toFun x := ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (root_bound k n hk x.1 x.2), x.2⟩⟩
  invFun x := ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
private noncomputable instance rootsFintype (k n : ℕ) [NeZero k] : Fintype (roots k n) :=
  Fintype.ofEquiv _ (rootEquiv k n (Nat.pos_of_ne_zero (NeZero.ne k))).symm
private lemma theta_coeff_card (n : ℕ) :
    coeff n squareThetaSeries = (Fintype.card (roots 1 n) : ℤ) := by
  rw [Fintype.card_congr (rootEquiv 1 n (by decide)), Fintype.card_coe]
  simp [squareThetaSeries]
private lemma theta_euler :
    rescale (-1 : ℤ) squareThetaSeries * qEulerProduct 2 = qEulerProduct 1 ^ 2 := by
  rw [qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero]
  apply phiFiveCoreAnalog_five_pow_mul.theta_euler_product squareThetaSeries
  intro n
  rw [theta_coeff_card, ← Nat.card_eq_fintype_card]
  congr 1
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun x => by
    rw [← Int.natCast_inj, Nat.cast_pow, Int.natAbs_sq, Nat.cast_one, one_mul]
private lemma eight_of_mod_two (F : ℤ⟦X⟧)
    (h : map (Int.castRingHom (ZMod 2)) F = 0) :
    (8 : S) * map (Int.castRingHom (ZMod 16)) F = 0 := by
  ext n
  have hc : ((coeff n F : ℤ) : ZMod 2) = 0 := by
    simpa using congrArg (coeff n) h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  rw [coeff_ofNat_mul, coeff_map, hk]
  change (8 : ZMod 16) * ((2 * k : ℤ) : ZMod 16) = 0
  push_cast
  rw [← mul_assoc]
  norm_num
  rw [show (16 : ZMod 16) = 0 by decide, zero_mul]
private lemma eight_square (F : ℤ⟦X⟧) :
    (8 : S) * map (Int.castRingHom (ZMod 16)) (F ^ 2) =
      8 * map (Int.castRingHom (ZMod 16)) (expand 2 two_ne_zero F) := by
  apply sub_eq_zero.mp
  rw [← mul_sub, ← map_sub]
  apply eight_of_mod_two
  rw [map_sub, map_pow, map_expand]
  have h := FiniteField.PowerSeries.expand_card (map (Int.castRingHom (ZMod 2)) F)
  norm_num [ZMod.card] at h
  rw [h, sub_self]
private lemma series_inverse_theta :
    (rescale (-1 : ℤ) squareThetaSeries *
      expand 2 two_ne_zero (rescale (-1 : ℤ) squareThetaSeries)) ^ 3 *
        overcubicTripleSeries = 1 := by
  let P := rescale (-1 : ℤ) squareThetaSeries
  let Q := expand 2 two_ne_zero P
  let H := P * Q
  let D := qEulerProduct 1 ^ 6 * qEulerProduct 2 ^ 3
  have he1 : expand 2 two_ne_zero (qEulerProduct 1) = qEulerProduct 2 := by
    rw [qEulerProduct_eq_expand 2 two_ne_zero, qEulerProduct_one]
  have he2 : expand 2 two_ne_zero (qEulerProduct 2) = qEulerProduct 4 := by
    rw [qEulerProduct_eq_expand 2 two_ne_zero, qEulerProduct_eq_expand 4 (by decide)]
    exact (expand_mul 2 two_ne_zero 2 two_ne_zero (pentagonalSeries ℤ)).symm
  have hp : P * qEulerProduct 2 = qEulerProduct 1 ^ 2 := theta_euler
  have hq : Q * qEulerProduct 4 = qEulerProduct 2 ^ 2 := by
    simpa only [map_mul, map_pow, he1, he2] using
      congrArg (expand 2 two_ne_zero) theta_euler
  have hd : H ^ 3 * qEulerProduct 4 ^ 3 = D := by
    calc
      _ = P ^ 3 * (Q * qEulerProduct 4) ^ 3 := by dsimp [H]; ring
      _ = (P * qEulerProduct 2) ^ 3 * qEulerProduct 2 ^ 3 := by rw [hq]; ring
      _ = D := by rw [hp]; dsimp [D]; ring
  have hu : IsUnit D := by
    rw [isUnit_iff_constantCoeff]
    simp [D, constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 2)]
  apply hu.mul_left_cancel
  rw [mul_one]
  calc
    _ = H ^ 3 * (D * overcubicTripleSeries) := by ring
    _ = H ^ 3 * qEulerProduct 4 ^ 3 := by
      have hg := overcubicTripleCount_generatingFunction
      have hm : mk overcubicTripleCount = overcubicTripleSeries := by
        ext n
        simp [overcubicTripleCount]
      rw [hm] at hg
      rw [hg]
    _ = D := hd
private lemma inverse_pair (a b : S) :
    ((1 + 2 * a) * (1 + 2 * b)) ^ 3 *
      ((1 + 10 * a + 8 * a ^ 2) * (1 + 10 * b + 8 * b ^ 2)) = 1 := by
  calc
    _ = ((1 + 2 * a) ^ 3 * (1 + 10 * a + 8 * a ^ 2)) *
        ((1 + 2 * b) ^ 3 * (1 + 10 * b + 8 * b ^ 2)) := by ring
    _ = 1 := by rw [inverse_cube, inverse_cube, one_mul]
private lemma product_poly (a b : S) :
    (1 + 10 * a + 8 * a ^ 2) * (1 + 10 * b + 8 * b ^ 2) =
      (1 + 2 * a) * (1 + 2 * b) + 8 * a + 8 * b + 8 * a ^ 2 + 8 * b ^ 2 := by
  linear_combination (6 * a * b + 5 * a * b ^ 2 + 5 * a ^ 2 * b +
    4 * a ^ 2 * b ^ 2) * sixteen_zero
private lemma series_mod_sixteen_pre :
    map (Int.castRingHom (ZMod 16)) overcubicTripleSeries =
      map (Int.castRingHom (ZMod 16))
        (rescale (-1 : ℤ) squareThetaSeries *
          expand 2 two_ne_zero (rescale (-1 : ℤ) squareThetaSeries)) +
        8 * map (Int.castRingHom (ZMod 16)) (rescale (-1 : ℤ) halfTheta) +
        8 * map (Int.castRingHom (ZMod 16)) (expand 2 two_ne_zero (rescale (-1 : ℤ) halfTheta)) +
        8 * map (Int.castRingHom (ZMod 16)) (rescale (-1 : ℤ) halfTheta) ^ 2 +
        8 * map (Int.castRingHom (ZMod 16))
          (expand 2 two_ne_zero (rescale (-1 : ℤ) halfTheta)) ^ 2 := by
  let reduce := map (Int.castRingHom (ZMod 16))
  let T := rescale (-1 : ℤ) halfTheta
  let U := expand 2 two_ne_zero T
  let a := reduce T
  let b := reduce U
  let H := rescale (-1 : ℤ) squareThetaSeries *
    expand 2 two_ne_zero (rescale (-1 : ℤ) squareThetaSeries)
  have ht : reduce H = (1 + 2 * a) * (1 + 2 * b) := by
    simp only [H, theta_eq, map_mul, map_add, map_one, map_ofNat, map_expand,
      T, U, a, b, reduce]
  have hi : reduce H ^ 3 * reduce overcubicTripleSeries = 1 := by
    simpa only [map_mul, map_pow, map_one, H] using congrArg reduce series_inverse_theta
  have hu : IsUnit (reduce H ^ 3) := by
    apply IsUnit.pow
    apply IsUnit.map reduce
    exact (isUnit_squareThetaSeries.map (rescale (-1 : ℤ))).mul
      ((isUnit_squareThetaSeries.map (rescale (-1 : ℤ))).map (expand 2 two_ne_zero))
  have he : reduce overcubicTripleSeries = (1 + 10 * a + 8 * a ^ 2) *
      (1 + 10 * b + 8 * b ^ 2) := by
    apply hu.mul_left_cancel
    rw [hi, ht]
    exact (inverse_pair a b).symm
  have hr : (1 + 10 * a + 8 * a ^ 2) * (1 + 10 * b + 8 * b ^ 2) =
      reduce H + 8 * a + 8 * b + 8 * a ^ 2 + 8 * b ^ 2 := by
    rw [ht]
    exact product_poly a b
  exact he.trans hr
private lemma collect_eights (s a b c : S) :
    s + 8 * a + 8 * b + 8 * b + 8 * c = s + 8 * a + 8 * c := by
  linear_combination b * sixteen_zero
/-- **The overcubic triple series modulo sixteen.** Modulo $16$, the generating series of
overcubic partition triples equals $\theta(-q)\theta(-q^2)+8h(-q)+8h(-q^4)$, where $\theta$ is
`squareThetaSeries` and $h$ is `halfTheta`. -/
lemma series_mod_sixteen :
    map (Int.castRingHom (ZMod 16)) overcubicTripleSeries =
      map (Int.castRingHom (ZMod 16))
        (rescale (-1 : ℤ) squareThetaSeries *
          expand 2 two_ne_zero (rescale (-1 : ℤ) squareThetaSeries)) +
        8 * map (Int.castRingHom (ZMod 16)) (rescale (-1 : ℤ) halfTheta) +
        8 * map (Int.castRingHom (ZMod 16))
          (expand 4 (by decide) (rescale (-1 : ℤ) halfTheta)) := by
  rw [series_mod_sixteen_pre, ← map_pow, eight_square, ← map_pow, eight_square,
    ← expand_mul]
  exact collect_eights _ _ _ _

private lemma theta_two_coeff_card (n : ℕ) :
    coeff n (expand 2 two_ne_zero squareThetaSeries) = (Fintype.card (roots 2 n) : ℤ) := by
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [coeff_expand_mul, theta_coeff_card]
    congr 1
    apply Fintype.card_congr
    exact
      { toFun := fun x => ⟨x.1, by have h := x.2; change (1 : ℤ) * _ = _ at h; push_cast; nlinarith⟩
        invFun := fun x => ⟨x.1, by
          have h := x.2
          push_cast at h
          change (1 : ℤ) * _ = _
          nlinarith⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · rw [coeff_expand_of_not_dvd _ _ _ hn]
    have h : IsEmpty (roots 2 n) := ⟨fun x => hn (by
      have hd : (2 : ℤ) ∣ (n : ℤ) := ⟨x.1 ^ 2, x.2.symm⟩
      exact_mod_cast hd)⟩
    simp
/-- **Coefficients of $\theta(q)\theta(q^2)$.** For $n>0$, the coefficient of $q^n$ in
$\theta(q)\theta(q^2)$, with $\theta$ the square theta series, is twice the sum of
$\chi_{-2}(d)$ over the divisors $d$ of $n$ (`SumSquares.divChiNeg2Sum`). -/
lemma norm_coeff (n : ℕ) (hn : 0 < n) :
    coeff n (squareThetaSeries * expand 2 two_ne_zero squareThetaSeries) =
      2 * SumSquares.divChiNeg2Sum n := by
  let e : (Σ ij : ↥(Finset.antidiagonal n), roots 1 ij.1.1 × roots 2 ij.1.2) ≃
      {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 = (n : ℤ)} :=
    { toFun := fun ⟨ij, x, y⟩ => ⟨(x.1, y.1), by
        have hx := x.2
        have hy := y.2
        have hij := Finset.mem_antidiagonal.mp ij.2
        have hij' : (ij.1.1 : ℤ) + ij.1.2 = n := by exact_mod_cast hij
        change (1 : ℤ) * _ = _ at hx
        change (2 : ℤ) * _ = _ at hy
        linarith⟩
      invFun := fun p =>
        ⟨⟨(p.1.1.natAbs ^ 2, 2 * p.1.2.natAbs ^ 2), Finset.mem_antidiagonal.mpr (by
            have hx := Int.natAbs_sq p.1.1
            have hy := Int.natAbs_sq p.1.2
            have h := p.2
            exact_mod_cast (by nlinarith :
              (p.1.1.natAbs : ℤ) ^ 2 + 2 * (p.1.2.natAbs : ℤ) ^ 2 = n))⟩,
          ⟨p.1.1, by simp⟩, ⟨p.1.2, by simp⟩⟩
      left_inv := by
        rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩
        have hi : x.natAbs ^ 2 = i := by
          have h := Int.natAbs_sq x
          change (1 : ℤ) * x ^ 2 = i at hx
          exact_mod_cast (by nlinarith : (x.natAbs : ℤ) ^ 2 = i)
        have hj : 2 * y.natAbs ^ 2 = j := by
          have h := Int.natAbs_sq y
          change (2 : ℤ) * y ^ 2 = j at hy
          exact_mod_cast (by nlinarith : 2 * (y.natAbs : ℤ) ^ 2 = j)
        subst i
        subst j
        rfl
      right_inv := fun _ => rfl }
  rw [coeff_mul]
  simp_rw [theta_coeff_card, theta_two_coeff_card, ← Nat.cast_mul]
  rw [← Nat.cast_sum, ← Finset.sum_coe_sort]
  simp_rw [← Fintype.card_prod]
  rw [← Fintype.card_sigma, Fintype.card_congr e, SumSquares.x2_add_two_sq_count n hn]
  rfl
/-- **Support of the square theta series.** A nonzero coefficient of $q^n$ in
`squareThetaSeries` occurs only when $n$ is a perfect square. -/
lemma theta_support (n : ℕ) (h : coeff n squareThetaSeries ≠ 0) : IsSquare n := by
  rw [coeff_squareThetaSeries] at h
  by_cases hn : n = 0
  · subst n
    exact ⟨0, rfl⟩
  by_cases hs : n ∈ (Finset.Icc 1 n).image (fun m => m ^ 2)
  · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨m, pow_two m⟩
  · simp [hn, hs] at h

-- At an even index the square summand is divisible by four, fixing both signs.
private lemma signed_norm_coeff (n : ℕ) (hn : n % 2 = 0) :
    coeff n (rescale (-1 : ℤ) squareThetaSeries *
      expand 2 two_ne_zero (rescale (-1 : ℤ) squareThetaSeries)) =
      (-1) ^ (n / 2) * coeff n (squareThetaSeries * expand 2 two_ne_zero squareThetaSeries) := by
  rw [coeff_mul, coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  simp only [coeff_rescale, coeff_expand]
  by_cases hd : 2 ∣ j
  · simp only [ite_eq_left hd]
    by_cases hi : coeff i squareThetaSeries = 0
    · simp [hi]
    by_cases hj : coeff (j / 2) squareThetaSeries = 0
    · simp [hj]
    obtain ⟨x, hx⟩ := theta_support i hi
    have hsum := Finset.mem_antidiagonal.mp hij
    have hdiv : 2 * (j / 2) = j := Nat.mul_div_cancel' hd
    have hsx := Nat.sq_mod_eight x
    rw [pow_two] at hsx
    have hi4 : i % 4 = 0 ∨ i % 4 = 1 := by omega
    have he : Even i := Nat.even_iff.mpr (by omega)
    have hj2 : (j / 2) % 2 = (n / 2) % 2 := by omega
    rw [he.neg_one_pow, neg_one_pow_eq_pow_mod_two (j / 2), hj2,
      ← neg_one_pow_eq_pow_mod_two]
    ring
  · simp [hd]

private lemma count_mod_sixteen (n : ℕ) :
    overcubicTripleCount (4 * n + 2) ≡ -2 * SumSquares.divChiNeg2Sum (4 * n + 2) [ZMOD 16] := by
  have hns : ¬ IsSquare (4 * n + 2) := by
    rintro ⟨x, hx⟩
    have h := Nat.sq_mod_eight x
    rw [pow_two] at h
    omega
  have hd : ¬ 4 ∣ 4 * n + 2 := by omega
  have h := congrArg (coeff (4 * n + 2)) series_mod_sixteen
  simp only [coeff_map, map_add, coeff_ofNat_mul, coeff_expand_of_not_dvd _ _ _ hd,
    map_zero, mul_zero, add_zero, coeff_rescale, halfTheta, coeff_mk,
    ite_eq_right (by omega : 4 * n + 2 ≠ 0), ite_eq_right hns] at h
  have ho : Odd ((4 * n + 2) / 2) := ⟨n, by omega⟩
  rw [signed_norm_coeff _ (by omega), ho.neg_one_pow, neg_one_mul, norm_coeff _ (by omega)] at h
  apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
  simpa [overcubicTripleCount] using h
/-- **Overcubic triples at arguments $2\pmod4$.** If $N\equiv2\pmod4$, then the number of
overcubic partition triples of $N$ is congruent modulo $16$ to $-2$ times the sum of
$\chi_{-2}(d)$ over the divisors $d$ of $N$. -/
lemma count_arg (N : ℕ) (hN : N % 4 = 2) :
    overcubicTripleCount N ≡ -2 * SumSquares.divChiNeg2Sum N [ZMOD 16] := by
  have he : 4 * (N / 4) + 2 = N := by omega
  simpa only [he] using count_mod_sixteen (N / 4)
private lemma sum_negative (m : ℕ) (hm : Odd m) (hc : ZMod.χ₈' m = -1) :
    SumSquares.divChiNeg2Sum m = 0 := by
  have hp (d : ℕ) (hd : d ∈ m.divisors) :
      ZMod.χ₈' (m / d : ℕ) = -ZMod.χ₈' d := by
    have he : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hmul : ZMod.χ₈' d * ZMod.χ₈' (m / d : ℕ) = -1 := by
      calc
        _ = ZMod.χ₈' ((d * (m / d) : ℕ) : ZMod 8) := by rw [Nat.cast_mul, map_mul]
        _ = -1 := by rw [he, hc]
    rcases ZMod.χ₈'_nat_eq_one_or_neg_one_of_odd
      (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)) with h | h <;>
        rw [h] at hmul ⊢ <;> linarith
  have hs : (∑ d ∈ m.divisors, ZMod.χ₈' (m / d : ℕ)) =
      ∑ d ∈ m.divisors, ZMod.χ₈' d :=
    Nat.sum_div_divisors m (fun d : ℕ => ZMod.χ₈' (d : ZMod 8))
  rw [Finset.sum_congr rfl hp, Finset.sum_neg_distrib] at hs
  dsimp [SumSquares.divChiNeg2Sum]
  omega
private lemma sum_even (m : ℕ) (hm : Odd m) (hc : ZMod.χ₈' m = 1)
    (hs : ¬ IsSquare m) : Even (SumSquares.divChiNeg2Sum m) := by
  have h := MulChar.sum_divisors_emod_four_eq_card ZMod.χ₈'
    (fun d hd => ZMod.χ₈'_nat_eq_one_or_neg_one_of_odd
      (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd))) hc hs
  obtain ⟨k, hk⟩ := Nat.even_card_divisors_of_not_isSquare hs
  apply Int.even_iff.mpr
  dsimp [SumSquares.divChiNeg2Sum]
  rw [hk, Nat.cast_add] at h
  omega
private lemma count_three (e v : ℕ) (hv : Odd v) (h3 : ¬ 3 ∣ v) :
    overcubicTripleCount (2 * 3 ^ e * v) ≡
      -2 * ((e + 1 : ℕ) : ℤ) * SumSquares.divChiNeg2Sum v [ZMOD 8] := by
  have ho : Odd (3 ^ e * v) := (show Odd 3 from ⟨1, rfl⟩).pow.mul hv
  have hn : (2 * (3 ^ e * v)) % 4 = 2 := by
    obtain ⟨t, ht⟩ := ho
    omega
  have h := (count_arg _ hn).of_dvd (by decide : (8 : ℤ) ∣ 16)
  rw [SumSquares.divChiNeg2Sum_two_mul_of_odd ho,
    SumSquares.divChiNeg2Sum_mul_of_coprime
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left e),
    SumSquares.divChiNeg2Sum_prime_pow_split Nat.prime_three (Or.inr (by decide))] at h
  simpa only [mul_assoc] using h
private lemma count_three_zero (e v : ℕ) (he : Odd e) (hv : Odd v) (h3 : ¬ 3 ∣ v)
    (hc : ZMod.χ₈' v = 1) (hs : ¬ IsSquare v) :
    overcubicTripleCount (2 * 3 ^ e * v) ≡ 0 [ZMOD 8] := by
  apply (count_three e v hv h3).trans
  obtain ⟨t, ht⟩ := he
  obtain ⟨k, hk⟩ := sum_even v hv hc hs
  rw [ht, hk, Int.modEq_iff_dvd]
  refine ⟨((t : ℤ) + 1) * k, ?_⟩
  push_cast
  ring

/-- **Congruences for overcubic partition triples at arguments congruent to 2 modulo 4.** Let
$\mathrm{bt}(n)$ be the number of overcubic partition triples of $n$. For all natural numbers $n$
and $\alpha$, both $\mathrm{bt}(16n+14)$ and $\mathrm{bt}(16n+10)$ are divisible by $16$; each of
$\mathrm{bt}(144n+66)$, $\mathrm{bt}(144n+114)$, $\mathrm{bt}(1296n+594)$, $\mathrm{bt}(1296n+1026)$
and $\mathrm{bt}(16 \cdot 9^{\alpha+3} n + 66 \cdot 9^{\alpha+2})$ is divisible by $8$; and
$\mathrm{bt}(432n+306) \equiv \mathrm{bt}(48n+34) \pmod 8$.

The paper's congruence (16), $\mathrm{bt}(432n+18) \equiv \mathrm{bt}(48n+2) \pmod 8$, is omitted:
it fails at $n = 0$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 4,
eqs. (9)-(15) and (17) (`integers-2024-A80-thm-4`). -/
public theorem overcubicTripleCount_congruences_two_mod_four_args (n α : ℕ) :
    overcubicTripleCount (16 * n + 14) ≡ 0 [ZMOD 16] ∧
      overcubicTripleCount (16 * n + 10) ≡ 0 [ZMOD 16] ∧
      overcubicTripleCount (144 * n + 66) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (144 * n + 114) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (1296 * n + 594) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (1296 * n + 1026) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (16 * 9 ^ (α + 3) * n + 66 * 9 ^ (α + 2)) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (432 * n + 306) ≡ overcubicTripleCount (48 * n + 34) [ZMOD 8]
    := by
  have hv11 : Odd (24 * n + 11) := ⟨12 * n + 5, by ring⟩
  have hv19 : Odd (24 * n + 19) := ⟨12 * n + 9, by ring⟩
  have h311 : ¬ 3 ∣ 24 * n + 11 := by omega
  have h319 : ¬ 3 ∣ 24 * n + 19 := by omega
  have hc11 : ZMod.χ₈' (24 * n + 11 : ℕ) = 1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight]
    have h2 : (24 * n + 11) % 2 ≠ 0 := by omega
    have h8 : (24 * n + 11) % 8 = 3 := by omega
    simp [h2, h8]
  have hc19 : ZMod.χ₈' (24 * n + 19 : ℕ) = 1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight]
    have h2 : (24 * n + 19) % 2 ≠ 0 := by omega
    have h8 : (24 * n + 19) % 8 = 3 := by omega
    simp [h2, h8]
  have hs11 : ¬ IsSquare (24 * n + 11) :=
    Nat.not_isSquare_of_mod_eight_eq_three (by omega)
  have hs19 : ¬ IsSquare (24 * n + 19) :=
    Nat.not_isSquare_of_mod_eight_eq_three (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hv : Odd (8 * n + 7) := ⟨4 * n + 3, by ring⟩
    have hc : ZMod.χ₈' (8 * n + 7 : ℕ) = -1 := by
      rw [ZMod.χ₈'_nat_eq_if_mod_eight]
      have h2 : (8 * n + 7) % 2 ≠ 0 := by omega
      have h8 : (8 * n + 7) % 8 = 7 := by omega
      simp [h2, h8]
    have hs : SumSquares.divChiNeg2Sum (16 * n + 14) = 0 := by
      rw [show 16 * n + 14 = 2 * (8 * n + 7) by ring,
        SumSquares.divChiNeg2Sum_two_mul_of_odd hv, sum_negative _ hv hc]
    simpa only [hs, mul_zero] using count_arg (16 * n + 14) (by omega)
  · have hv : Odd (8 * n + 5) := ⟨4 * n + 2, by ring⟩
    have hc : ZMod.χ₈' (8 * n + 5 : ℕ) = -1 := by
      rw [ZMod.χ₈'_nat_eq_if_mod_eight]
      have h2 : (8 * n + 5) % 2 ≠ 0 := by omega
      have h8 : (8 * n + 5) % 8 = 5 := by omega
      simp [h2, h8]
    have hs : SumSquares.divChiNeg2Sum (16 * n + 10) = 0 := by
      rw [show 16 * n + 10 = 2 * (8 * n + 5) by ring,
        SumSquares.divChiNeg2Sum_two_mul_of_odd hv, sum_negative _ hv hc]
    simpa only [hs, mul_zero] using count_arg (16 * n + 10) (by omega)
  · convert count_three_zero 1 _ ⟨0, rfl⟩ hv11 h311 hc11 hs11 using 2; norm_num; ring
  · convert count_three_zero 1 _ ⟨0, rfl⟩ hv19 h319 hc19 hs19 using 2; norm_num; ring
  · convert count_three_zero 3 _ ⟨1, rfl⟩ hv11 h311 hc11 hs11 using 2; norm_num; ring
  · convert count_three_zero 3 _ ⟨1, rfl⟩ hv19 h319 hc19 hs19 using 2; norm_num; ring
  · have he : 16 * 9 ^ (α + 3) * n + 66 * 9 ^ (α + 2) =
        2 * 3 ^ (2 * (α + 2) + 1) * (24 * n + 11) := by
      rw [show α + 3 = (α + 2) + 1 by omega, pow_succ,
        show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul, pow_succ]
      ring
    rw [he]
    exact count_three_zero _ _ ⟨α + 2, by ring⟩ hv11 h311 hc11 hs11
  · have hv : Odd (24 * n + 17) := ⟨12 * n + 8, by ring⟩
    have h3 : ¬ 3 ∣ 24 * n + 17 := by omega
    have hc : ZMod.χ₈' (24 * n + 17 : ℕ) = 1 := by
      rw [ZMod.χ₈'_nat_eq_if_mod_eight]
      have h2 : (24 * n + 17) % 2 ≠ 0 := by omega
      have h8 : (24 * n + 17) % 8 = 1 := by omega
      simp [h2, h8]
    have hs : ¬ IsSquare (24 * n + 17) := by
      rintro ⟨x, hx⟩
      have h : (x * x) % 3 = 2 := by omega
      have hx3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hx3 with hx3 | hx3 | hx3 <;>
        rw [Nat.mul_mod, hx3] at h <;> norm_num at h
    obtain ⟨k, hk⟩ := sum_even _ hv hc hs
    have hbig : overcubicTripleCount (432 * n + 306) ≡
        -6 * SumSquares.divChiNeg2Sum (24 * n + 17) [ZMOD 8] := by
      convert count_three 2 _ hv h3 using 2
      · norm_num
        ring
      · norm_num
    have hsmall : overcubicTripleCount (48 * n + 34) ≡
        -2 * SumSquares.divChiNeg2Sum (24 * n + 17) [ZMOD 8] := by
      convert count_three 0 _ hv h3 using 2
      · norm_num
        ring
      · norm_num
    apply hbig.trans
    apply Int.ModEq.trans _ hsmall.symm
    rw [hk, Int.modEq_iff_dvd]
    exact ⟨k, by ring⟩

local notation "𝔣" => qEulerProduct

/-- **Overcubic partition triples of $576n+24$ modulo 8.** Let $\mathrm{bt}(n)$ be the number of
overcubic partition triples of $n$, and let $f_1 = \prod_{m \ge 1} (1 - q^m)$. For every natural
number $n$, $\mathrm{bt}(576n+24) \equiv 4 c_n \pmod 8$, where $c_n$ is the coefficient of $q^n$
in $f_1$; that is, $\sum_{n \ge 0} \mathrm{bt}(576n+24) q^n \equiv 4 f_1 \pmod 8$.

This is the $\alpha = 0$ case of the paper's statement.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 6,
eq. (25), case `α = 0` (`integers-2024-A80-thm-6`). -/
public theorem overcubicTripleCount_fiveHundredSeventySix_mul_add_twentyFour (n : ℕ) :
    overcubicTripleCount (576 * n + 24) ≡ 4 * coeff n (𝔣 1) [ZMOD 8] := by
  -- At positive multiples of four the sign is positive and both correction terms vanish mod 8.
  have count (k : ℕ) (hk : 0 < k) (h4 : 4 ∣ k) :
      overcubicTripleCount k ≡ 2 * SumSquares.divChiNeg2Sum k [ZMOD 8] := by
    have h := congrArg (coeff k) series_mod_sixteen
    simp only [coeff_map, map_add, coeff_ofNat_mul, Int.coe_castRingHom] at h
    have he : Even (k / 2) := Nat.even_iff.mpr (by omega)
    rw [signed_norm_coeff _ (by omega), he.neg_one_pow, one_mul, norm_coeff k hk] at h
    apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
    simpa only [map_add, map_mul, map_intCast, map_ofNat, show (8 : ZMod 8) = 0 by decide,
      zero_mul, add_zero, overcubicTripleCount] using
      congrArg (ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8)) h
  let m := 192 * n + 8
  have hm : 0 < m := by unfold m; omega
  have h4 : 4 ∣ m := by unfold m; omega
  have hc : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr (by unfold m; omega)
  have h3 : SumSquares.divChiNeg2Sum 3 = 2 := by
    simpa using SumSquares.divChiNeg2Sum_prime_pow_split (e := 1) Nat.prime_three
      (Or.inr (by decide))
  rw [show 576 * n + 24 = 3 * m by unfold m; ring]
  apply (count (3 * m) (by omega) (dvd_mul_of_dvd_right h4 3)).trans
  rw [SumSquares.divChiNeg2Sum_mul_of_coprime hc, h3]
  apply ((count m hm h4).symm.mul_left 2).trans
  simpa only [← mul_assoc, show (2 : ℤ) * 2 = 4 by decide, show (2 : ℤ) * 4 = 8 by decide] using
    (overcubicTripleCount_oneHundredNinetyTwo_mul_add_eight n).mul_left' (c := 2)

end
end MetaMathlibExt
