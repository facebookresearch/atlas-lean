/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriples
import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesFourMulArgs
import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesTwoModFourArgs
import MathlibExt.NumberTheory.SquareModEight

/-! # Five congruences for overcubic partition triples at odd indices

[Nayaka, Dharmendra and Kumar, Theorem 1, p. 3](https://math.colgate.edu/~integers/y80/y80.pdf#page=3)
states the five progressions. We use the signed theta denominator on the residue seven modulo
eight, and compare the norm divisor sums at an odd index and at twice that index for the others.
-/

namespace MetaMathlibExt
namespace OvercubicOdd

open PowerSeries
open scoped Pointwise

private noncomputable abbrev A := squareSeries
private noncomputable abbrev B := expand 2 two_ne_zero A
private noncomputable def inverseCube {R : Type*} [CommRing R] (a : R) :=
  1 - 6 * a + 24 * a ^ 2 + 16 * a ^ 3 + 16 * a ^ 4

private lemma inverse_spec {R : Type*} [CommRing R] (z : (32 : R) = 0) (a : R) :
    (1 + 2 * a) ^ 3 * inverseCube a = 1 := by
  unfold inverseCube
  linear_combination (3 * a ^ 3 + 11 * a ^ 4 + 15 * a ^ 5 + 10 * a ^ 6 + 4 * a ^ 7) * z

-- Keep the terms of the product whose coefficients survive modulo 32.
private lemma collect_terms {R : Type*} [CommRing R] (z : (32 : R) = 0) (a b : R) :
    inverseCube a * inverseCube b = inverseCube b - 6 * a + 24 * a ^ 2 + 16 * a ^ 3 +
      16 * a ^ 4 + 4 * (a * b) + 16 * (a ^ 2 * b) + 16 * (a * b ^ 2) := by
  unfold inverseCube
  linear_combination a * b * (1 - 5 * b - 3 * b ^ 2 - 3 * b ^ 3 +
    a * (-5 + 18 * b + 12 * b ^ 2 + 12 * b ^ 3) +
    (a ^ 2 + a ^ 3) * (-3 + 12 * b + 8 * b ^ 2 + 8 * b ^ 3)) * z

private lemma reduced (n : ℕ) : overcubicTripleCount n ≡ coeff n (inverseCube B - 6 * A +
    24 * A ^ 2 + 16 * A ^ 3 + 16 * A ^ 4 + 4 * (A * B) + 16 * (A ^ 2 * B) +
    16 * (A * B ^ 2)) [ZMOD 32] := by
  let red := PowerSeries.map (Int.castRingHom (ZMod 32))
  have z : (32 : (ZMod 32)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 32)) (by decide : (32 : ZMod 32) = 0)
  have den := congrArg red theta_denominator
  change red (((1 + 2 * A) ^ 3 * (1 + 2 * B) ^ 3) * overcubicTripleSeries) = red 1 at den
  simp only [map_mul, map_pow, map_add, map_one, map_ofNat] at den
  have inv : (1 + 2 * red A) ^ 3 * (1 + 2 * red B) ^ 3 *
      (inverseCube (red A) * inverseCube (red B)) = 1 := by
    rw [mul_mul_mul_comm, inverse_spec z, inverse_spec z, one_mul]
  have eq := left_inv_eq_right_inv ((mul_comm ..).trans den) inv
  rw [collect_terms z] at eq
  apply (ZMod.intCast_eq_intCast_iff _ _ 32).mp
  have h := congrArg (coeff n) eq
  simpa only [inverseCube, red, ← map_pow, ← map_mul, ← map_add, ← map_sub, ← map_ofNat red,
    ← map_one red, coeff_map, Int.coe_castRingHom, overcubicTripleCount] using h

private def Supported (s : Finset (ZMod 8)) (f : ℤ⟦X⟧) :=
  ∀ n : ℕ, coeff n f ≠ 0 → (n : ZMod 8) ∈ s

private lemma Supported.mul {s t : Finset (ZMod 8)} {f g : ℤ⟦X⟧}
    (hf : Supported s f) (hg : Supported t g) : Supported (s + t) (f * g) := by
  intro n h
  rw [coeff_mul] at h
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hi, hj⟩ := mul_ne_zero_iff.mp hne
  have he : i + j = n := Finset.mem_antidiagonal.mp hij
  exact Finset.mem_add.mpr ⟨_, hf i hi, _, hg j hj, by rw [← Nat.cast_add, he]⟩

private abbrev squares : Finset (ZMod 8) := {0, 1, 4}
private abbrev doubles : Finset (ZMod 8) := {0, 2}

private lemma support_a : Supported squares A := by
  intro n hn
  obtain ⟨m, _, rfl⟩ := square_support n hn
  rw [Nat.cast_pow]; exact (by decide : ∀ a : ZMod 8, a ^ 2 ∈ squares) _

private lemma support_b : Supported doubles B := by
  intro n hn
  obtain ⟨m, _, rfl⟩ := expanded_square_support 2 n two_ne_zero hn
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact (by decide : ∀ a : ZMod 8, 2 * a ^ 2 ∈ doubles) _

private lemma seven (k : ℕ) : overcubicTripleCount (8 * k + 7) ≡ 0 [ZMOD 32] := by
  let n := 8 * k + 7
  have hn : ¬ 2 ∣ n := by dsimp [n]; omega
  have vanish {s : Finset (ZMod 8)} {f : ℤ⟦X⟧} (hf : Supported s f) (hs : 7 ∉ s) :
      coeff n f = 0 := by
    by_contra h
    apply hs
    simpa [n, show (8 : ZMod 8) = 0 by decide] using hf n h
  have hpoly : inverseCube B = expand 2 two_ne_zero (inverseCube A) := by
    simp only [B, inverseCube, map_add, map_sub, map_one, map_mul, map_pow, map_ofNat]
  have h₀ := coeff_expand_of_not_dvd 2 two_ne_zero (inverseCube A) hn
  have h₂ : coeff n (A ^ 2) = 0 := by rw [sq]; exact vanish (support_a.mul support_a) (by decide)
  have h₃ : coeff n (A ^ 3) = 0 := by
    rw [pow_succ, sq]; exact vanish ((support_a.mul support_a).mul support_a) (by decide)
  have h₄ : coeff n (A * B ^ 2) = 0 := by
    rw [sq]; exact vanish (support_a.mul (support_b.mul support_b)) (by decide)
  have hsq : ∃ c : ℤ, coeff n (A ^ 4) = 2 * c := by
    rw [show 4 = 2 * 2 by decide, pow_mul]
    exact square_coefficient_even _ n (coeff_expand_of_not_dvd _ _ _ hn)
  have hmix : (2 : ℤ) ∣ coeff n (A ^ 2 * B) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    let red := PowerSeries.map (Int.castRingHom (ZMod 2))
    suffices h : coeff n (red (A ^ 2 * B)) = 0 by
      simpa only [red, coeff_map, Int.coe_castRingHom] using h
    rw [map_mul, map_pow]
    have frob : red A ^ 2 = expand 2 two_ne_zero (red A) := square_frobenius _
    rw [frob, show red B = expand 2 two_ne_zero (red A) from map_expand .., ← map_mul,
      coeff_expand_of_not_dvd _ _ _ hn]
  obtain ⟨c, hc⟩ := hsq
  obtain ⟨d, hd⟩ := hmix
  apply (reduced n).trans
  simp only [map_add, map_sub, coeff_ofNat_mul, hpoly, h₀, vanish support_a (by decide), h₂, h₃,
    hc, vanish (support_a.mul support_b) (by decide), hd, h₄]
  rw [Int.ModEq]; omega

-- For n = 1 mod 4 every contributing x²+2y² has x odd and y even, so the sign is −1.
private lemma signed_one (n : ℕ) (hn : n % 4 = 1) :
    coeff n (rescale (-1 : ℤ) squareThetaSeries *
      expand 2 two_ne_zero (rescale (-1 : ℤ) squareThetaSeries)) =
      -coeff n (squareThetaSeries * expand 2 two_ne_zero squareThetaSeries) := by
  rw [coeff_mul, coeff_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  simp only [coeff_rescale, coeff_expand]
  by_cases hd : 2 ∣ j
  · simp only [ite_eq_left hd]
    by_cases hi : coeff i squareThetaSeries = 0
    · simp [hi]
    obtain ⟨x, hx⟩ := theta_support i hi
    have hsum := Finset.mem_antidiagonal.mp hij
    have hdiv := Nat.mul_div_cancel' hd
    have hs := Nat.sq_mod_eight x
    rw [pow_two] at hs
    have ho : Odd i := Nat.odd_iff.mpr (by omega)
    have he : Even (j / 2) := Nat.even_iff.mpr (by omega)
    rw [ho.neg_one_pow, he.neg_one_pow]; ring
  · simp [hd]

private lemma double_index (n : ℕ) (hn : n % 4 = 1) :
    overcubicTripleCount n ≡ overcubicTripleCount (2 * n) [ZMOD 8] := by
  let a := coeff n (rescale (-1 : ℤ) halfTheta)
  let b := coeff n (expand 4 (by decide) (rescale (-1 : ℤ) halfTheta))
  have h : overcubicTripleCount n ≡ -(2 * SumSquares.divChiNeg2Sum n) + 8 * a + 8 * b
      [ZMOD 16] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    have hc := congrArg (coeff n) series_mod_sixteen
    simpa only [overcubicTripleCount, a, b, map_add, coeff_ofNat_mul, coeff_map,
      Int.coe_castRingHom, signed_one n hn, norm_coeff n (by omega), Int.cast_add,
      Int.cast_neg, Int.cast_mul, Int.cast_ofNat] using hc
  have h₂ := (count_arg (2 * n) (by omega)).of_dvd (by decide : (8 : ℤ) ∣ 16)
  rw [SumSquares.divChiNeg2Sum_two_mul_of_odd (Nat.odd_iff.mpr (by omega))] at h₂
  apply ((h.of_dvd (by decide : (8 : ℤ) ∣ 16)).trans ?_).trans h₂.symm
  rw [Int.ModEq]; omega

end OvercubicOdd

/-- **Congruences for overcubic partition triples at odd arguments.** Let $\mathrm{bt}(n)$ be the
number of overcubic partition triples of $n$. For all natural numbers $n$ and $\alpha$,
$\mathrm{bt}(8n+7)$ is divisible by $32$, and each of $\mathrm{bt}(8n+5)$, $\mathrm{bt}(72n+33)$,
$\mathrm{bt}(72n+57)$ and $\mathrm{bt}(8 \cdot 9^{\alpha+2} n + 33 \cdot 9^{\alpha+1})$ is divisible
by $8$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 1,
eqs. (2)-(6) (`integers-2024-A80-thm-1`). -/
public theorem overcubicTripleCount_congruences_odd_args (n α : ℕ) :
    overcubicTripleCount (8 * n + 7) ≡ 0 [ZMOD 32] ∧
      overcubicTripleCount (8 * n + 5) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (72 * n + 33) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (72 * n + 57) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (8 * 9 ^ (α + 2) * n + 33 * 9 ^ (α + 1)) ≡ 0 [ZMOD 8] := by
  obtain ⟨_, h₅, h₃₃, h₅₇, h₅₉₄, _, _, _⟩ :=
    overcubicTripleCount_congruences_two_mod_four_args n 0
  refine ⟨OvercubicOdd.seven n, ?_, ?_, ?_, ?_⟩
  · apply (OvercubicOdd.double_index _ (by omega)).trans
    simpa only [show 2 * (8 * n + 5) = 16 * n + 10 by ring] using
      h₅.of_dvd (by decide : (8 : ℤ) ∣ 16)
  · apply (OvercubicOdd.double_index _ (by omega)).trans
    simpa only [show 2 * (72 * n + 33) = 144 * n + 66 by ring] using h₃₃
  · apply (OvercubicOdd.double_index _ (by omega)).trans
    simpa only [show 2 * (72 * n + 57) = 144 * n + 114 by ring] using h₅₇
  · rw [show 8 * 9 ^ (α + 2) * n + 33 * 9 ^ (α + 1) = 9 ^ (α + 1) * (72 * n + 33) by
      rw [pow_succ 9 (α + 1)]; ring]
    have hp : 9 ^ (α + 1) ≡ 1 [MOD 4] := by simpa using (by decide : 9 ≡ 1 [MOD 4]).pow (α + 1)
    have hv : 72 * n + 33 ≡ 1 [MOD 4] := by rw [Nat.ModEq]; omega
    apply (OvercubicOdd.double_index _ (by simpa [Nat.ModEq] using hp.mul hv)).trans
    cases α with
    | zero => simpa only [show 2 * (9 ^ (0 + 1) * (72 * n + 33)) = 1296 * n + 594 by ring]
        using h₅₉₄
    | succ k =>
      obtain ⟨_, _, _, _, _, _, h, _⟩ := overcubicTripleCount_congruences_two_mod_four_args n k
      convert h using 2
      rw [pow_succ 9 (k + 2)]; ring

end MetaMathlibExt
