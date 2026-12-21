/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriples
-- The reduction to the signed theta product and its norm coefficients are private there.
import all MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesTwoModFourArgs

/-! # Overcubic partition triples on progressions congruent to eight modulo sixteen

The progressions are those of [Nayaka, Dharmendra and Kumar, Theorem 8, p. 4](https://math.colgate.edu/~integers/y80/y80.pdf#page=4).
Here we transfer the known congruences at indices twice an odd number to indices eight times
that number. The signed theta product counts representations by $x^2+2y^2$: when the index
is divisible by four both coordinates are even and the signs are positive. The character
divisor sum does not see the power of two.
-/

open PowerSeries

namespace MetaMathlibExt
namespace OvercubicEight

private lemma unsigned (m : ℕ) :
    coeff (4 * m) (rescale (-1 : ℤ) squareThetaSeries *
      expand 2 two_ne_zero (rescale (-1 : ℤ) squareThetaSeries)) =
      coeff (4 * m) (squareThetaSeries * expand 2 two_ne_zero squareThetaSeries) := by
  rw [coeff_mul, coeff_mul]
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
    obtain ⟨y, hy⟩ := theta_support (j / 2) hj
    have hsum := Finset.mem_antidiagonal.mp hij
    have hx8 := Nat.sq_mod_eight x; have hy8 := Nat.sq_mod_eight y
    rw [pow_two] at hx8 hy8
    have hdiv := Nat.mul_div_cancel' hd
    have hi' : Even i := Nat.even_iff.mpr (by omega)
    have hj' : Even (j / 2) := Nat.even_iff.mpr (by omega)
    simp only [hi'.neg_one_pow, hj'.neg_one_pow, one_mul]
  · simp [hd]

private lemma count_four (m : ℕ) (hm : 0 < m) :
    overcubicTripleCount (4 * m) ≡ 2 * SumSquares.divChiNeg2Sum (4 * m) +
      8 * coeff (4 * m) (rescale (-1 : ℤ) halfTheta) + 8 * coeff m (rescale (-1 : ℤ) halfTheta)
      [ZMOD 16] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  have h := congrArg (coeff (4 * m)) series_mod_sixteen
  simpa only [overcubicTripleCount, map_add, coeff_ofNat_mul, coeff_map, coeff_expand_mul,
    Int.coe_castRingHom, unsigned, norm_coeff _ (by omega : 0 < 4 * m), Int.cast_add,
    Int.cast_mul, Int.cast_ofNat] using h

private lemma transfer (v : ℕ) (hv : Odd v) :
    overcubicTripleCount (8 * v) ≡ -overcubicTripleCount (2 * v) [ZMOD 8] := by
  obtain ⟨t, ht⟩ := hv
  have h₁ : overcubicTripleCount (4 * (2 * v)) ≡ 2 * SumSquares.divChiNeg2Sum (4 * (2 * v))
      [ZMOD 8] := ((count_four (2 * v) (by omega)).of_dvd (by decide : (8 : ℤ) ∣ 16)).trans
        (by rw [Int.ModEq]; omega)
  have h₂ := (count_arg (2 * v) (by omega)).of_dvd (by decide : (8 : ℤ) ∣ 16)
  rw [SumSquares.divChiNeg2Sum_two_mul_of_odd ⟨t, ht⟩] at h₂
  rw [← mul_assoc, show 4 * 2 = 8 by decide] at h₁
  have hc : (2 ^ 3).Coprime v := (Nat.coprime_two_left.mpr ⟨t, ht⟩).pow_left 3
  have hχ : SumSquares.divChiNeg2Sum (8 * v) = SumSquares.divChiNeg2Sum v := by
    rw [show 8 = 2 ^ 3 by decide, SumSquares.divChiNeg2Sum_mul_of_coprime hc,
      SumSquares.divChiNeg2Sum_prime_pow_two, one_mul]
  rw [hχ] at h₁
  exact h₁.trans (by simpa using h₂.neg.symm)

end OvercubicEight

/-- **Congruences for overcubic partition triples at arguments congruent to 8 modulo 16.** Let
$\mathrm{bt}(n)$ be the number of overcubic partition triples of $n$. For all natural numbers $n$
and $\alpha$, each of $\mathrm{bt}(64n+40)$, $\mathrm{bt}(576n+264)$, $\mathrm{bt}(576n+456)$ and
$\mathrm{bt}(64 \cdot 9^{\alpha+2} n + 264 \cdot 9^{\alpha+1})$ is divisible by $8$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 8,
eqs. (27)-(30) (`integers-2024-A80-thm-8`). -/
public theorem overcubicTripleCount_congruences_eight_mod_sixteen_args (n α : ℕ) :
    overcubicTripleCount (64 * n + 40) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (576 * n + 264) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (576 * n + 456) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (64 * 9 ^ (α + 2) * n + 264 * 9 ^ (α + 1)) ≡ 0 [ZMOD 8] := by
  have lift (v : ℕ) (hv : Odd v) (h : overcubicTripleCount (2 * v) ≡ 0 [ZMOD 8]) :
      overcubicTripleCount (8 * v) ≡ 0 [ZMOD 8] :=
    (OvercubicEight.transfer v hv).trans (by simpa using h.neg)
  obtain ⟨_, h₅, h₃₃, h₅₇, h₅₉₄, _, _, _⟩ :=
    overcubicTripleCount_congruences_two_mod_four_args n 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 64 * n + 40 = 8 * (8 * n + 5) by ring]
    apply lift _ ⟨4 * n + 2, by ring⟩
    simpa only [show 2 * (8 * n + 5) = 16 * n + 10 by ring] using
      h₅.of_dvd (by decide : (8 : ℤ) ∣ 16)
  · rw [show 576 * n + 264 = 8 * (72 * n + 33) by ring]
    apply lift _ ⟨36 * n + 16, by ring⟩
    simpa only [show 2 * (72 * n + 33) = 144 * n + 66 by ring] using h₃₃
  · rw [show 576 * n + 456 = 8 * (72 * n + 57) by ring]
    apply lift _ ⟨36 * n + 28, by ring⟩
    simpa only [show 2 * (72 * n + 57) = 144 * n + 114 by ring] using h₅₇
  · rw [show 64 * 9 ^ (α + 2) * n + 264 * 9 ^ (α + 1) =
        8 * (9 ^ (α + 1) * (72 * n + 33)) by rw [pow_succ 9 (α + 1)]; ring]
    have hv : Odd (72 * n + 33) := ⟨36 * n + 16, by ring⟩
    apply lift _ ((show Odd 9 by decide).pow.mul hv)
    cases α with
    | zero => simpa only [show 2 * (9 ^ (0 + 1) * (72 * n + 33)) = 1296 * n + 594 by ring]
        using h₅₉₄
    | succ k =>
      obtain ⟨_, _, _, _, _, _, h, _⟩ := overcubicTripleCount_congruences_two_mod_four_args n k
      convert h using 2
      rw [pow_succ 9 (k + 2)]; ring

end MetaMathlibExt
