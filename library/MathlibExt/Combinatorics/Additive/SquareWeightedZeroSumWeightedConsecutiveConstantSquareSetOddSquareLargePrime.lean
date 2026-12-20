/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddSquareLowerBound
import MathlibExt.NumberTheory.UnitSquareThreeSumset

/-!
# Square-weighted consecutive constant for odd squares

For an odd square `n ≥ 2` divisible by `p⁴` for a prime `p ≥ 7`, the consecutive
constant with nonzero square weights is five, and its defining set is nonempty.
A five-term block modulo the exact prime-power component is lifted to `n`; the
odd-square Davenport lower bound proves minimality.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Corollary 35.
-/

namespace MetaMathlibExt

private theorem squareWeightedBlock_five_primePower (p r : ℕ) (hp : p.Prime)
    (h7 : 7 ≤ p) (hr : 4 ≤ r) (hrEven : Even r) (S : Fin 5 → ZMod (p ^ r)) :
    HasConsecutiveWeightedZeroSumSubseq (squareSet (p ^ r)) S := by
  classical
  have : Nontrivial (ZMod (p ^ r)) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp.one_lt (by omega)).ne'
  have hpSq : (p : ZMod (p ^ r)) ^ 2 ≠ 0 := by
    rw [← Nat.cast_pow, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _)
      (Nat.pow_lt_pow_right hp.one_lt (by omega))
  by_cases hzero : ∃ i, p ^ 2 ∣ (S i).val
  · obtain ⟨i, hi⟩ := hzero
    obtain ⟨j, hj⟩ := hrEven
    let c : ZMod (p ^ r) := (p ^ (r - 2) : ℕ)
    have hc : c ∈ squareSet (p ^ r) := by
      refine ⟨?_, (p : ZMod (p ^ r)) ^ (j - 1), ?_⟩
      · change ((p ^ (r - 2) : ℕ) : ZMod (p ^ r)) ≠ 0
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _)
          (Nat.pow_lt_pow_right hp.one_lt (by omega))
      · dsimp only [c]
        rw [← pow_mul, ← Nat.cast_pow]
        congr 2
        omega
    have hsum : c * S i = 0 := by
      let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
      rw [← ZMod.natCast_zmod_val (S i), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have hmul := Nat.mul_dvd_mul_left (p ^ (r - 2)) hi
      simpa only [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)] using hmul
    exact hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      ⟨i, i, le_rfl, fun _ => c, fun _ _ => hc, by simpa using hsum⟩
  have hzero' (i : Fin 5) : ¬ p ^ 2 ∣ (S i).val := fun hi => hzero ⟨i, hi⟩
  have hfull : HasWeightedZeroSum (squareSet (p ^ r)) S := by
    by_cases hunit : 3 ≤ (Finset.univ.filter fun i => IsUnit (S i)).card
    · obtain ⟨w, hw, hsum⟩ := unit_square_weighted_zero_sum_prime_power p r 5 hp h7 S hunit
      refine ⟨w, fun i => ?_, hsum⟩
      obtain ⟨u, hu, he⟩ := hw i
      exact ⟨he ▸ (hu.pow 2).ne_zero, u, he.symm⟩
    have hdiv (i : Fin 5) (hi : ¬ IsUnit (S i)) : p ∣ (S i).val := by
      let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
      by_contra h
      apply hi
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega : 0 < r)).mpr h
    let T (i : Fin 5) : ZMod (p ^ r) :=
      if IsUnit (S i) then (p : ZMod (p ^ r)) * S i else ((S i).val / p : ℕ)
    have hT (i : Fin 5) (hi : ¬ IsUnit (S i)) : IsUnit (T i) := by
      dsimp only [T]
      rw [ite_eq_right hi]
      apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega : 0 < r)).mpr
      intro hd
      apply hzero' i
      simpa only [pow_two, Nat.mul_div_cancel' (hdiv i hi)] using
        Nat.mul_dvd_mul_left p hd
    have hcard : 3 ≤ (Finset.univ.filter fun i => IsUnit (T i)).card := by
      have hcount := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (fun i => IsUnit (S i))
      have hsub : (Finset.univ.filter fun i => ¬ IsUnit (S i)) ⊆
          Finset.univ.filter fun i => IsUnit (T i) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT i (Finset.mem_filter.mp hi).2⟩
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hcount
      omega
    obtain ⟨w, hw, hsum⟩ := unit_square_weighted_zero_sum_prime_power p r 5 hp h7 T hcard
    let a (i : Fin 5) : ZMod (p ^ r) :=
      if IsUnit (S i) then (p : ZMod (p ^ r)) ^ 2 * w i else w i
    have ha (i : Fin 5) : a i ∈ squareSet (p ^ r) := by
      obtain ⟨u, hu, he⟩ := hw i
      dsimp only [a]
      rw [← he]
      split_ifs with hi
      · exact ⟨fun h => hpSq ((hu.pow 2).mul_left_eq_zero.mp h),
          (p : ZMod (p ^ r)) * u, by rw [mul_pow]⟩
      · exact ⟨(hu.pow 2).ne_zero, u, rfl⟩
    have hrel (i : Fin 5) : a i * S i = (p : ZMod (p ^ r)) * (w i * T i) := by
      let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
      by_cases hi : IsUnit (S i)
      · simp only [a, T, ite_eq_left hi, pow_two]
        ac_rfl
      · simp only [a, T, ite_eq_right hi]
        rw [← mul_assoc, mul_comm (p : ZMod (p ^ r)) (w i), mul_assoc,
          ← Nat.cast_mul, Nat.mul_div_cancel' (hdiv i hi), ZMod.natCast_zmod_val]
    refine ⟨a, ha, ?_⟩
    simp only [hrel, ← Finset.mul_sum, hsum, mul_zero]
  obtain ⟨a, ha, hsum⟩ := hfull
  exact hasConsecutiveWeightedZeroSumSubseq_iff.mpr
    ⟨0, 4, by decide, a, fun i _ => ha i, by
      simpa only [show Finset.Icc (0 : Fin 5) 4 = Finset.univ from by decide] using hsum⟩

/-- **Square-weighted consecutive constant five for odd squares with a large prime fourth power.**
Let $n \ge 2$ be an odd perfect square and let $p \ge 7$ be a prime with $p^4 \mid n$. Write $S(n)$
for the set of nonzero squares in $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$. Then some positive length
$k$ has the property that every sequence of $k$ elements of $\mathbb{Z}_n$ has a nonempty block of
consecutive terms with an $S(n)$-weighted sum equal to zero, and the least such length, the
$S(n)$-weighted consecutive constant $C_{S(n)}$ of $\mathbb{Z}_n$, equals $5$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Corollary 35. -/
public theorem weightedConsecutiveConstant_squareSet_oddSquare_largePrime (n p : ℕ)
    (hn : 2 ≤ n) (hnOdd : Odd n) (hnSquare : IsSquare n)
    (hp : p.Prime) (hpSeven : 7 ≤ p) (hdiv : p ^ 4 ∣ n) :
    (weightedConsecutiveDefiningSet n (squareSet n)).Nonempty ∧
      weightedConsecutiveConstant n (squareSet n) = 5
    := by
  have hn0 : n ≠ 0 := by omega
  let : NeZero n := ⟨hn0⟩
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 4 ≠ 0)).trans hdiv
  let r := n.factorization p
  have hr : 4 ≤ r := (hp.pow_dvd_iff_le_factorization hn0).mp hdiv
  have hrEven : Even r := Nat.isSquare_iff_even_factorization.mp hnSquare p hp
  have hfive : 5 ∈ weightedConsecutiveDefiningSet n (squareSet n) := by
    refine mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, fun S => ?_⟩
    obtain ⟨s, t, hst, b, hb, hsum⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp
      (squareWeightedBlock_five_primePower p r hp hpSeven hr hrEven
        (fun i => (ZMod.cast (S i) : ZMod (p ^ r))))
    obtain ⟨a, ha, hsum'⟩ := lift_weights_on_finset
      (squareWeightedZeroSum_of_primePower_reduction n p r _ hn hp hpn rfl)
      (Finset.Icc s t) hb hsum
    exact hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨s, t, hst, a, ha, hsum'⟩
  refine ⟨⟨5, hfive⟩, (weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mpr
    ⟨hfive, fun k hk => ?_⟩⟩
  have hbound : weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) ≤ k := by
    apply weightedDavenport_le
    intro S hS
    apply not_isWeightedZeroSumFree_iff_exists_zmod_weights.mpr
    have hforce := (mem_weightedConsecutiveDefiningSet.mp hk).2
    rw [← hS] at hforce
    obtain ⟨J, hJ, _, a, ha, hsum⟩ := hforce S.get
    exact ⟨J, hJ, a, ha, hsum⟩
  exact ENat.natCast_le_natCast.mp
    ((weightedDavenport_squareSet_oddSquare_lowerBound n hn hnOdd hnSquare).trans hbound)

end MetaMathlibExt
