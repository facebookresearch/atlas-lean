/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Nat.PadicValNat
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum

/-!
# Consecutive weighted zero sums with odd weights

For positive even `n`, write `n = 2^r * m` with `m` odd. If the weight set consists of odd
residues and contains `m`, the least length that guarantees a nonempty consecutive weighted
zero sum in `ZMod n` is `2^r`. Reduction modulo `2^r` gives the upper bound. For the lower
bound, two doubled copies of the previous obstruction are separated by a single odd term.

## References

* Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
  of `ℤ_n`*, INTEGERS 24 (2024), Article A38, pp. 1–16, Theorem 7.2 (p. 13).
  https://math.colgate.edu/~integers/y38/y38.pdf
* Santanu Mondal, Krishnendu Paul and Shameek Paul, *On a different weighted zero-sum constant*,
  Discrete Mathematics 346 (2023), no. 6, Article 113350, Theorem 1 and Corollary 2.
  The upper bound uses `consecutive_constant_eq_card` from
  `MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum`; the lower bound uses the block
  construction of Lemma 3 with second modulus `2`. https://doi.org/10.1016/j.disc.2023.113350
-/

namespace MetaMathlibExt

-- Build a sequence of length `2^r - 1` with no interval whose odd-weighted sum is
-- divisible by `2^r`. An interval containing the middle term has odd sum; one
-- lying in either doubled copy reduces to an interval of the shorter sequence.
private theorem exists_odd_weight_obstruction (r : ℕ) :
    ∃ b : ℕ → ℕ, ∀ ⦃s t : ℕ⦄, s ≤ t → t < 2 ^ r - 1 → ∀ a : ℕ → ℕ,
      (∀ i ∈ Finset.Icc s t, Odd (a i)) → ¬ 2 ^ r ∣ ∑ i ∈ Finset.Icc s t, a i * b i := by
  induction r with
  | zero =>
      refine ⟨fun _ => 0, ?_⟩
      intro s t _ ht
      simp at ht
  | succ r ih =>
      obtain ⟨b, hb⟩ := ih
      let d : ℕ := 2 ^ r
      have hd : 0 < d := pow_pos (by decide) _
      let y (i : ℕ) : ℕ := if i = d - 1 then 1 else 2 * b (i % d)
      refine ⟨y, ?_⟩
      intro s t hst ht a ha hsum
      rw [pow_succ'] at ht hsum
      change t < 2 * d - 1 at ht
      change 2 * d ∣ ∑ i ∈ Finset.Icc s t, a i * y i at hsum
      by_cases hcenter : d - 1 ∈ Finset.Icc s t
      · have heven : 2 ∣ ∑ i ∈ (Finset.Icc s t).erase (d - 1), a i * y i := by
          apply Finset.dvd_sum
          intro i hi
          rw [show y i = 2 * b (i % d) from ite_eq_right (Finset.mem_erase.mp hi).1, ← mul_assoc,
            mul_comm (a i) 2, mul_assoc]
          exact dvd_mul_right _ _
        have hodd := (even_iff_two_dvd.mpr heven).add_odd (ha _ hcenter)
        rw [← show a (d - 1) * y (d - 1) = a (d - 1) by simp [y],
          Finset.sum_erase_add _ _ hcenter] at hodd
        exact (Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr ((dvd_mul_right 2 d).trans hsum))
      · have hside : ∃ q : ℕ, q ≤ s ∧ t < q + (d - 1) ∧ (q = 0 ∨ q = d) := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hcenter
          rcases hcenter with h | h
          · exact ⟨d, by omega, by omega, Or.inr rfl⟩
          · exact ⟨0, by omega, by simpa using h, Or.inl rfl⟩
        obtain ⟨q, hqs, htq, hq⟩ := hside
        have hmap : (Finset.Icc (s - q) (t - q)).map (addLeftEmbedding q) = Finset.Icc s t := by
          rw [Finset.map_add_left_Icc]
          congr 1 <;> omega
        rw [← hmap, Finset.sum_map] at hsum
        change 2 * d ∣ ∑ i ∈ Finset.Icc (s - q) (t - q), a (q + i) * y (q + i) at hsum
        have hterms (i : ℕ) (hi : i ∈ Finset.Icc (s - q) (t - q)) :
            a (q + i) * y (q + i) = 2 * (a (q + i) * b i) := by
          have hi' : i < d - 1 := by have := (Finset.mem_Icc.mp hi).2; omega
          have hne : q + i ≠ d - 1 := by rcases hq with rfl | rfl <;> omega
          have hmod : (q + i) % d = i := by
            rcases hq with rfl | rfl <;> simp [Nat.mod_eq_of_lt (show i < d by omega)]
          simp [y, hne, hmod, mul_left_comm]
        rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum,
          Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hsum
        refine hb (s := s - q) (t := t - q) (by omega) (by omega) (fun i => a (q + i)) ?_ hsum
        intro i hi
        exact ha _ (hmap ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩)

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `M` has an `A`-weighted
zero-sum subsequence of consecutive terms; `C_A(M)` is its least element. -/
local notation "consecutiveSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → R, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧ ∑ i ∈ Finset.Icc s t, a i • x i = 0}

/-- **Consecutive weighted zero-sum constant for odd weights.** Let $n$ be a positive even
integer, let $2^r$ be the largest power of $2$ dividing $n$ and let $m = n / 2^r$. Let
$A \subseteq \mathbb{Z}_n$ contain the residue of $m$ and consist of odd elements (residues whose
representative in $\{0, \dots, n - 1\}$ is odd). Let $C_A(n)$ be the least positive integer $k$
such that every sequence $x_1, \dots, x_k$ in $\mathbb{Z}_n$ has indices $s \le t$ and weights
$a_s, \dots, a_t \in A$ with $a_s x_s + \dots + a_t x_t = 0$. Then $C_A(n) = 2^r$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 7.2 (`integers-2024-A38-thm-7-2`). -/
public theorem consecutive_odd_weights {n : ℕ} (hn : 0 < n) (he : Even n)
    (A : Set (ZMod n)) (hmA : ((n / 2 ^ padicValNat 2 n : ℕ) : ZMod n) ∈ A)
    (hAB : A ⊆ {x : ZMod n | Odd x.val}) :
    IsLeast (consecutiveSet (ZMod n) (ZMod n) A) (2 ^ padicValNat 2 n) := by
  let d : ℕ := 2 ^ padicValNat 2 n
  let m : ℕ := n / d
  have hd : d ∣ n := by
    simpa only [d, Nat.padicValNat_def] using pow_multiplicity_dvd 2 n
  have hfactor : d * m = n := Nat.mul_div_cancel' hd
  have hr : 1 ≤ padicValNat 2 n := by
    rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne', pow_one]
    exact he.two_dvd
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero d := ⟨pow_ne_zero _ (by decide)⟩
  change IsLeast _ d
  constructor
  · refine ⟨lt_of_lt_of_le (by decide : 0 < 2) ?_, fun x => ?_⟩
    · simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hr
    let π := ZMod.castHom hd (ZMod d)
    have hconstant := (consecutive_constant_eq_card (ZMod d)).1
    rw [ZMod.card d] at hconstant
    obtain ⟨s, t, hst, a, ha, hsum⟩ := hconstant.2 (fun i => π (x i))
    let S := ∑ i ∈ Finset.Icc s t, x i
    have hS : d ∣ S.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [← map_natCast π S.val, ZMod.natCast_zmod_val, show S = ∑ i ∈ Finset.Icc s t, x i from rfl,
        map_sum]
      refine (Finset.sum_congr rfl fun i hi => ?_).trans hsum
      rw [show a i = 1 from ha i hi, one_zsmul]
    have hnS : n ∣ m * S.val := hfactor.symm.dvd.trans
      ((mul_comm d m).dvd.trans (Nat.mul_dvd_mul_left m hS))
    refine ⟨s, t, hst, fun _ => (m : ZMod n), fun _ _ => hmA, ?_⟩
    simp only [smul_eq_mul, ← Finset.mul_sum]
    change (m : ZMod n) * S = 0
    rw [← ZMod.natCast_zmod_val S, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hnS
  · rintro k ⟨_, hk⟩
    by_contra! hkd
    obtain ⟨b, hb⟩ := exists_odd_weight_obstruction (padicValNat 2 n)
    obtain ⟨s, t, hst, a, ha, hsum⟩ := hk (fun i => (b i.val : ZMod n))
    let w (i : ℕ) : ℕ := if hi : i < k then (a ⟨i, hi⟩).val else 0
    refine hb (s := s.val) (t := t.val) hst (by have := t.isLt; omega) w ?_ (hd.trans ?_)
    · intro i hi
      have hmem := Finset.mem_Icc.mp hi
      have hik := hmem.2.trans_lt t.isLt
      have hw : Odd (a ⟨i, hik⟩).val := hAB (ha ⟨i, hik⟩ (Finset.mem_Icc.mpr hmem))
      simpa only [w, dite_eq_left hik] using hw
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [← Fin.map_valEmbedding_Icc, Finset.sum_map]
      simpa [w, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val, smul_eq_mul] using hsum

end MetaMathlibExt
