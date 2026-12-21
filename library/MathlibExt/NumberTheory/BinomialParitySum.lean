/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.NumberTheory.BinomialModTwoRunLength
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise

/-!
# Binomial parity sums

Lucas's theorem in base two lets us evaluate binomial parity sums by comparing the binary
digits of the binomial arguments. We evaluate a sum at one less than a power of two and
express four other sums as run length transforms. For the product involving $\binom{3k}{k}$,
the nonzero terms correspond to submasks with no adjacent set bits, counted by a two-state
recurrence. Each maximal run of $i$ ones contributes $F_{i+2}$. For the product involving
$\binom{n-k}{2k}$, the same count applies after shortening every run by one, giving $F_{i+1}$.
For the product involving $\binom{2^m k}{n+k}$, divisibility of the run lengths determines whether
there is a nonzero term.

## References

* Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
  2-Regular Sequences*, INTEGERS 24 (2024), Article A73, pp. 1–17, Theorems 2–3, pp. 6–7,
  Theorems 4–5, Lemma 2, and Theorem 16, p. 15.
  https://math.colgate.edu/~integers/y73/y73.pdf
* Chai Wah Wu, *Sums of Products of Binomial Coefficients Mod 2 and Run Length Transforms
  of Sequences*, INTEGERS 22 (2022), Article A81, pp. 1–16, Sections 4.1–4.2, Theorems 6–7, pp. 7–8.
  https://math.colgate.edu/~integers/w81/w81.pdf
-/

namespace MetaMathlibExt

/-- **Lucas's theorem modulo 2.** The binomial coefficient `n.choose k` is odd if and only if
every binary digit of `k` that is `1` is also `1` in `n`. -/
public theorem choose_mod_two_eq_one_iff (n k : ℕ) :
    n.choose k % 2 = 1 ↔ ∀ i, k.testBit i → n.testBit i := by
  let bound := max n k
  have hn : n < 2 ^ bound := (le_max_left n k).trans_lt Nat.lt_two_pow_self
  have hk : k < 2 ^ bound := (le_max_right n k).trans_lt Nat.lt_two_pow_self
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have digit (i : ℕ) :
      (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) =
        if k.testBit i → n.testBit i then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with hn' | hn' <;>
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i) with hk' | hk' <;>
      simp [hn', hk']
  have lucas := Choose.choose_modEq_prod_range_choose_nat hn hk
  change n.choose k % 2 = _ % 2 at lucas
  rw [lucas]
  simp_rw [digit]
  constructor
  · intro h i hi
    by_cases hil : i < bound
    · by_contra hn'
      have hz : (∏ j ∈ Finset.range bound, if k.testBit j → n.testBit j then 1 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hil) (ite_eq_right (fun h' => hn' (h' hi)))
      simp [hz] at h
    · have : k < 2 ^ i := hk.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hil))
      simp [Nat.testBit_lt_two_pow this] at hi
  · intro h
    rw [Finset.prod_eq_one fun i _ => ite_eq_left (h i)]
    decide

namespace sum_choose_two_pow_mul_mod_two_two_pow_sub_one

private theorem add_eq_shift_of_choose_mod_two_eq_one {m ℓ k : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (hk : k < 2 ^ ℓ) (h : (2 ^ m * k).choose (2 ^ ℓ - 1 + k) % 2 = 1) :
    2 ^ ℓ - 1 + k = 2 ^ m * k := by
  have hbits := (choose_mod_two_eq_one_iff _ _).mp h
  have hshift : (2 ^ m * k).testBit 0 = false := by
    rw [mul_comm, Nat.testBit_mul_two_pow]
    simp [hm.not_ge]
  have hmask : (2 ^ ℓ - 1) % 2 = 1 := by
    apply of_decide_eq_true
    rw [← Nat.testBit_zero, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hℓ
  have hsum : ¬ (2 ^ ℓ - 1 + k).testBit 0 := by
    intro hb
    have := hbits 0 hb
    simp [hshift] at this
  have hodd : k = 2 * (k / 2) + 1 := by
    simp only [Nat.testBit_zero, decide_eq_true_eq] at hsum
    omega
  have hpos : 0 < (2 : ℕ) ^ ℓ := by positivity
  have hsmall : 2 * (k / 2) < 2 ^ ℓ := by omega
  have hsplit : 2 ^ ℓ - 1 + k = 2 ^ ℓ ||| 2 * (k / 2) := by
    calc
      2 ^ ℓ - 1 + k = 2 ^ ℓ + 2 * (k / 2) := by omega
      _ = _ := by simpa only [mul_one] using Nat.two_pow_add_eq_or_of_lt hsmall 1
  -- The bottom replaces bit zero of `k` with bit `ℓ`. The top shifts every set bit of `k`.
  have hbottom : (2 ^ ℓ - 1 + k).bitIndices.toFinset =
      insert ℓ (2 * (k / 2)).bitIndices.toFinset := by
    ext i
    simp only [hsplit, Finset.mem_insert, List.mem_toFinset, Nat.mem_bitIndices,
      Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := i)]
  have hnew : ℓ ∉ (2 * (k / 2)).bitIndices.toFinset := by
    simp only [List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_lt_two_pow hsmall,
      Bool.false_eq_true, not_false_eq_true]
  have hcardBottom : (2 ^ ℓ - 1 + k).bitIndices.toFinset.card = k.bitIndices.length := by
    rw [hbottom, Finset.card_insert_of_notMem hnew,
      List.toFinset_card_of_nodup Nat.bitIndices_nodup]
    conv_rhs => rw [hodd]
    simp
  have hcardTop : (2 ^ m * k).bitIndices.toFinset.card = k.bitIndices.length := by
    rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup, Nat.bitIndices_two_pow_mul,
      List.length_map]
  have heq := Finset.eq_of_subset_of_card_le
    (s := (2 ^ ℓ - 1 + k).bitIndices.toFinset) (t := (2 ^ m * k).bitIndices.toFinset)
    (by simpa only [Finset.subset_iff, List.mem_toFinset, Nat.mem_bitIndices] using hbits)
    (hcardTop.trans hcardBottom.symm).le
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simpa only [List.mem_toFinset, Nat.mem_bitIndices] using Finset.ext_iff.mp heq i

/-- Every set bit of a number `a < 2 ^ ℓ` is also set in `2 ^ ℓ - 1`. -/
private theorem testBit_two_pow_sub_one_of_lt {ℓ a : ℕ} (ha : a < 2 ^ ℓ) :
    ∀ i, a.testBit i → (2 ^ ℓ - 1).testBit i := by
  intro i hi
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp ((Nat.ge_two_pow_of_testBit hi).trans_lt ha)

/-- Let `c > 0` and suppose every `k ≤ n` with `f k` odd satisfies `c * k = n`, so at most one
such term is odd. If the decidable proposition `P` holds exactly when some `f k` with `k ≤ n` is
odd, then $\sum_{k=0}^{n} (f(k) \bmod 2)$ is `1` when `P` holds and `0` otherwise. -/
private theorem sum_mod_two_eq_ite_of_mul_eq {f : ℕ → ℕ} {c n : ℕ} (hc : 0 < c) (P : Prop)
    [Decidable P] (hf : ∀ k ≤ n, f k % 2 = 1 → c * k = n) (hP : P ↔ ∃ k ≤ n, f k % 2 = 1) :
    ∑ k ∈ Finset.range (n + 1), f k % 2 = if P then 1 else 0 := by
  have hsummand : ∀ k ∈ Finset.range (n + 1), f k % 2 = if f k % 2 = 1 then 1 else 0 := by
    intro k _
    rcases Nat.mod_two_eq_zero_or_one (f k) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl hsummand, Finset.sum_ite_zero]
  · refine if_congr (hP.trans ?_).symm rfl rfl
    simp only [Finset.mem_range_succ_iff]
  · intro i hi j hj hi' hj'
    have hci : c * i = n := hf i (Finset.mem_range_succ_iff.mp hi) hi'
    have hcj : c * j = n := hf j (Finset.mem_range_succ_iff.mp hj) hj'
    exact Nat.eq_of_mul_eq_mul_left hc (hci.trans hcj.symm)

end sum_choose_two_pow_mul_mod_two_two_pow_sub_one

open sum_choose_two_pow_mul_mod_two_two_pow_sub_one in
/-- **Binomial parity sums at one less than a power of two.** For all natural numbers $m$ and
$\ell$, with $n = 2^\ell - 1$, the sum
$$\sum_{k=0}^{n} \left( \binom{2^m k}{n + k} \binom{n}{k} \bmod 2 \right)$$
equals $1$ if $m$ divides $\ell$, and $0$ otherwise.

The paper takes $m \ge 2$; the statement holds for every $m$, where $0$ divides $\ell$ only
when $\ell = 0$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular Sequences*, INTEGERS 24 (2024), Article A73, Lemma 2. -/
public theorem sum_choose_two_pow_mul_mod_two_two_pow_sub_one (m ℓ : ℕ) :
    ∑ k ∈ Finset.range (2 ^ ℓ - 1 + 1), ((2 ^ m * k).choose (2 ^ ℓ - 1 + k) * (2 ^ ℓ -
        1).choose k) % 2 =
      if m ∣ ℓ then 1 else 0 := by
  by_cases hℓ : ℓ = 0
  · subst ℓ
    simp
  have hℓ' : 0 < ℓ := Nat.pos_of_ne_zero hℓ
  have hn : 0 < 2 ^ ℓ - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hℓ (by decide))
  by_cases hm : m = 0
  · subst m
    simp only [pow_zero, one_mul, Nat.zero_dvd, ite_eq_right hℓ]
    apply Finset.sum_eq_zero
    intro k _
    rw [Nat.choose_eq_zero_of_lt (by omega : k < 2 ^ ℓ - 1 + k), zero_mul, Nat.zero_mod]
  let n := (2 : ℕ) ^ ℓ - 1
  let q := (2 : ℕ) ^ m
  change (∑ k ∈ Finset.range (n + 1), ((q * k).choose (n + k) * n.choose k) % 2) = _
  have hq : 0 < q - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hm (by decide))
  have hdiv : q - 1 ∣ n ↔ m ∣ ℓ := by
    change 2 ^ m - 1 ∣ 2 ^ ℓ - 1 ↔ m ∣ ℓ
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one, Nat.sub_eq_zero_iff_le]
    constructor
    · intro h
      by_contra hne
      exact (Nat.one_lt_pow hne (by decide)).not_ge h
    · intro h
      simp [h]
  have hterm (k : ℕ) (hk : k ≤ n) :
      ((q * k).choose (n + k) * n.choose k) % 2 = 1 ↔ (q - 1) * k = n := by
    have hk' : k < 2 ^ ℓ := by
      have hp : 1 ≤ (2 : ℕ) ^ ℓ := Nat.succ_le_of_lt (by positivity)
      simpa only [n, Nat.sub_add_cancel hp] using Nat.lt_add_one_of_le hk
    have hchoose : n.choose k % 2 = 1 :=
      (choose_mod_two_eq_one_iff n k).mpr (testBit_two_pow_sub_one_of_lt hk')
    have hle : k ≤ q * k := Nat.le_mul_of_pos_left k (by dsimp [q]; positivity)
    rw [Nat.mul_mod, hchoose, mul_one, Nat.mod_mod, Nat.sub_mul, one_mul, Nat.sub_eq_iff_eq_add hle]
    refine ⟨fun h => (add_eq_shift_of_choose_mod_two_eq_one (Nat.pos_of_ne_zero hm) hℓ' hk' h).symm,
      fun h => ?_⟩
    rw [h, Nat.choose_self]
  refine sum_mod_two_eq_ite_of_mul_eq hq _ (fun k hk => (hterm k hk).mp) (hdiv.symm.trans ⟨?_, ?_⟩)
  · rintro ⟨a, ha⟩
    have ha' : a ≤ n := ha ▸ Nat.le_mul_of_pos_left a hq
    exact ⟨a, ha', (hterm a ha').mpr ha.symm⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, ((hterm k hk).mp h).symm⟩

-- The mask after adding a low bit gains a low bit exactly when the two low bits are both 1.
private theorem adjacentMask_bit (b : Bool) (n : ℕ) :
    Nat.bit b n &&& (Nat.bit b n >>> 1) = Nat.bit (b && n.testBit 0) (n &&& (n >>> 1)) := by
  rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.bit_div_two, ← Nat.land_bit,
    Nat.bit_testBit_zero_shiftRight_one]

-- The exponent counts pairs in the digits of `n`, in the `c` preceding ones, and at their join.
private theorem bitRunLengths_prod_pow_two (n c : ℕ) :
    ((bitRunLengths (Nat.digits 2 n) c).map (fun i => (2 : ℤ) ^ (i - 1))).prod =
      2 ^ ((n &&& (n >>> 1)).bitIndices.length +
        if c = 0 then 0 else c - 1 + (n.testBit 0).toNat) := by
  induction n using Nat.binaryRecFromOne generalizing c with
  | zero => by_cases hc : c = 0 <;> simp [bitRunLengths_nil, hc]
  | one =>
    have hd : Nat.digits 2 1 = [1] := by decide
    rw [hd]
    by_cases hc : c = 0 <;> simp [bitRunLengths_cons, bitRunLengths_nil, hc]
    omega
  | bit b n hn ih =>
    have hbit : Nat.bit b n ≠ 0 := fun h => hn (Nat.bit_eq_zero_iff.mp h).1
    rw [Nat.digits_eq_cons_digits_div (by decide) hbit, Nat.bit_mod_two, Nat.bit_div_two,
      adjacentMask_bit, Nat.testBit_bit_zero]
    cases b
    · rw [Bool.false_and, Nat.bitIndices_bit_false]
      by_cases hc : c = 0 <;> simp [bitRunLengths_cons, hc, ih, ← pow_add, add_comm]
    · rw [Bool.true_and]
      cases h : n.testBit 0 <;>
        simp only [Nat.bitIndices_bit_false, Nat.bitIndices_bit_true,
          List.length_cons, List.length_map] <;>
        by_cases hc : c = 0 <;> simp [bitRunLengths_cons, ih, h, hc] <;> omega

private theorem mul_mod_two_eq_one_iff (a b : ℕ) :
    a * b % 2 = 1 ↔ a % 2 = 1 ∧ b % 2 = 1 := by
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]

-- If the odd terms are exactly the submasks of `mask`, they are in bijection with its powerset.
private theorem sum_mod_two_eq_pow_bitIndices_length (f : ℕ → ℕ) {n mask : ℕ}
    (hmask : mask ≤ n) (hf : ∀ k, f k % 2 = 1 ↔ ∀ i, k.testBit i → mask.testBit i) :
    (∑ k ∈ Finset.range (n + 1), f k % 2) = 2 ^ mask.bitIndices.length := by
  classical
  calc
    _ = ((Finset.range (n + 1)).filter (fun k => f k % 2 = 1)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      rcases Nat.mod_two_eq_zero_or_one (f k) with h | h <;> simp [h]
    _ = (Finset.equivBitIndices mask).powerset.card := by
      apply Finset.card_equiv Finset.equivBitIndices
      intro k
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_powerset,
        Finset.equivBitIndices_apply, Finset.subset_iff, List.mem_toFinset, Nat.mem_bitIndices, hf]
      exact and_iff_right_of_imp fun h => (Nat.le_of_testBit h).trans hmask
    _ = _ := by
      rw [Finset.card_powerset, Finset.equivBitIndices_apply,
        List.toFinset_card_of_nodup Nat.bitIndices_nodup]

open sum_choose_two_pow_mul_mod_two_two_pow_sub_one in
private theorem sum_choose_two_mul_mod_two_eq_pow (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose (2 * k) * n.choose k) % 2) =
      2 ^ (n &&& (n >>> 1)).bitIndices.length := by
  apply sum_mod_two_eq_pow_bitIndices_length
  · exact Nat.le_of_testBit fun i hi =>
      (Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using hi)).1
  · intro k
    simp only [mul_mod_two_eq_one_iff, choose_mod_two_eq_one_iff, ← Nat.bit_false_apply,
      Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, Nat.add_comm 1]
    constructor
    · rintro ⟨hshift, h⟩ i hi
      exact ⟨h i hi, hshift (i + 1) (by simpa only [Nat.testBit_bit_succ] using hi)⟩
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => (h i hi).1⟩
      cases i with
      | zero => simp only [Nat.testBit_bit_zero, Bool.false_eq_true] at hi
      | succ i => exact (h i (by simpa only [Nat.testBit_bit_succ] using hi)).2

/-- **Rampersad–Wiebe Theorem 4.** Let $T$ be the run length transform of the sequence $S$ with
$S(0) = 1$ and $S(i) = 2^{i-1}$ for $i \ge 1$, i.e. of $1, 1, 2, 4, 8, \dots$. Then for every
natural number $n$, $\sum_{k=0}^{n} \left(\binom{n}{2k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 4. -/
public theorem runLengthTransform_choose_two_mul_pow_two (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), (n.choose (2 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => if i = 0 then 1 else 2 ^ (i - 1)) n := by
  rw [sum_choose_two_mul_mod_two_eq_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hseq : (fun i : ℕ => if i = 0 then (1 : ℤ) else 2 ^ (i - 1)) =
      fun i => 2 ^ (i - 1) := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [hseq, runLengthTransform_eq_prod, bitRunLengths_prod_pow_two]
  simp

private theorem forall_testBit_bit {b : Bool} {n : ℕ} {P : ℕ → Prop} :
    (∀ i, (Nat.bit b n).testBit i → P i) ↔ (b → P 0) ∧ ∀ i, n.testBit i → P (i + 1) := by
  constructor
  · intro h
    exact ⟨by simpa only [Nat.testBit_bit_zero] using h 0,
      fun i => by simpa only [Nat.testBit_bit_succ] using h (i + 1)⟩
  · rintro ⟨h₀, hs⟩ (i | i)
    · simpa only [Nat.testBit_bit_zero] using h₀
    · simpa only [Nat.testBit_bit_succ] using hs i

-- Two low ones force a carry and erase a required bit of `b`; otherwise strip the low bits.
open sum_choose_two_pow_mul_mod_two_two_pow_sub_one in
private theorem choose_add_mod_two_eq_one_iff (a b : ℕ) :
    (a + b).choose b % 2 = 1 ↔ ∀ i, b.testBit i → a.testBit i = false := by
  rw [choose_mod_two_eq_one_iff]
  induction b using Nat.binaryRec generalizing a with
  | zero => simp
  | bit d b ih =>
    cases a using Nat.bitCasesOn with
    | bit c a =>
      cases c
      · rw [← Nat.bit_add]
        simp only [forall_testBit_bit, Nat.testBit_bit_zero, Nat.testBit_bit_succ]
        simpa using ih a
      · cases d
        · rw [← Nat.bit_add']
          simp only [forall_testBit_bit, Nat.testBit_bit_zero, Nat.testBit_bit_succ]
          simpa using ih a
        · have hc : Nat.bit true a + Nat.bit true b = Nat.bit false (a + b + 1) := by
            simp only [Nat.bit_val, Bool.toNat_true, Bool.toNat_false]
            omega
          rw [hc]
          simp only [forall_testBit_bit, Nat.testBit_bit_zero]
          simp

open sum_choose_two_pow_mul_mod_two_two_pow_sub_one in
private theorem sum_choose_add_two_mul_mod_two_eq_pow (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((n + 2 * k).choose (2 * k) * n.choose k) % 2) =
      2 ^ (Nat.ldiff n (n >>> 1)).bitIndices.length := by
  -- These are precisely the most significant positions of the runs of ones.
  have hbit (i : ℕ) : (Nat.ldiff n (n >>> 1)).testBit i ↔
      n.testBit i ∧ n.testBit (i + 1) = false := by
    simp [Nat.testBit_ldiff, Nat.testBit_shiftRight, Nat.add_comm]
  apply sum_mod_two_eq_pow_bitIndices_length
  · exact Nat.le_of_testBit fun i hi => ((hbit i).mp hi).1
  · intro k
    rw [mul_mod_two_eq_one_iff, choose_add_mod_two_eq_one_iff, choose_mod_two_eq_one_iff,
      ← Nat.bit_false_apply]
    simp only [forall_testBit_bit, Bool.false_eq_true, false_implies, true_and, hbit]
    exact ⟨fun ⟨hshift, h⟩ i hi => ⟨h i hi, hshift i hi⟩, fun h =>
      ⟨fun i hi => (h i hi).2, fun i hi => (h i hi).1⟩⟩

private theorem runEndMask_bit (b : Bool) (n : ℕ) :
    Nat.ldiff (Nat.bit b n) (Nat.bit b n >>> 1) =
      Nat.bit (b && !(n.testBit 0)) (Nat.ldiff n (n >>> 1)) := by
  rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.bit_div_two, ← Nat.ldiff_bit,
    Nat.bit_testBit_zero_shiftRight_one]

private theorem ldiff_zero (n : ℕ) : Nat.ldiff n 0 = n := by
  apply Nat.eq_of_testBit_eq
  simp [Nat.testBit_ldiff]

-- The accumulated `c` ones start an additional run exactly when the remaining digits begin
-- with zero or are empty. Otherwise they extend a run that the mask already counts.
private theorem bitRunLengths_prod_one_two (n c : ℕ) :
    ((bitRunLengths (Nat.digits 2 n) c).map (fun i => if i = 0 then 1 else (2 : ℤ))).prod =
      2 ^ ((Nat.ldiff n (n >>> 1)).bitIndices.length +
        if c ≠ 0 ∧ n.testBit 0 = false then 1 else 0) := by
  induction n using Nat.binaryRecFromOne generalizing c with
  | zero => by_cases hc : c = 0 <;> simp [bitRunLengths_nil, ldiff_zero, hc]
  | one => simp [bitRunLengths_cons, bitRunLengths_nil, ldiff_zero]
  | bit b n hn ih =>
    have hb : Nat.bit b n ≠ 0 := fun h => hn (Nat.bit_eq_zero_iff.mp h).1
    rw [Nat.digits_eq_cons_digits_div (by decide) hb, Nat.bit_mod_two, Nat.bit_div_two,
      runEndMask_bit, Nat.testBit_bit_zero]
    cases b
    · by_cases hc : c = 0 <;> simp [bitRunLengths_cons, ih, hc, pow_succ']
    · cases h : n.testBit 0 <;> simp [bitRunLengths_cons, ih, h]

/-- **Sum of $\binom{n+2k}{2k}\binom{n}{k} \bmod 2$ as a run length transform.** For every
natural number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+2k}{2k}\binom{n}{k} \bmod 2\bigr)$
equals the value at $n$ of the run length transform of the sequence $S$ with $S(0) = 1$ and
$S(i) = 2$ for $i \ge 1$, that is, $1, 2, 2, 2, \dots$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 5. -/
public theorem runLengthTransform_choose_add_two_mul_one_two (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 2 * k).choose (2 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => if i = 0 then 1 else 2) n := by
  rw [sum_choose_add_two_mul_mod_two_eq_pow, Nat.cast_pow, Nat.cast_ofNat,
    runLengthTransform_eq_prod, bitRunLengths_prod_one_two]
  simp

open scoped Classical in
-- Weight of a submask with no adjacent ones, after a selected or unselected lower bit.
private noncomputable def independentWeight (n k : ℕ) (prev : Bool) : ℤ :=
  if (∀ i, k.testBit i → n.testBit i) ∧
      (∀ i, k.testBit i → k.testBit (i + 1) = false) ∧
      (prev → k.testBit 0 = false) then 1 else 0

private theorem cast_mod_two_eq_independent_weight {a n k : ℕ}
    (h : a % 2 = 1 ↔ (∀ i, k.testBit i → n.testBit i) ∧
      (∀ i, k.testBit i → k.testBit (i + 1) = false)) :
    ((a % 2 : ℕ) : ℤ) = independentWeight n k false := by
  classical
  simp only [independentWeight, Bool.false_eq_true, false_implies, and_true, ← h]
  rcases Nat.mod_two_eq_zero_or_one a with hz | ho
  · simp [hz]
  · simp [ho]

private theorem independent_weight_eq_zero_of_lt {n k : ℕ} (h : n < k) (prev : Bool) :
    independentWeight n k prev = 0 := by
  classical
  rw [independentWeight, ite_eq_right]
  exact fun hk => h.not_ge (Nat.le_of_testBit hk.1)

open sum_choose_two_pow_mul_mod_two_two_pow_sub_one in
private theorem cast_choose_three_term (n k : ℕ) :
    ((((3 * k).choose k * n.choose k) % 2 : ℕ) : ℤ) = independentWeight n k false := by
  have h : (3 * k).choose k % 2 = 1 ↔
      ∀ i, k.testBit i → k.testBit (i + 1) = false := by
    rw [show 3 * k = 2 * k + k by omega, choose_add_mod_two_eq_one_iff, ← Nat.bit_false_apply]
    constructor
    · intro h i hi
      cases hnext : k.testBit (i + 1)
      · rfl
      · have hbad := h (i + 1) hnext
        simp only [Nat.testBit_bit_succ, hi, Bool.true_eq_false] at hbad
    · intro h i hi
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.testBit_bit_succ]
        cases hprev : k.testBit i
        · rfl
        · simpa only [hi] using h i hprev
  apply cast_mod_two_eq_independent_weight
  rw [mul_mod_two_eq_one_iff, h, choose_mod_two_eq_one_iff, and_comm]

private theorem independentWeight_bit (n k : ℕ) (b d prev : Bool) :
    independentWeight (Nat.bit b n) (Nat.bit d k) prev =
      if d && (!b || prev) then 0 else independentWeight n k d := by
  classical
  simp only [independentWeight, forall_testBit_bit, Nat.testBit_bit_zero, Nat.testBit_bit_succ]
  cases b <;> cases d <;> cases prev <;> simp [and_left_comm, and_comm]

private noncomputable def independentCount (n : ℕ) (prev : Bool) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), independentWeight n k prev

private theorem independentCount_bit (n : ℕ) (b prev : Bool) :
    independentCount (Nat.bit b n) prev = independentCount n false +
      if b && !prev then independentCount n true else 0 := by
  have hbound : Nat.bit b n + 1 ≤ (n + 1) * 2 := by cases b <;> simp [Nat.bit_val] <;> omega
  have hpad : independentCount (Nat.bit b n) prev =
      ∑ k ∈ Finset.range ((n + 1) * 2), independentWeight (Nat.bit b n) k prev := by
    apply Finset.sum_subset (Finset.range_mono hbound)
    intro k _ hk
    exact independent_weight_eq_zero_of_lt (by simpa using hk) prev
  rw [hpad, Finset.sum_range, ← Fintype.sum_equiv
    (finProdFinEquiv : Fin (n + 1) × Fin 2 ≃ Fin ((n + 1) * 2)) _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  have hpair (k : Fin (n + 1)) :
      (∑ d : Fin 2, independentWeight (Nat.bit b n) (finProdFinEquiv (k, d)).val prev) =
        independentWeight n k false + if b && !prev then independentWeight n k true else 0 := by
    simp only [Fin.sum_univ_two, finProdFinEquiv_apply_val, Fin.val_zero, Fin.val_one, zero_add]
    rw [Nat.add_comm 1, ← Nat.bit_true_apply, ← Nat.bit_false_apply,
      independentWeight_bit, independentWeight_bit]
    cases b <;> cases prev <;> simp
  simp_rw [hpair, Finset.sum_add_distrib]
  cases b <;> cases prev <;> simp [independentCount, Finset.sum_range]

private def runProduct (S : ℕ → ℤ) (n c : ℕ) : ℤ :=
  ((bitRunLengths (Nat.digits 2 n) c).map S).prod

private theorem run_product_zero (S : ℕ → ℤ) (h0 : S 0 = 1) (c : ℕ) :
    runProduct S 0 c = S c := by
  by_cases hc : c = 0 <;> simp [runProduct, bitRunLengths_nil, hc, h0]

private theorem run_product_bit (S : ℕ → ℤ) (h0 : S 0 = 1) (b : Bool) (n c : ℕ) :
    runProduct S (Nat.bit b n) c =
      if b then runProduct S n (c + 1) else S c * runProduct S n 0 := by
  by_cases h : Nat.bit b n = 0
  · obtain ⟨rfl, rfl⟩ := Nat.bit_eq_zero_iff.mp h
    simp [run_product_zero, h0]
  · unfold runProduct
    rw [Nat.digits_eq_cons_digits_div (by decide) h, Nat.bit_mod_two, Nat.bit_div_two,
      bitRunLengths_cons]
    cases b <;> by_cases hc : c = 0 <;> simp [hc, h0]

-- For an unfinished run of length c, ending in a zero contributes fib (c+1),
-- and ending in a one contributes fib c. At c = 0 only the former state occurs.
private theorem fibRunProduct (n c : ℕ) :
    runProduct (fun i => (Nat.fib (i + 2) : ℤ)) n c =
      (Nat.fib (c + 1) : ℤ) * independentCount n false +
        (Nat.fib c : ℤ) * independentCount n true := by
  have hfib (k : ℕ) : (Nat.fib (k + 2) : ℤ) = Nat.fib (k + 1) + Nat.fib k := by
    rw [Nat.fib_add_two, Nat.cast_add, add_comm]
  have hcount (prev : Bool) : independentCount 0 prev = 1 := by
    rw [independentCount, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp [independentWeight]
  induction n using Nat.binaryRec generalizing c with
  | zero =>
    rw [run_product_zero _ (by decide)]
    simp only [hfib, hcount, mul_one]
  | bit b n ih =>
    rw [run_product_bit _ (by decide), independentCount_bit, independentCount_bit]
    cases b
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false, add_zero]
      rw [ih 0, hfib c, add_mul]
      simp
    · simp only [Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_true, ite_false, add_zero]
      rw [ih (c + 1), hfib c, mul_add, add_mul]
      ac_rfl

/-- **Rampersad–Wiebe Theorem 3.** Let $(F_j)_{j \ge 0}$ be the Fibonacci numbers, $F_0 = 0$,
$F_1 = 1$, and let $T$ be the run length transform of $S(i) = F_{i+2}$, i.e. of
$1, 2, 3, 5, 8, \dots$. Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{3k}{k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 3. -/
public theorem runLengthTransform_choose_three_mul_fib (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((3 * k).choose k * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (Nat.fib (i + 2) : ℤ)) n := by
  rw [Nat.cast_sum]
  simp_rw [cast_choose_three_term]
  simpa [runLengthTransform_eq_prod, runProduct, independentCount] using
    (fibRunProduct n 0).symm

-- Removing a submask simply clears its set bits; no borrow crosses a bit boundary.
private theorem sub_eq_ldiff_of_test_bit {n k : ℕ} (h : ∀ i, k.testBit i → n.testBit i) :
    n - k = Nat.ldiff n k := by
  induction k using Nat.binaryRec generalizing n with
  | zero => rw [Nat.sub_zero, ldiff_zero]
  | bit d k ih =>
    cases n using Nat.bitCasesOn with
    | bit b n =>
      rw [forall_testBit_bit] at h
      simp only [Nat.testBit_bit_zero, Nat.testBit_bit_succ] at h
      have hle := Nat.le_of_testBit h.2
      rw [Nat.ldiff_bit, ← ih h.2]
      cases b <;> cases d <;> simp [Nat.bit_val] at h ⊢ <;> omega

open sum_choose_two_pow_mul_mod_two_two_pow_sub_one in
private theorem cast_choose_sub_two_mul_term (n k : ℕ) :
    ((((n - k).choose (2 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      independentWeight (n &&& (n >>> 1)) k false := by
  apply cast_mod_two_eq_independent_weight
  simp only [mul_mod_two_eq_one_iff, choose_mod_two_eq_one_iff, Nat.testBit_and,
    Nat.testBit_shiftRight, Bool.and_eq_true, Nat.add_comm 1]
  have hshift (hsub : ∀ i, k.testBit i → n.testBit i) :
      (∀ i, (2 * k).testBit i → (n - k).testBit i) ↔
        ∀ i, k.testBit i → n.testBit (i + 1) ∧ k.testBit (i + 1) = false := by
    rw [sub_eq_ldiff_of_test_bit hsub, ← Nat.bit_false_apply, forall_testBit_bit]
    simp [Nat.testBit_ldiff]
  constructor
  · rintro ⟨hs, hn⟩
    have hs' := (hshift hn).mp hs
    exact ⟨fun i hi => ⟨hn i hi, (hs' i hi).1⟩, fun i hi => (hs' i hi).2⟩
  · rintro ⟨hm, hk⟩
    have hn : ∀ i, k.testBit i → n.testBit i := fun i hi => (hm i hi).1
    exact ⟨(hshift hn).mpr (fun i hi => ⟨(hm i hi).2, hk i hi⟩), hn⟩

-- The adjacency mask deletes the uppermost bit of every run. The pending length `c` on
-- the mask counts `c` original bits if the next original bit is one, and `c + 1` otherwise.
private theorem run_product_adjacent_mask (S : ℕ → ℤ) (h0 : S 0 = 1) (h1 : S 1 = 1)
    (n c : ℕ) :
    runProduct (fun i => S (i + 1)) (n &&& (n >>> 1)) c =
      if n.testBit 0 then runProduct S n c else S (c + 1) * runProduct S n 0 := by
  have h1' : (fun i : ℕ => S (i + 1)) 0 = 1 := h1
  induction n using Nat.binaryRec generalizing c with
  | zero => simp [run_product_zero, h0, h1']
  | bit b n ih =>
    have ih0 : runProduct (fun i => S (i + 1)) (n &&& (n >>> 1)) 0 = runProduct S n 0 := by
      cases hn : n.testBit 0 <;> simpa [hn, h1] using ih 0
    rw [adjacentMask_bit, Nat.testBit_bit_zero, run_product_bit _ h1', run_product_bit S h0]
    cases b
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false, ih0]
      rw [run_product_bit S h0]
      simp [h0]
    · cases hn : n.testBit 0
      · have hb : Nat.bit false (n >>> 1) = n := by
          simpa only [hn] using Nat.bit_testBit_zero_shiftRight_one n
        have heven (j : ℕ) : runProduct S n j = S j * runProduct S (n >>> 1) 0 := by
          simpa only [hb, Bool.false_eq_true, ite_false] using
            run_product_bit S h0 false (n >>> 1) j
        simp [h0, ih0, heven]
      · simpa [hn] using ih (c + 1)

/-- **Rampersad–Wiebe Theorem 2.** Let $(F_j)_{j \ge 0}$ be the Fibonacci numbers, $F_0 = 0$,
$F_1 = 1$, and let $T$ be the run length transform of $S(i) = F_{i+1}$, i.e. of
$1, 1, 2, 3, 5, 8, \dots$. Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{n - k}{2k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 2. -/
public theorem runLengthTransform_choose_sub_two_mul_fib (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n - k).choose (2 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (Nat.fib (i + 1) : ℤ)) n := by
  let mask := n &&& (n >>> 1)
  have hmask : mask ≤ n := Nat.le_of_testBit fun i hi =>
    (Bool.and_eq_true_iff.mp (by simpa only [mask, Nat.testBit_and] using hi)).1
  rw [Nat.cast_sum]
  simp_rw [cast_choose_sub_two_mul_term]
  change (∑ k ∈ Finset.range (n + 1), independentWeight mask k false) = _
  have hcount : independentCount mask false =
      ∑ k ∈ Finset.range (n + 1), independentWeight mask k false := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmask))
    intro k _ hk
    exact independent_weight_eq_zero_of_lt (by simpa using hk) false
  rw [← hcount, runLengthTransform_eq_prod]
  have hfib :
      runProduct (fun i => (Nat.fib (i + 2) : ℤ)) mask 0 = independentCount mask false := by
    simpa using fibRunProduct mask 0
  rw [← hfib]
  have h := run_product_adjacent_mask (fun i => (Nat.fib (i + 1) : ℤ)) (by decide) (by decide) n 0
  cases hn : n.testBit 0 <;> simpa [hn, mask, runProduct] using h

namespace sum_choose_two_pow_mul_mod_two_eq

open sum_choose_two_pow_mul_mod_two_two_pow_sub_one

private def BitSubset (a b : ℕ) : Prop := ∀ i, a.testBit i → b.testBit i

private theorem bitSubset_split (a b p : ℕ) :
    BitSubset a b ↔
      BitSubset (a % 2 ^ p) (b % 2 ^ p) ∧ BitSubset (a / 2 ^ p) (b / 2 ^ p) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      exact ⟨hi.1, h i hi.2⟩
    · intro i
      simp only [Nat.testBit_div_two_pow]
      exact h (i + p)
  · rintro ⟨lo, hi⟩ i ha
    by_cases hp : i < p
    · have h := lo i (by simp [Nat.testBit_mod_two_pow, hp, ha])
      simpa [Nat.testBit_mod_two_pow, hp] using h
    · have h := hi (i - p)
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)] at h
      exact h ha

private theorem bitSubset_add_mul (p a b n k : ℕ) (ha : a < 2 ^ p) (hb : b < 2 ^ p) :
    BitSubset (a + 2 ^ p * n) (b + 2 ^ p * k) ↔ BitSubset a b ∧ BitSubset n k := by
  rw [bitSubset_split _ _ p]
  simp [Nat.add_mul_div_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.pow_pos (by decide : 0 < (2 : ℕ))]

private def OddTerm (m n k : ℕ) : Prop := ((2 ^ m * k).choose (n + k) * n.choose k) % 2 = 1

private theorem oddTerm_iff (m n k : ℕ) :
    OddTerm m n k ↔ BitSubset (n + k) (2 ^ m * k) ∧ BitSubset k n :=
  (mul_mod_two_eq_one_iff ..).trans
    (and_congr (choose_mod_two_eq_one_iff ..) (choose_mod_two_eq_one_iff ..))

-- One zero after the low run separates its sum from the remaining digits. Lucas's condition
-- forces every shifted bit of the low summand to stay below that boundary.
private theorem oddTerm_run_split (m ℓ n k a : ℕ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (ha : a < 2 ^ ℓ) :
    OddTerm m (2 ^ ℓ - 1 + 2 ^ (ℓ + 1) * n) (a + 2 ^ (ℓ + 1) * k) ↔
      2 ^ ℓ - 1 + a = 2 ^ m * a ∧ OddTerm m n k := by
  let q : ℕ := 2 ^ (ℓ + 1)
  let b : ℕ := 2 ^ ℓ - 1
  have hq : 0 < q := by dsimp [q]; positivity
  have hb : b < 2 ^ ℓ := by dsimp [b]; have := pow_pos (by decide : 0 < (2 : ℕ)) ℓ; omega
  have hab : a < q := by dsimp [q]; rw [pow_succ]; omega
  have hbb : b < q := by dsimp [q]; rw [pow_succ]; omega
  have hsmall : b + a < q := by dsimp [q]; rw [pow_succ]; omega
  have hmask : BitSubset a b := testBit_two_pow_sub_one_of_lt ha
  change OddTerm m (b + q * n) (a + q * k) ↔ _
  rw [oddTerm_iff, oddTerm_iff, bitSubset_add_mul (ℓ + 1) a b k n hab hbb]
  have hs : b + q * n + (a + q * k) = b + a + q * (n + k) := by rw [Nat.mul_add]; ac_rfl
  have ht : 2 ^ m * (a + q * k) = 2 ^ m * a + q * (2 ^ m * k) := by
    rw [Nat.mul_add]
    ac_rfl
  rw [hs, ht]
  constructor
  · rintro ⟨hsub, _, hk⟩
    have hlo := ((bitSubset_split _ _ (ℓ + 1)).mp hsub).1
    change BitSubset ((b + a + q * (n + k)) % q) ((2 ^ m * a + q * (2 ^ m * k)) % q) at hlo
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall] at hlo
    have hlo' : BitSubset (b + a) (2 ^ m * a) := by
      intro i hi
      have h := hlo i hi
      dsimp [q] at h
      rw [Nat.testBit_mod_two_pow] at h
      exact (Bool.and_eq_true_iff.mp h).2
    have he : b + a = 2 ^ m * a :=
      add_eq_shift_of_choose_mod_two_eq_one hm hℓ ha ((choose_mod_two_eq_one_iff _ _).mpr hlo')
    have hsmall' : 2 ^ m * a < q := he ▸ hsmall
    exact ⟨he, (bitSubset_add_mul (ℓ + 1) (b + a) (2 ^ m * a) (n + k) (2 ^ m * k)
      hsmall hsmall').mp hsub |>.2, hk⟩
  · rintro ⟨he, hn, hk⟩
    have hsmall' : 2 ^ m * a < q := he ▸ hsmall
    refine ⟨(bitSubset_add_mul (ℓ + 1) (b + a) (2 ^ m * a) (n + k) (2 ^ m * k)
      hsmall hsmall').mpr ⟨fun i hi => he ▸ hi, hn⟩, hmask, hk⟩

private theorem bitSubset_two_mul (n k : ℕ) : BitSubset (2 * n) (2 * k) ↔ BitSubset n k := by
  have h := bitSubset_add_mul 1 0 0 n k (by decide) (by decide)
  simpa [BitSubset] using h

private theorem oddTerm_two_mul (m n k : ℕ) : OddTerm m (2 * n) (2 * k) ↔ OddTerm m n k := by
  rw [oddTerm_iff, oddTerm_iff, show 2 * n + 2 * k = 2 * (n + k) by omega,
    show 2 ^ m * (2 * k) = 2 * (2 ^ m * k) by ac_rfl, bitSubset_two_mul, bitSubset_two_mul]

private theorem oddTerm_le {m n k : ℕ} (h : OddTerm m n k) : k ≤ n :=
  Nat.le_of_testBit ((oddTerm_iff m n k).mp h).2

private theorem oddTerm_even {m n k : ℕ} (h : OddTerm m (2 * n) k) : k = 2 * (k / 2) := by
  have hp : k % 2 ≠ 1 := by
    intro hk
    have h0 := (oddTerm_iff m (2 * n) k).mp h |>.2 0 (by
      rw [Nat.testBit_zero]
      exact decide_eq_true hk)
    rw [Nat.testBit_zero] at h0
    have := of_decide_eq_true h0
    omega
  omega

private theorem lowMaskBound {m ℓ n k : ℕ}
    (h : OddTerm m (2 ^ ℓ - 1 + 2 ^ (ℓ + 1) * n) k) : k % 2 ^ (ℓ + 1) < 2 ^ ℓ := by
  have hb : 2 ^ ℓ - 1 < (2 : ℕ) ^ ℓ := by
    have := pow_pos (by decide : 0 < (2 : ℕ)) ℓ
    omega
  have hc : 2 ^ ℓ - 1 < (2 : ℕ) ^ (ℓ + 1) := by rw [pow_succ]; omega
  have hb' := ((bitSubset_split _ _ (ℓ + 1)).mp ((oddTerm_iff _ _ _).mp h).2).1
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc] at hb'
  exact (Nat.le_of_testBit hb').trans_lt hb

private theorem factor_eq_of_add_eq_mul {m n k : ℕ} (h : n + k = 2 ^ m * k) :
    (2 ^ m - 1) * k = n := by
  rw [Nat.sub_mul, one_mul, ← h, Nat.add_sub_cancel]

private theorem add_eq_mul_of_factor_eq {m n k : ℕ} (h : (2 ^ m - 1) * k = n) :
    n + k = 2 ^ m * k := by
  calc
    n + k = (2 ^ m - 1) * k + 1 * k := by rw [h, one_mul]
    _ = 2 ^ m * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide) m))]

-- Doubling adds a low zero digit, which ends no run since none has started.
private theorem binaryRunLengths_two_mul (q : ℕ) :
    binaryRunLengths (2 * q) = binaryRunLengths q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rfl
  · have h2q : 2 * q ≠ 0 := by omega
    rw [binary_run_lengths_eq, binary_run_lengths_eq]
    rw [Nat.digits_eq_cons_digits_div (by decide) h2q, Nat.mul_mod_right,
      Nat.mul_div_cancel_left q (by decide), bitRunLengths_cons, ite_eq_right (by decide),
      ite_eq_left rfl]

-- The digits of an odd `n` are `ℓ` ones followed by the digits of `2 * q`.
-- Any `c` ones read before them lengthen that lowest run.
private theorem bitRunLengths_digits_of_mod_two_eq_one {n : ℕ} (hn : n % 2 = 1) :
    ∃ ℓ q : ℕ, 0 < ℓ ∧ n = 2 ^ ℓ - 1 + 2 ^ (ℓ + 1) * q ∧
      ∀ c, bitRunLengths (Nat.digits 2 n) c = (c + ℓ) :: bitRunLengths (Nat.digits 2 q) 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hd : Nat.digits 2 n = 1 :: Nat.digits 2 (n / 2) := by
      rw [Nat.digits_eq_cons_digits_div (by decide) (by omega), hn]
    rcases Nat.mod_two_eq_zero_or_one (n / 2) with hm | hm
    · refine ⟨1, n / 2 / 2, Nat.one_pos, by omega, fun c => ?_⟩
      rw [hd, bitRunLengths_cons, ite_eq_left rfl]
      rcases Nat.eq_zero_or_pos (n / 2) with h0 | h0
      · simp [h0, bitRunLengths_nil]
      · rw [Nat.digits_eq_cons_digits_div (by decide) h0.ne', hm, bitRunLengths_cons,
          ite_eq_right (by decide), ite_eq_right (by omega)]
    · obtain ⟨ℓ, q, hℓ, hq, h⟩ := ih (n / 2) (by omega) hm
      have h1 := Nat.two_pow_pos ℓ
      have h2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
      have h3 : 2 ^ (ℓ + 1 + 1) * q = 2 * (2 ^ (ℓ + 1) * q) := by ring
      refine ⟨ℓ + 1, q, by omega, by omega, fun c => ?_⟩
      rw [hd, bitRunLengths_cons, ite_eq_left rfl, h (c + 1), Nat.add_right_comm, Nat.add_assoc]

-- An odd `n` has a lowest run of `ℓ` ones; past it and one zero, its digits are those of `q`.
private theorem exists_low_binary_run_split {n : ℕ} (hn : n % 2 = 1) :
    ∃ ℓ q : ℕ, 0 < ℓ ∧ q < n ∧ n = 2 ^ ℓ - 1 + 2 ^ (ℓ + 1) * q ∧
      binaryRunLengths n = ℓ :: binaryRunLengths q := by
  obtain ⟨ℓ, q, hℓ, hnq, h⟩ := bitRunLengths_digits_of_mod_two_eq_one hn
  have h1 : 1 < 2 ^ ℓ := Nat.one_lt_two_pow (by omega)
  have h2 : q ≤ 2 ^ (ℓ + 1) * q := Nat.le_mul_of_pos_left q (by positivity)
  refine ⟨ℓ, q, hℓ, by omega, hnq, ?_⟩
  rw [binary_run_lengths_eq, binary_run_lengths_eq, h 0, Nat.zero_add]

-- If a term contributes, the two binomial arguments in its first factor agree.
-- Existence is equivalent to the divisibility condition on every run.
private theorem oddTerm_spec
    (m : ℕ) (hm : 0 < m) (n : ℕ) :
    (∀ k, OddTerm m n k → n + k = 2 ^ m * k) ∧
      ((∃ k, OddTerm m n k) ↔ ∀ ℓ ∈ binaryRunLengths n, m ∣ ℓ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨?_, ?_⟩
      · intro k h
        have hk := Nat.le_zero.mp (oddTerm_le h)
        simp [hk]
      · constructor
        · intro _
          simp [binary_run_lengths_eq, bitRunLengths_nil]
        · intro _
          exact ⟨0, by simp [OddTerm]⟩
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · let q := n / 2
        have hq : q < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
        have hnq : n = 2 * q := by dsimp [q]; omega
        obtain ⟨heq, hex⟩ := ih q hq
        have hruns : binaryRunLengths n = binaryRunLengths q := by
          rw [hnq, binaryRunLengths_two_mul]
        have hterm (k : ℕ) (h : OddTerm m n k) : ∃ k', k = 2 * k' ∧ OddTerm m q k' := by
          rw [hnq] at h
          have hk := oddTerm_even h
          refine ⟨k / 2, hk, (oddTerm_two_mul m q (k / 2)).mp ?_⟩
          simpa only [← hk] using h
        refine ⟨?_, ?_⟩
        · intro k hk
          obtain ⟨k', rfl, h⟩ := hterm k hk
          rw [hnq, ← Nat.mul_add, heq k' h]
          ac_rfl
        · rw [hruns, ← hex]
          exact ⟨fun ⟨k, h⟩ => by obtain ⟨q', _, z⟩ := hterm k h; exact ⟨q', z⟩,
            fun ⟨k, h⟩ => ⟨2 * k, hnq.symm ▸ (oddTerm_two_mul m q k).mpr h⟩⟩
      · obtain ⟨ℓ, q, hℓ, hq, hnq, hruns⟩ := exists_low_binary_run_split ho
        obtain ⟨heq, hex⟩ := ih q hq
        let p : ℕ := 2 ^ (ℓ + 1)
        let b : ℕ := 2 ^ ℓ - 1
        have hnq' : n = b + p * q := hnq
        have hterm (k : ℕ) (h : OddTerm m n k) :
            b + k % p = 2 ^ m * (k % p) ∧ OddTerm m q (k / p) := by
          have hb : k % p < 2 ^ ℓ := lowMaskBound (hnq ▸ h)
          apply (oddTerm_run_split m ℓ q (k / p) (k % p) hm hℓ hb).mp
          change OddTerm m (2 ^ ℓ - 1 + 2 ^ (ℓ + 1) * q) (k % p + p * (k / p))
          rwa [← hnq, Nat.mod_add_div]
        refine ⟨?_, ?_⟩
        · intro k hk
          obtain ⟨hlo, hhi⟩ := hterm k hk
          calc
            n + k = (b + p * q) + (k % p + p * (k / p)) := by rw [← hnq', Nat.mod_add_div]
            _ = (b + k % p) + p * (q + k / p) := by rw [Nat.mul_add]; ac_rfl
            _ = 2 ^ m * (k % p) + p * (2 ^ m * (k / p)) := by rw [hlo, heq _ hhi]
            _ = 2 ^ m * (k % p + p * (k / p)) := by rw [Nat.mul_add]; ac_rfl
            _ = 2 ^ m * k := by rw [Nat.mod_add_div]
        · rw [hruns]
          have hx : (∀ l ∈ ℓ :: binaryRunLengths q, m ∣ l) ↔
              m ∣ ℓ ∧ (∀ l ∈ binaryRunLengths q, m ∣ l) := by simp
          rw [hx, ← hex]
          constructor
          · rintro ⟨k, hk⟩
            obtain ⟨hlo, hhi⟩ := hterm k hk
            have hfactor := factor_eq_of_add_eq_mul hlo
            exact ⟨(Nat.pow_sub_one_dvd_pow_sub_one_iff (b := m) (c := ℓ) Nat.one_lt_two).mp
              ⟨k % p, hfactor.symm⟩, ⟨k / p, hhi⟩⟩
          · rintro ⟨hdiv, k, hhi⟩
            obtain ⟨a, ha⟩ : (2 ^ m - 1) ∣ b :=
              (Nat.pow_sub_one_dvd_pow_sub_one_iff (b := m) (c := ℓ) Nat.one_lt_two).mpr hdiv
            have hpos : 0 < 2 ^ m - 1 := Nat.sub_pos_of_lt
              (Nat.one_lt_pow (Nat.ne_of_gt hm) (by decide))
            have ha' : a < 2 ^ ℓ := by
              have hh := Nat.le_mul_of_pos_left a hpos
              have := pow_pos (by decide : 0 < (2 : ℕ)) ℓ
              change 2 ^ ℓ - 1 = _ at ha
              omega
            refine ⟨a + p * k, hnq.symm ▸ (oddTerm_run_split m ℓ q k a hm hℓ ha').mpr ?_⟩
            exact ⟨add_eq_mul_of_factor_eq ha.symm, hhi⟩

private theorem exists_pos_binary_run
    (n : ℕ) (hn : 0 < n) :
    ∃ ℓ ∈ binaryRunLengths n, 0 < ℓ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · let q := n / 2
      have hq : 0 < q := by dsimp [q]; omega
      have hl : q < n := Nat.div_lt_self hn (by decide)
      have he' : n = 2 * q := by dsimp [q]; omega
      rw [he', binaryRunLengths_two_mul]
      exact ih q hl hq
    · obtain ⟨ℓ, q, hℓ, _, _, hruns⟩ := exists_low_binary_run_split ho
      rw [hruns]
      exact ⟨ℓ, by simp, hℓ⟩

end sum_choose_two_pow_mul_mod_two_eq

open sum_choose_two_pow_mul_mod_two_two_pow_sub_one sum_choose_two_pow_mul_mod_two_eq in
/-- **Binomial parity sums detect run length divisibility.** For all natural numbers $m$ and $n$,
the sum
$$\sum_{k=0}^{n} \left( \binom{2^m k}{n + k} \binom{n}{k} \bmod 2 \right)$$
equals $1$ if every maximal run of $1$s in the binary expansion of $n$ has length divisible by
$m$, and $0$ otherwise.

The paper takes $m \ge 2$; the statement holds for every $m$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular Sequences*, INTEGERS 24 (2024), Article A73, Theorem 16. -/
public theorem sum_choose_two_pow_mul_mod_two_eq (m n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((2 ^ m * k).choose (n + k) * n.choose k) % 2 =
      if ∀ ℓ ∈ binaryRunLengths n, m ∣ ℓ then 1 else 0 := by
  classical
  by_cases hm : m = 0
  · subst m
    by_cases hn : n = 0
    · subst n
      simp [binary_run_lengths_eq, bitRunLengths_nil]
    · have hfail : ¬ ∀ ℓ ∈ binaryRunLengths n, 0 ∣ ℓ := by
        intro hz
        obtain ⟨ℓ, hℓ, hp⟩ := exists_pos_binary_run n (Nat.pos_of_ne_zero hn)
        exact (Nat.ne_of_gt hp) (Nat.zero_dvd.mp (hz ℓ hℓ))
      rw [ite_eq_right hfail]
      apply Finset.sum_eq_zero
      intro k _
      have hk : k < n + k := by omega
      rw [pow_zero, one_mul, Nat.choose_eq_zero_of_lt hk, zero_mul, Nat.zero_mod]
  · obtain ⟨hunique, hex⟩ := oddTerm_spec m (Nat.pos_of_ne_zero hm) n
    have hpos : 0 < 2 ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hm (by decide))
    exact sum_mod_two_eq_ite_of_mul_eq hpos _
      (fun k _ hk => factor_eq_of_add_eq_mul (hunique k hk))
      (hex.symm.trans ⟨fun ⟨k, hk⟩ => ⟨k, oddTerm_le hk, hk⟩, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩)

end MetaMathlibExt
