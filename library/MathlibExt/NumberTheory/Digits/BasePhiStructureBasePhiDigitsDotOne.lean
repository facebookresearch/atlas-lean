/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.Digits.BeattySetComplement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Digits.BasePhiConjugate

/-!
# The digit blocks `10 · 1` and `00 · 1` around the radix point

We prove `basePhi_digits_dot_one`: no base phi expansion of a natural number `N ≥ 1` has digits
`d_1 d_0 · d_{-1} = 10 · 1`, and a base phi expansion of `N ≥ 1` has digits
`d_1 d_0 · d_{-1} = 00 · 1` exactly when `N = 3 ⌊n φ⌋ + n + 1` for some integer `n ≥ 1`.

## Implementation notes

Write `ψ = 1 - φ` for the conjugate of the golden ratio, and split a base phi expansion `S` of `N`
into its positions `i ≥ 0` and its positions `i < 0`. By `BasePhiConjugate.pow_repr` there are
integers `A` and `B` such that the positions `i ≥ 0` have value `A + B φ` and conjugate value
`y = A + B ψ = A + B - B φ`. The positions `i < 0` have a value `x` with `0 ≤ x < 1`
(`bergman_value_lt`), so `N = A + B φ + x`, and `x - y = N - 2A - B` is an integer.

* The digit at `-1` bounds `x`: `x ≥ φ - 1 = φ ^ (-1)` if it is `1` (`value_pow_le_of_mem`), and
  `x < φ - 1` if it is `0` (`bergman_value_lt`).
* The digits at `1` and `0` bound `y`. Here `ψ ^ i` is `φ ^ (-i)` for even `i` and `-φ ^ (-i)`
  for odd `i`, and the positions `i ≥ a` of one parity add up to `∑ φ ^ (-i) < φ ^ (1 - a)`:
  their negatives are at least two apart, so they form a Bergman expansion below `1 - a`. Hence
  `-1 < y < φ - 2` when `d_1 d_0 = 10`, `φ - 1 < y < φ` when `d_1 d_0 = 01`, and
  `φ - 2 < y < φ - 1` when `d_1 d_0 = 00`.

For `10 · 1` these bounds put the integer `x - y` strictly between `1` and `2`, which is
impossible. For `00 · 1` they give `x - y = 1`, so `N = 2A + B + 1`, and `t = B φ - A - B = -y`
lies strictly between `0` and `2 - φ = φ ^ (-2)`. Then `(B - A) φ = A + t φ ^ 2` with
`0 < t φ ^ 2 < 1`; as `A + B φ = N - x > 0`, the integer `n = B - A` is at least `1`, and
`⌊n φ⌋ = A`, so `N = 3 ⌊n φ⌋ + n + 1`.

Conversely, let `N = 3a + n + 1` with `n ≥ 1` and `a = ⌊n φ⌋`. Since `n φ` is irrational,
`t₀ = (a + n) φ - 2a - n = (n φ - a)(2 - φ)` lies strictly between `0` and `2 - φ`. Suppose the
digits are not `00 · 1`. Then they are `10 · 0` (by the first part), `01 · 0` (no two adjacent
digits are `1`) or `00 · 0`, and the bounds give `x - y = 1 - c` with `c = 0`, `2` or `1`
respectively. Then `t - t₀ = (a - A)(2 φ - 1) + c (φ - 1)` lies strictly between `0` and `1`,
`-2` and `-1`, or `-1` and `0` respectively, and a case split on the integer `a - A` rules out
each.

## References

* [F. Michel Dekking, *Base phi representations and golden mean beta-expansions*
  (Theorem 5.1 and Remark 5.4)][dekking2019basephi]: Theorem 5.1 characterizes the block `00 · 1`,
  and Remark 5.4 shows that `d_1 d_0 = 10` forces `d_{-1} = 0`
* [F. Michel Dekking, *The Structure of Base Phi Expansions* (Proposition 1)][dekking2024basephi],
  which states both halves together, in the form the theorem follows
-/

open scoped goldenRatio

namespace MetaMathlibExt

namespace BasePhiDigitsDotOne

open BasePhiRepresentations (pow_add_prev bergman_value_lt value_pow_le_of_mem)

-- The golden ratio to the powers `-1`, `-2` and `-3`.
private theorem zpow_neg_one_two_three :
    φ ^ (-1 : ℤ) = φ - 1 ∧ φ ^ (-2 : ℤ) = 2 - φ ∧ φ ^ (-3 : ℤ) = 2 * φ - 3 := by
  have h₁ : φ ^ (-1 : ℤ) = φ - 1 := by
    rw [zpow_neg_one, Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  have h₂ := pow_add_prev (-1)
  have h₃ := pow_add_prev (-2)
  simp only [Int.reduceSub, Int.reduceAdd, zpow_zero] at h₂ h₃
  exact ⟨h₁, by linarith, by linarith⟩

-- Same-parity positions from `a` on contribute less than `φ ^ (1 - a)`: their negatives are two
-- apart, so they form a Bergman expansion below `1 - a`. This is the argument of the private
-- `parity_tail` of `MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiPropagationPrinciple`.
private theorem parity_sum_lt (T : Finset ℤ) (a : ℤ) (ha : ∀ i ∈ T, a ≤ i)
    (hp : ∀ i ∈ T, Even (i - a)) : ∑ i ∈ T, φ ^ (-i) < φ ^ (1 - a) := by
  have hb : IsBergmanExpansion (T.image (- ·)) := by
    intro i hi hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hj
    obtain ⟨u, hu⟩ := hp x hx
    obtain ⟨v, hv⟩ := hp y hy
    omega
  have h := bergman_value_lt hb (k := 1 - a) (by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    have := ha x hx
    omega)
  simpa only [basePhiValue, Finset.sum_image (fun x _ y _ h => neg_injective h)] using h

-- Odd powers of the conjugate are minus the matching negative powers of the golden ratio.
private theorem odd_pow_eq {j : ℤ} (hj : Odd j) : ψ ^ j = -φ ^ (-j) := by
  have hψ : ψ = -φ⁻¹ := by
    rw [Real.inv_goldenRatio]
    ring
  rw [hψ, hj.neg_zpow, inv_zpow, ← zpow_neg]

-- The conjugate sum of positions whose even members are at least `e` and odd members at least
-- `o` lies strictly between `-φ ^ (1 - o)` and `φ ^ (1 - e)`.
private theorem conj_tail_bounds (T : Finset ℤ) (e o : ℤ) (he : Even e) (ho : Odd o)
    (hTe : ∀ i ∈ T, Even i → e ≤ i) (hTo : ∀ i ∈ T, ¬ Even i → o ≤ i) :
    -φ ^ (1 - o) < ∑ i ∈ T, ψ ^ i ∧ ∑ i ∈ T, ψ ^ i < φ ^ (1 - e) := by
  classical
  have hsplit : ∑ i ∈ T, ψ ^ i =
      ∑ i ∈ T.filter Even, φ ^ (-i) - ∑ i ∈ T.filter (fun i => ¬ Even i), φ ^ (-i) := by
    rw [← Finset.sum_filter_add_sum_filter_not T Even, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i hi =>
        BasePhiConjugate.even_pow_eq (Finset.mem_filter.mp hi).2
    · exact Finset.sum_congr rfl fun i hi =>
        odd_pow_eq (Int.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2)
  have hE := parity_sum_lt (T.filter Even) e
    (fun i hi => hTe i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
    (fun i hi => (Finset.mem_filter.mp hi).2.sub he)
  have hO := parity_sum_lt (T.filter (fun i => ¬ Even i)) o
    (fun i hi => hTo i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
    (fun i hi => (Int.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2).sub_odd ho)
  have hE0 : 0 ≤ ∑ i ∈ T.filter Even, φ ^ (-i) :=
    Finset.sum_nonneg fun _ _ => (zpow_pos Real.goldenRatio_pos _).le
  have hO0 : 0 ≤ ∑ i ∈ T.filter (fun i => ¬ Even i), φ ^ (-i) :=
    Finset.sum_nonneg fun _ _ => (zpow_pos Real.goldenRatio_pos _).le
  rw [hsplit]
  constructor <;> linarith

-- Split a base phi expansion at the radix point. The positions `i ≥ 0` have value `A + Bφ` and
-- conjugate value `y = A + Bψ = A + B - Bφ`; the positions `i < 0` have value `x`. The bounds on
-- `y` follow the digits at positions `1` and `0`, and the bounds on `x` the digit at `-1`.
private theorem split_bounds (N : ℕ) (S : Finset ℤ) (hS : IsBasePhiExpansion N S) :
    ∃ A B : ℤ, ∃ x y : ℝ,
      (N : ℝ) = A + B * φ + x ∧ y = A + B - B * φ ∧
      0 ≤ x ∧ x < 1 ∧ ((-1 : ℤ) ∈ S → φ - 1 ≤ x) ∧ ((-1 : ℤ) ∉ S → x < φ - 1) ∧
      ((1 : ℤ) ∈ S → -1 < y ∧ y < φ - 2) ∧
      ((0 : ℤ) ∈ S → φ - 1 < y ∧ y < φ) ∧
      ((1 : ℤ) ∉ S → (0 : ℤ) ∉ S → φ - 2 < y ∧ y < φ - 1) := by
  classical
  obtain ⟨hpow1, hpow2, hpow3⟩ := zpow_neg_one_two_three
  set P := S.filter (fun i => 0 ≤ i) with hP
  set Q := S.filter (fun i => ¬ 0 ≤ i) with hQ
  choose a b hab using fun i => BasePhiConjugate.pow_repr i
  refine ⟨∑ i ∈ P, a i, ∑ i ∈ P, b i, basePhiValue Q, ∑ i ∈ P, ψ ^ i, ?_, ?_, ?_⟩
  · have hsplit := Finset.sum_filter_add_sum_filter_not S (fun i => 0 ≤ i) (fun i => φ ^ i)
    rw [← hS.2, basePhiValue, ← hsplit]
    have : ∑ i ∈ P, φ ^ i = ∑ i ∈ P, (a i : ℝ) + (∑ i ∈ P, (b i : ℝ)) * φ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hab i).1
    push_cast
    rw [this]
    rfl
  · have : ∑ i ∈ P, ψ ^ i = ∑ i ∈ P, (a i : ℝ) + (∑ i ∈ P, (b i : ℝ)) * ψ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hab i).2
    rw [this, ← Real.one_sub_goldenConj]
    push_cast
    ring
  have hQB : IsBergmanExpansion Q :=
    fun i hi hj => hS.1 i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  have hQneg : ∀ i ∈ Q, i < 0 := fun i hi => lt_of_not_ge (Finset.mem_filter.mp hi).2
  refine ⟨Finset.sum_nonneg fun _ _ => (zpow_pos Real.goldenRatio_pos _).le, ?_, ?_, ?_, ?_⟩
  · simpa using bergman_value_lt hQB (k := 0) hQneg
  · intro hm
    rw [← hpow1]
    exact value_pow_le_of_mem (Finset.mem_filter.mpr ⟨hm, by norm_num⟩)
  · intro hm
    rw [← hpow1]
    apply bergman_value_lt hQB
    intro i hi
    have h1 := hQneg i hi
    have h2 : i ≠ -1 := fun h => hm (h ▸ (Finset.mem_filter.mp hi).1)
    omega
  -- The conjugate sum of the positions `i ≥ 0`, split below and from `c`.
  have hcut (c : ℤ) : ∑ i ∈ P, ψ ^ i =
      ∑ i ∈ P.filter (· < c), ψ ^ i + ∑ i ∈ P.filter (fun i => ¬ i < c), ψ ^ i :=
    (Finset.sum_filter_add_sum_filter_not P (· < c) _).symm
  have hPmem (i : ℤ) : i ∈ P ↔ i ∈ S ∧ 0 ≤ i := by simp [hP]
  have htail (c : ℤ) := conj_tail_bounds (P.filter (fun i => ¬ i < c))
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    have h0 : (0 : ℤ) ∉ S := fun h0 => hS.1 0 h0 (by simpa using h1)
    have h2 : (2 : ℤ) ∉ S := by simpa using hS.1 1 h1
    have hlow : P.filter (· < 3) = {1} := by
      ext i
      simp only [Finset.mem_filter, hPmem, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hiS, hi0⟩, hi3⟩
        interval_cases i
        · exact absurd hiS h0
        · rfl
        · exact absurd hiS h2
      · rintro rfl
        exact ⟨⟨h1, by norm_num⟩, by norm_num⟩
    obtain ⟨hlo, hhi⟩ := htail 3 4 3 (by decide) (by decide)
      (fun i hi he => by
        have := (Finset.mem_filter.mp hi).2
        obtain ⟨k, hk⟩ := he
        omega)
      (fun i hi _ => by
        have := (Finset.mem_filter.mp hi).2
        omega)
    rw [show (1 : ℤ) - 3 = -2 by norm_num, hpow2] at hlo
    rw [show (1 : ℤ) - 4 = -3 by norm_num, hpow3] at hhi
    have hψ := Real.one_sub_goldenConj
    rw [hcut 3, hlow, Finset.sum_singleton, zpow_one]
    constructor <;> linarith
  · intro h0
    have h1 : (1 : ℤ) ∉ S := by simpa using hS.1 0 h0
    have hlow : P.filter (· < 2) = {0} := by
      ext i
      simp only [Finset.mem_filter, hPmem, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hiS, hi0⟩, hi2⟩
        interval_cases i
        · rfl
        · exact absurd hiS h1
      · rintro rfl
        exact ⟨⟨h0, le_refl _⟩, by norm_num⟩
    obtain ⟨hlo, hhi⟩ := htail 2 2 3 (by decide) (by decide)
      (fun i hi _ => by
        have := (Finset.mem_filter.mp hi).2
        omega)
      (fun i hi hne => by
        have := (Finset.mem_filter.mp hi).2
        have : i ≠ 2 := fun h => hne (h ▸ by decide)
        omega)
    rw [show (1 : ℤ) - 3 = -2 by norm_num, hpow2] at hlo
    rw [show (1 : ℤ) - 2 = -1 by norm_num, hpow1] at hhi
    rw [hcut 2, hlow, Finset.sum_singleton, zpow_zero]
    constructor <;> linarith
  · intro h1 h0
    have hlow : P.filter (· < 2) = ∅ := by
      ext i
      simp only [Finset.mem_filter, hPmem, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hiS, hi0⟩, hi2⟩
      interval_cases i
      · exact h0 hiS
      · exact h1 hiS
    obtain ⟨hlo, hhi⟩ := htail 2 2 3 (by decide) (by decide)
      (fun i hi _ => by
        have := (Finset.mem_filter.mp hi).2
        omega)
      (fun i hi hne => by
        have := (Finset.mem_filter.mp hi).2
        have : i ≠ 2 := fun h => hne (h ▸ by decide)
        omega)
    rw [show (1 : ℤ) - 3 = -2 by norm_num, hpow2] at hlo
    rw [show (1 : ℤ) - 2 = -1 by norm_num, hpow1] at hhi
    rw [hcut 2, hlow, Finset.sum_empty, zero_add]
    constructor <;> linarith

-- The digit block of length three starting at position `1`.
private theorem hasDigitBlock_three (S : Finset ℤ) (a b c : ℕ) :
    HasDigitBlock S 1 [a, b, c] ↔
      ((1 : ℤ) ∈ S ↔ a = 1) ∧ ((0 : ℤ) ∈ S ↔ b = 1) ∧ ((-1 : ℤ) ∈ S ↔ c = 1) := by
  simp only [HasDigitBlock, and_true]
  norm_num

end BasePhiDigitsDotOne

open BasePhiDigitsDotOne in
/-- **The digit blocks $10 \cdot 1$ and $00 \cdot 1$ around the radix point.** Let $\varphi$ be the
golden ratio, let $N \ge 1$ and let $S$ be a base phi expansion of $N$, with digits $d_i$
($d_i = 1$ if $i \in S$, else $d_i = 0$). Then $d_1 d_0 \cdot d_{-1} \ne 10 \cdot 1$, and
$d_1 d_0 \cdot d_{-1} = 00 \cdot 1$ if and only if $N = 3 \lfloor n \varphi \rfloor + n + 1$ for
some integer $n \ge 1$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Proposition 1 (`integers-2024-A24-prop-1`). -/
public theorem basePhi_digits_dot_one (N : ℕ) (hN : 1 ≤ N) (S : Finset ℤ)
    (hS : IsBasePhiExpansion N S) :
    ¬ HasDigitBlock S 1 [1, 0, 1] ∧
      (HasDigitBlock S 1 [0, 0, 1] ↔ (N : ℤ) ∈ beattySet 3 1 1) := by
  obtain ⟨A, B, x, y, hNx, hy, hx0, hx1, hxm, hxm', h1, h0, h00⟩ := split_bounds N S hS
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hsq := Real.goldenRatio_sq
  -- The difference `x - y` is the integer `N - 2A - B`.
  have hK : x - y = (N : ℝ) - 2 * A - B := by linarith
  have hno : ¬ ((1 : ℤ) ∈ S ∧ (0 : ℤ) ∉ S ∧ (-1 : ℤ) ∈ S) := by
    rintro ⟨hs1, -, hsm⟩
    obtain ⟨hyl, hyu⟩ := h1 hs1
    have hxl := hxm hsm
    have hlo : ((1 : ℤ) : ℝ) < ((N - 2 * A - B : ℤ) : ℝ) := by push_cast; linarith
    have hhi : ((N - 2 * A - B : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.mp hlo
    have := Int.cast_lt.mp hhi
    omega
  refine ⟨fun h => hno (by simpa [hasDigitBlock_three] using h), ?_⟩
  simp only [hasDigitBlock_three]
  norm_num
  constructor
  · rintro ⟨hs1, hs0, hsm⟩
    obtain ⟨hyl, hyu⟩ := h00 hs1 hs0
    have hxl := hxm hsm
    have hlo : ((0 : ℤ) : ℝ) < ((N - 2 * A - B : ℤ) : ℝ) := by push_cast; linarith
    have hhi : ((N - 2 * A - B : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
    have hK1 : (N : ℤ) - 2 * A - B = 1 := by
      have := Int.cast_lt.mp hlo
      have := Int.cast_lt.mp hhi
      omega
    have hK1' : (N : ℝ) - 2 * A - B = 1 := by exact_mod_cast hK1
    -- `t = Bφ - A - B = -y` lies strictly between `0` and `φ⁻² = 2 - φ`.
    have ht0 : 0 < (B : ℝ) * φ - A - B := by linarith
    have ht1 : (B : ℝ) * φ - A - B < 2 - φ := by linarith
    have hkey : ((B : ℝ) - A) * φ = A + ((B : ℝ) * φ - A - B) * φ ^ 2 := by
      linear_combination ((A : ℝ) - B * φ) * hsq
    have hfrac0 : 0 < ((B : ℝ) * φ - A - B) * φ ^ 2 := by positivity
    have hfrac1 : ((B : ℝ) * φ - A - B) * φ ^ 2 < 1 := by
      rw [hsq]
      nlinarith
    have hBA : 1 ≤ B - A := by
      by_contra hlt
      have hle : (B : ℝ) - A ≤ 0 := by
        have : B - A ≤ 0 := by omega
        exact_mod_cast this
      have hprod : ((B : ℝ) - A) * φ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle Real.goldenRatio_pos.le
      have hA : A ≤ -1 := by
        have : (A : ℝ) < 0 := by linarith
        have : A < 0 := by exact_mod_cast this
        omega
      have hB : (B : ℝ) ≤ -1 := by
        have : B ≤ -1 := by omega
        exact_mod_cast this
      have hA' : (A : ℝ) ≤ -1 := by exact_mod_cast hA
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    refine ⟨(B - A).toNat, by omega, ?_⟩
    have hcast : (((B - A).toNat : ℕ) : ℝ) = (B : ℝ) - A := by
      have : (((B - A).toNat : ℕ) : ℤ) = B - A := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hfloor : ⌊(((B - A).toNat : ℕ) : ℝ) * φ⌋ = A := by
      rw [Int.floor_eq_iff, hcast, hkey]
      constructor <;> linarith
    simp only [generalizedBeatty, hfloor]
    omega
  · rintro ⟨n, hn, hNn⟩
    simp only [generalizedBeatty] at hNn
    set a := ⌊(n : ℝ) * φ⌋ with ha
    have hf0 : (a : ℝ) < n * φ := lt_of_le_of_ne (Int.floor_le _)
      ((Real.goldenRatio_irrational.natCast_mul (by omega : n ≠ 0)).ne_int a).symm
    have hf1 : (n : ℝ) * φ < a + 1 := Int.lt_floor_add_one _
    have hident : ((a : ℝ) + n) * φ - 2 * a - n = ((n : ℝ) * φ - a) * (2 - φ) := by
      linear_combination (n : ℝ) * hsq
    have hu0 : 0 < ((a : ℝ) + n) * φ - 2 * a - n := by
      rw [hident]
      exact mul_pos (by linarith) (by linarith)
    have hu1 : ((a : ℝ) + n) * φ - 2 * a - n < 2 - φ := by
      rw [hident]
      nlinarith
    have hNa : (N : ℤ) = 3 * a + n + 1 := by linarith
    -- `u - u₀` for `u = Bφ - A - B` and `u₀ = (a + n)φ - 2a - n`, once `N = 2A + B + 1 - c`.
    have hu (c : ℤ) (hc : (N : ℤ) - 2 * A - B = 1 - c) :
        (B : ℝ) * φ - A - B - (((a : ℝ) + n) * φ - 2 * a - n) =
          ((a : ℝ) - A) * (2 * φ - 1) + c * (φ - 1) := by
      have hB : (B : ℝ) = 3 * a + n + c - 2 * A := by
        have : B = 3 * a + n + c - 2 * A := by omega
        exact_mod_cast this
      rw [hB]
      ring
    have hs1 : (1 : ℤ) ∉ S := by
      intro hs1
      have hs0 : (0 : ℤ) ∉ S := fun h0' => hS.1 0 h0' (by simpa using hs1)
      have hsm : (-1 : ℤ) ∉ S := fun hsm => hno ⟨hs1, hs0, hsm⟩
      obtain ⟨hyl, hyu⟩ := h1 hs1
      have hxl := hxm' hsm
      have hlo : ((0 : ℤ) : ℝ) < ((N - 2 * A - B : ℤ) : ℝ) := by push_cast; linarith
      have hhi : ((N - 2 * A - B : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
      have hc : (N : ℤ) - 2 * A - B = 1 - 0 := by
        have := Int.cast_lt.mp hlo
        have := Int.cast_lt.mp hhi
        omega
      have huu := hu 0 hc
      push_cast at huu
      rcases le_or_gt a A with hle | hlt
      · have : (a : ℝ) ≤ A := by exact_mod_cast hle
        nlinarith
      · have : (A : ℝ) + 1 ≤ a := by exact_mod_cast hlt
        nlinarith
    have hs0 : (0 : ℤ) ∉ S := by
      intro hs0
      have hsm : (-1 : ℤ) ∉ S := fun hsm => hS.1 (-1) hsm (by simpa using hs0)
      obtain ⟨hyl, hyu⟩ := h0 hs0
      have hxl := hxm' hsm
      have hlo : ((-2 : ℤ) : ℝ) < ((N - 2 * A - B : ℤ) : ℝ) := by push_cast; linarith
      have hhi : ((N - 2 * A - B : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
      have hc : (N : ℤ) - 2 * A - B = 1 - 2 := by
        have := Int.cast_lt.mp hlo
        have := Int.cast_lt.mp hhi
        omega
      have hc' : (N : ℝ) - 2 * A - B = -1 := by
        have : (N : ℤ) - 2 * A - B = -1 := by omega
        exact_mod_cast this
      have huu := hu 2 hc
      push_cast at huu
      rcases le_or_gt (A - 1) a with hle | hlt
      · have : (A : ℝ) - 1 ≤ a := by exact_mod_cast hle
        nlinarith
      · have : (a : ℝ) + 2 ≤ A := by
          have : a + 2 ≤ A := by omega
          exact_mod_cast this
        nlinarith
    refine ⟨hs1, hs0, ?_⟩
    by_contra hsm
    obtain ⟨hyl, hyu⟩ := h00 hs1 hs0
    have hxl := hxm' hsm
    have hlo : ((-1 : ℤ) : ℝ) < ((N - 2 * A - B : ℤ) : ℝ) := by push_cast; linarith
    have hhi : ((N - 2 * A - B : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hc : (N : ℤ) - 2 * A - B = 1 - 1 := by
      have := Int.cast_lt.mp hlo
      have := Int.cast_lt.mp hhi
      omega
    have hc' : (N : ℝ) - 2 * A - B = 0 := by
      have : (N : ℤ) - 2 * A - B = 0 := by omega
      exact_mod_cast this
    have huu := hu 1 hc
    push_cast at huu
    rcases le_or_gt A a with hle | hlt
    · have : (A : ℝ) ≤ a := by exact_mod_cast hle
      nlinarith
    · have : (a : ℝ) + 1 ≤ A := by exact_mod_cast hlt
      nlinarith

end MetaMathlibExt
