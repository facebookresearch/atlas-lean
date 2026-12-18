/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Non-adjacent form

A non-adjacent form (NAF) of an integer `a` is a signed binary expansion
`a = ∑ i ∈ range ds.length, ds[i] * 2 ^ i` whose digits lie in `{-1, 0, 1}` and no two of whose
adjacent digits are nonzero (`IsNAF`). Digit lists are read least significant digit first.

The right-to-left algorithm (`naf`) computes one: while `a ≠ 0`, it emits `0` if `a` is even and
otherwise the digit `d ∈ {-1, 1}` with `d ≡ a (mod 4)`, then replaces `a` by `(a - d) / 2`. Its
output is a NAF of `a`, whose last digit is nonzero when the list is nonempty (`isNAF_naf`). In
particular every integer has a NAF, and every nonzero integer, in particular every positive integer,
has one whose last digit is nonzero. Negating the digits of a NAF of `a` gives a NAF of `-a`
(`IsNAF.neg`). Subtracting the binary digits of a natural number `a` from those of `3 * a`
position by position, without carries, and dropping the least significant digit of the result
(`threeMulSubDigits`) also gives a NAF of `a`, the one the algorithm computes
(`isNAF_threeMulSubDigits`).

## Main definitions

* `IsNAF a ds`: the list `ds` is a non-adjacent form of the integer `a`.
* `naf a`: the right-to-left algorithm.
* `threeMulSubDigits a`: the signed expansion `((3a) - (a)) / 2` of a natural number `a`.

## Main statements

* `isNAF_naf`: the right-to-left algorithm outputs a NAF of its input, whose last digit is nonzero
  when the list is nonempty. In particular every integer has a NAF, and every nonzero integer, in
  particular every positive integer, has one whose last digit is nonzero.
* `IsNAF.neg`: negating every digit of a NAF of `a` gives a NAF of `-a`.
* `isNAF_threeMulSubDigits`: the signed expansion `((3a) - (a)) / 2` is a NAF of `a`, and it is
  the output of the right-to-left algorithm.

## References

* S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012),
  Chapter 11 (numbering of the author's version 2.0): Definition 11.1.1, Algorithm 6,
  Exercise 11.1.2, Lemma 11.1.4, Exercise 11.1.7 and Lemma 11.1.8.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Crypto.PublicKey.NonAdjacentForm

open Finset

/-! ### Signed binary expansions -/

-- The integer `∑ i ∈ range ds.length, ds[i] * 2 ^ i` that the digit list `ds` represents, least
-- significant digit first.
def value (ds : List ℤ) : ℤ :=
  ∑ i ∈ range ds.length, ds.getD i 0 * 2 ^ i

@[simp]
theorem value_nil : value [] = 0 := by
  simp [value]

@[simp]
theorem value_cons (d : ℤ) (ds : List ℤ) : value (d :: ds) = d + 2 * value ds := by
  simp only [value, List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero,
    pow_zero, mul_one, mul_sum]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

/-- **Non-adjacent form.** For an integer `a`, a list `ds` of integers, read least significant
digit first, is a non-adjacent form (NAF) of `a` if `a = ∑ i ∈ range ds.length, ds[i] * 2 ^ i`,
every digit lies in `{-1, 0, 1}`, and `ds[i] * ds[i + 1] = 0` whenever `i + 1 < ds.length`, so that
no two adjacent digits are nonzero. When the last digit is nonzero, the NAF has length
`ds.length`.

Source: S. D. Galbraith, *Mathematics of Public Key Cryptography*, Chapter 11 in the author's
version 2.0: Definition 11.1.1, for `a ≥ 1`. -/
def IsNAF (a : ℤ) (ds : List ℤ) : Prop :=
  value ds = a ∧ (∀ d ∈ ds, d ∈ ({-1, 0, 1} : Finset ℤ)) ∧ ds.IsChain fun x y => x * y = 0

instance (a : ℤ) (ds : List ℤ) : Decidable (IsNAF a ds) :=
  inferInstanceAs <| Decidable <|
    value ds = a ∧ (∀ d ∈ ds, d ∈ ({-1, 0, 1} : Finset ℤ)) ∧ ds.IsChain fun x y => x * y = 0

theorem isNAF_nil : IsNAF 0 [] := by
  simp [IsNAF]

theorem isNAF_cons_iff {a d : ℤ} {ds : List ℤ} :
    IsNAF a (d :: ds) ↔ d + 2 * value ds = a ∧ d ∈ ({-1, 0, 1} : Finset ℤ) ∧
      (∀ e ∈ ds.head?, d * e = 0) ∧ IsNAF (value ds) ds := by
  simp only [IsNAF, value_cons, List.mem_cons, forall_eq_or_imp, List.isChain_cons]
  tauto

/-- **Negating a non-adjacent form.** If a list `ds` of integers is a non-adjacent form of an
integer `a`, then negating each of its digits gives a non-adjacent form of `-a`.

Source: S. D. Galbraith, *Mathematics of Public Key Cryptography*, Chapter 11 in the author's
version 2.0: Exercise 11.1.7. -/
theorem IsNAF.neg {a : ℤ} {ds : List ℤ} (h : IsNAF a ds) : IsNAF (-a) (ds.map Neg.neg) := by
  induction ds generalizing a with
  | nil =>
    obtain ⟨hv, -, -⟩ := h
    subst hv
    simp [IsNAF]
  | cons d ds ih =>
    obtain ⟨hv, hd, hhead, hds⟩ := isNAF_cons_iff.mp h
    refine isNAF_cons_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [(ih hds).1]
      linarith
    · simp only [mem_insert, mem_singleton] at hd ⊢
      omega
    · intro e he
      cases ds with
      | nil => simp at he
      | cons x xs =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he
        subst he
        simpa using hhead x rfl
    · simpa [(ih hds).1] using ih hds

/-! ### The right-to-left algorithm -/

-- The digit that the right-to-left algorithm emits for `a`: `0` if `a` is even, and otherwise
-- the digit `1` or `-1` that is congruent to `a` modulo `4`.
def nafDigit (a : ℤ) : ℤ :=
  if a % 2 = 0 then 0 else if a % 4 = 1 then 1 else -1

theorem natAbs_sub_nafDigit_div_two_lt {a : ℤ} (h : a ≠ 0) :
    ((a - nafDigit a) / 2).natAbs < a.natAbs := by
  unfold nafDigit
  split_ifs <;> omega

-- The right-to-left algorithm: `naf a` lists the digits it emits for `a`, least significant first.
def naf (a : ℤ) : List ℤ :=
  if h : a = 0 then [] else nafDigit a :: naf ((a - nafDigit a) / 2)
termination_by a.natAbs
decreasing_by exact natAbs_sub_nafDigit_div_two_lt h

@[simp]
theorem naf_zero : naf 0 = [] := by
  rw [naf]
  simp

theorem naf_of_ne_zero {a : ℤ} (h : a ≠ 0) :
    naf a = nafDigit a :: naf ((a - nafDigit a) / 2) := by
  rw [naf]
  simp [h]

theorem nafDigit_add_two_mul (a : ℤ) : nafDigit a + 2 * ((a - nafDigit a) / 2) = a := by
  unfold nafDigit
  split_ifs <;> omega

theorem nafDigit_mem (a : ℤ) : nafDigit a ∈ ({-1, 0, 1} : Finset ℤ) := by
  unfold nafDigit
  split_ifs <;> simp

theorem nafDigit_of_emod_two_eq_zero {a : ℤ} (h : a % 2 = 0) : nafDigit a = 0 := by
  simp [nafDigit, h]

/- After an odd `a`, the algorithm continues with an even number, so it emits `0` next. -/
theorem nafDigit_sub_nafDigit_div_two {a : ℤ} (h : nafDigit a ≠ 0) :
    nafDigit ((a - nafDigit a) / 2) = 0 := by
  have h4 : (a - nafDigit a) % 4 = 0 := by
    unfold nafDigit at h ⊢
    split_ifs at h ⊢ <;> omega
  exact nafDigit_of_emod_two_eq_zero (by omega)

/-- **The right-to-left algorithm computes a non-adjacent form.** For an integer `a`, the
right-to-left algorithm stops when `a = 0`; otherwise it emits a digit `d`, namely `0` if `a` is
even and the `d ∈ {-1, 1}` with `d ≡ a (mod 4)` if `a` is odd, and continues with `(a - d) / 2`.
For every integer `a`, the list `naf a` of the digits it emits, least significant first, is a
non-adjacent form of `a`, and its last digit is nonzero when the list is nonempty. In particular
every integer has a non-adjacent form, and every nonzero integer, in particular every positive
integer, has one whose last digit is nonzero.

Source: S. D. Galbraith, *Mathematics of Public Key Cryptography*, Chapter 11 in the author's
version 2.0: Algorithm 6 (the algorithm, for `a ≥ 1`) and Exercise 11.1.2 (its output is a
non-adjacent form). -/
theorem isNAF_naf (a : ℤ) : IsNAF a (naf a) ∧ ∀ h : naf a ≠ [], (naf a).getLast h ≠ 0 := by
  induction a using naf.induct with
  | case1 => simp [IsNAF]
  | case2 a ha ih =>
    obtain ⟨⟨hv, hmem, hchain⟩, hlast⟩ := ih
    rw [naf_of_ne_zero ha]
    refine ⟨isNAF_cons_iff.mpr ⟨?_, nafDigit_mem a, ?_, ?_⟩, ?_⟩
    · rw [hv]
      exact nafDigit_add_two_mul a
    · intro e he
      by_cases hd : nafDigit a = 0
      · simp [hd]
      · by_cases h0 : (a - nafDigit a) / 2 = 0
        · simp [h0] at he
        · rw [naf_of_ne_zero h0] at he
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
          rw [← he, nafDigit_sub_nafDigit_div_two hd, mul_zero]
    · rw [hv]
      exact ⟨hv, hmem, hchain⟩
    · intro _
      by_cases h0 : naf ((a - nafDigit a) / 2) = []
      · have hv0 : (a - nafDigit a) / 2 = 0 := by simpa [h0] using hv.symm
        have := nafDigit_add_two_mul a
        simp only [h0, List.getLast_singleton]
        omega
      · rw [List.getLast_cons h0]
        exact hlast h0

/-! ### Uniqueness, used to identify the two constructions -/

/- A digit list with digits in `{-1, 0, 1}`, value `0` and a nonzero last digit is empty. -/
private theorem eq_nil_of_value_eq_zero {ds : List ℤ} (hmem : ∀ d ∈ ds, d ∈ ({-1, 0, 1} : Finset ℤ))
    (hv : value ds = 0) (hlast : ∀ h : ds ≠ [], ds.getLast h ≠ 0) : ds = [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    exfalso
    rw [value_cons] at hv
    have hd := hmem d (List.mem_cons_self ..)
    simp only [mem_insert, mem_singleton] at hd
    have hd0 : d = 0 := by omega
    have hds : ds = [] := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) (by omega)
      fun h => by simpa [List.getLast_cons h] using hlast (List.cons_ne_nil _ _)
    subst hd0 hds
    exact hlast (List.cons_ne_nil _ _) rfl

/- The value of a digit list whose first digit, if any, is `0` is even. -/
private theorem value_emod_two_eq_zero {ds : List ℤ} (h : ∀ e ∈ ds.head?, e = 0) :
    value ds % 2 = 0 := by
  cases ds with
  | nil => simp
  | cons e es =>
    rw [h e rfl, value_cons]
    omega

-- Two non-adjacent forms of the same integer, each empty or with a nonzero last digit, are equal
-- (Galbraith, Lemma 11.1.8).
theorem eq_of_isNAF {a : ℤ} {ds es : List ℤ} (hd : IsNAF a ds) (he : IsNAF a es)
    (hdl : ∀ h : ds ≠ [], ds.getLast h ≠ 0) (hel : ∀ h : es ≠ [], es.getLast h ≠ 0) :
    ds = es := by
  induction ds generalizing a es with
  | nil =>
    have ha : a = 0 := by simpa [IsNAF] using hd.1.symm
    exact (eq_nil_of_value_eq_zero he.2.1 (he.1.trans ha) hel).symm
  | cons d ds ih =>
    cases es with
    | nil =>
      have ha : a = 0 := by simpa [IsNAF] using he.1.symm
      exact eq_nil_of_value_eq_zero hd.2.1 (hd.1.trans ha) hdl
    | cons e es =>
      obtain ⟨hdv, hdm, hdh, hds⟩ := isNAF_cons_iff.mp hd
      obtain ⟨hev, hem, heh, hes⟩ := isNAF_cons_iff.mp he
      simp only [mem_insert, mem_singleton] at hdm hem
      have hd2 : d = 0 ∨ value ds % 2 = 0 := by
        by_cases hd0 : d = 0
        · exact Or.inl hd0
        · refine Or.inr (value_emod_two_eq_zero fun x hx => ?_)
          have := hdh x hx
          simpa [hd0] using this
      have he2 : e = 0 ∨ value es % 2 = 0 := by
        by_cases he0 : e = 0
        · exact Or.inl he0
        · refine Or.inr (value_emod_two_eq_zero fun x hx => ?_)
          have := heh x hx
          simpa [he0] using this
      have hde : d = e := by omega
      subst hde
      have hvv : value ds = value es := by omega
      rw [ih hds (hvv ▸ hes)
        (fun h => by simpa [List.getLast_cons h] using hdl (List.cons_ne_nil _ _))
        (fun h => by simpa [List.getLast_cons h] using hel (List.cons_ne_nil _ _))]

/-! ### The signed expansion `((3a) - (a)) / 2` -/

-- The signed expansion `((3a) - (a)) / 2` of a natural number `a`: the binary digits of `a`, read
-- as `0` beyond its most significant digit, subtracted from those of `3 * a` position by
-- position, without carries, with the least significant digit of the result dropped.
def threeMulSubDigits (a : ℕ) : List ℤ :=
  ((List.range (Nat.digits 2 (3 * a)).length).map fun i =>
    ((Nat.digits 2 (3 * a)).getD i 0 : ℤ) - ((Nat.digits 2 a).getD i 0 : ℤ)).tail

/- The digitwise difference of the binary expansions of `3 * a` and `a` at position `i`. -/
private def bitDiff (a i : ℕ) : ℤ :=
  ((3 * a / 2 ^ i % 2 : ℕ) : ℤ) - ((a / 2 ^ i % 2 : ℕ) : ℤ)

private theorem threeMulSubDigits_eq (a : ℕ) :
    threeMulSubDigits a =
      (List.range ((Nat.digits 2 (3 * a)).length - 1)).map fun i => bitDiff a (i + 1) := by
  unfold threeMulSubDigits
  rcases h : (Nat.digits 2 (3 * a)).length with _ | m
  · simp
  · rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map, Nat.add_sub_cancel]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, bitDiff,
      Nat.getD_digits _ _ (le_refl 2)]

private theorem length_threeMulSubDigits (a : ℕ) :
    (threeMulSubDigits a).length = (Nat.digits 2 (3 * a)).length - 1 := by
  simp [threeMulSubDigits_eq]

private theorem getElem_threeMulSubDigits (a i : ℕ) (h : i < (threeMulSubDigits a).length) :
    (threeMulSubDigits a)[i] = bitDiff a (i + 1) := by
  simp [threeMulSubDigits_eq]

/- The binary digits of `x` below position `m` add up to `x % 2 ^ m`. -/
private theorem sum_bits (x m : ℕ) : ∑ i ∈ range m, x / 2 ^ i % 2 * 2 ^ i = x % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ]
    ring

private theorem value_map_range (f : ℕ → ℤ) (m : ℕ) :
    value ((List.range m).map f) = ∑ i ∈ range m, f i * 2 ^ i := by
  unfold value
  rw [List.length_map, List.length_range]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < m := mem_range.mp hi
  simp [List.getD_eq_getElem?_getD, hi']

private theorem value_threeMulSubDigits (a : ℕ) : value (threeMulSubDigits a) = a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [threeMulSubDigits]
  have hlt : 3 * a < 2 ^ (Nat.digits 2 (3 * a)).length :=
    Nat.lt_base_pow_length_digits (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m, (Nat.digits 2 (3 * a)).length = m + 1 := by
    rcases h : (Nat.digits 2 (3 * a)).length with _ | m
    · rw [h] at hlt
      omega
    · exact ⟨m, rfl⟩
  rw [hm] at hlt
  rw [threeMulSubDigits_eq, hm, Nat.add_sub_cancel, value_map_range]
  have h3 : (∑ i ∈ range (m + 1), ((3 * a / 2 ^ i % 2 : ℕ) : ℤ) * 2 ^ i) = 3 * a := by
    have := congrArg (Nat.cast : ℕ → ℤ) ((sum_bits (3 * a) (m + 1)).trans (Nat.mod_eq_of_lt hlt))
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have h1 : (∑ i ∈ range (m + 1), ((a / 2 ^ i % 2 : ℕ) : ℤ) * 2 ^ i) = a := by
    have := congrArg (Nat.cast : ℕ → ℤ)
      ((sum_bits a (m + 1)).trans (Nat.mod_eq_of_lt (by omega)))
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have key : ∑ i ∈ range (m + 1), bitDiff a i * 2 ^ i = 2 * a := by
    simp only [bitDiff, sub_mul, sum_sub_distrib, h3, h1]
    ring
  have h0 : bitDiff a 0 = 0 := by
    simp only [bitDiff, pow_zero, Nat.div_one]
    omega
  rw [sum_range_succ', h0, zero_mul, add_zero] at key
  have hs : ∑ i ∈ range m, bitDiff a (i + 1) * 2 ^ (i + 1) =
      2 * ∑ i ∈ range m, bitDiff a (i + 1) * 2 ^ i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hs] at key
  linarith

/- The digits of `3 * x` and `x` of weights `N` and `2 * N` differ in at most one of the two
places: they depend only on `x / N` modulo `4` and on the carry `3 * (x % N) / N ∈ {0, 1, 2}` into
the digit of weight `N`. -/
private theorem bits_mul_bits (x N : ℕ) (hN : 0 < N) :
    (((3 * x / N % 2 : ℕ) : ℤ) - ((x / N % 2 : ℕ) : ℤ)) *
      (((3 * x / (N * 2) % 2 : ℕ) : ℤ) - ((x / (N * 2) % 2 : ℕ) : ℤ)) = 0 := by
  have h1 : 3 * x / N = 3 * (x % N) / N + 3 * (x / N) := by
    rw [← Nat.add_mul_div_left _ _ hN]
    congr 1
    conv_lhs => rw [← Nat.div_add_mod x N]
    ring
  have h2 : 3 * (x % N) / N < 3 := by
    rw [Nat.div_lt_iff_lt_mul hN]
    have := Nat.mod_lt x hN
    omega
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1]
  generalize x / N = u
  generalize 3 * (x % N) / N = c at h2 ⊢
  rcases (by omega : (c + 3 * u) % 2 = u % 2 ∨ (c + 3 * u) / 2 % 2 = u / 2 % 2) with h | h
  · rw [h, sub_self, zero_mul]
  · rw [h, sub_self, mul_zero]

private theorem bitDiff_mul_bitDiff (a i : ℕ) : bitDiff a i * bitDiff a (i + 1) = 0 := by
  have := bits_mul_bits a (2 ^ i) (by positivity)
  rwa [bitDiff, bitDiff, pow_succ]

private theorem bitDiff_mem (a i : ℕ) : bitDiff a i ∈ ({-1, 0, 1} : Finset ℤ) := by
  unfold bitDiff
  generalize 3 * a / 2 ^ i = p
  generalize a / 2 ^ i = q
  simp only [mem_insert, mem_singleton]
  omega

/- The last digit of `((3a) - (a)) / 2` is `1`: the most significant binary digit of `3 * a` sits
above every binary digit of `a`. -/
private theorem getLast_threeMulSubDigits (a : ℕ) (h : threeMulSubDigits a ≠ []) :
    (threeMulSubDigits a).getLast h = 1 := by
  have hlen := length_threeMulSubDigits a
  have hpos : 0 < (threeMulSubDigits a).length := List.length_pos_iff.mpr h
  rw [List.getLast_eq_getElem, getElem_threeMulSubDigits]
  obtain ⟨n, hn⟩ : ∃ n, (Nat.digits 2 (3 * a)).length = n + 2 :=
    ⟨(Nat.digits 2 (3 * a)).length - 2, by omega⟩
  have hidx : (threeMulSubDigits a).length - 1 + 1 = n + 1 := by omega
  rw [hidx, bitDiff]
  have ha : 3 * a ≠ 0 := by
    intro h0
    rw [h0, Nat.digits_zero] at hn
    simp at hn
  have hlt : 3 * a < 2 ^ (n + 2) := hn ▸ Nat.lt_base_pow_length_digits (by norm_num)
  have hle : 2 ^ (n + 2) ≤ 2 * (3 * a) :=
    hn ▸ Nat.base_pow_length_digits_le 2 (3 * a) (by norm_num) ha
  rw [pow_succ] at hlt hle
  have hP : 0 < 2 ^ (n + 1) := by positivity
  generalize 2 ^ (n + 1) = P at hlt hle hP ⊢
  have h3 : 3 * a / P = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h1 : a / P = 0 := Nat.div_eq_of_lt (by omega)
  rw [h3, h1]
  norm_num

/-- **The signed expansion `((3a) - (a)) / 2` is a non-adjacent form.** For a natural number `a`,
subtract the binary digits of `a`, read as `0` beyond its most significant digit, from the
binary digits of `3 * a` position by position, without carries, and drop the least significant
digit of the result. The list `threeMulSubDigits a` so obtained, least significant digit first,
is a non-adjacent form of `a`, and it is the list `naf a` of the digits that the right-to-left
algorithm emits for `a` (`isNAF_naf`).

Source: S. D. Galbraith, *Mathematics of Public Key Cryptography*, Chapter 11 in the author's
version 2.0: Lemma 11.1.4 and the paragraph before it (a non-adjacent form of `a`, for `a ≥ 1`);
the equality with the output of the right-to-left algorithm follows from the uniqueness of the
non-adjacent form (Lemma 11.1.8). -/
theorem isNAF_threeMulSubDigits (a : ℕ) :
    IsNAF a (threeMulSubDigits a) ∧ threeMulSubDigits a = naf a := by
  have hNAF : IsNAF a (threeMulSubDigits a) := by
    refine ⟨value_threeMulSubDigits a, fun d hd => ?_, ?_⟩
    · rw [threeMulSubDigits_eq, List.mem_map] at hd
      obtain ⟨i, -, rfl⟩ := hd
      exact bitDiff_mem a (i + 1)
    · rw [List.isChain_iff_getElem]
      intro i hi
      rw [getElem_threeMulSubDigits, getElem_threeMulSubDigits]
      exact bitDiff_mul_bitDiff a (i + 1)
  refine ⟨hNAF, eq_of_isNAF hNAF (isNAF_naf a).1 (fun h => ?_) (isNAF_naf a).2⟩
  rw [getLast_threeMulSubDigits a h]
  exact one_ne_zero

end Cslib.Crypto.PublicKey.NonAdjacentForm
