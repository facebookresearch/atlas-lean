/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt

/-! # Digital binomial theorem (carry-free expansion)
-/

/-- **Binary digit sum.** For a natural number $n$, the binary digit sum $s(n)$ is the sum of the
digits of $n$ in base $2$, that is, the number of ones in the binary expansion of $n$. -/
def binDigitSum (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- **Binary digit sum of zero.** The binary digit sum of $0$ is $0$. -/
@[simp]
theorem binDigitSum_zero : binDigitSum 0 = 0 := by
  simp [binDigitSum, Nat.digits_zero]

private theorem binDigitSum_rec (n : ℕ) (hn : n ≠ 0) :
    binDigitSum n = n % 2 + binDigitSum (n / 2) := by
  unfold binDigitSum
  rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn), List.sum_cons]

/-- **Binary digit sum of an even number.** For every natural number $k$, the binary digit sum of
$2k$ equals the binary digit sum of $k$: doubling appends the binary digit $0$. -/
@[simp]
theorem binDigitSum_two_mul (k : ℕ) : binDigitSum (2 * k) = binDigitSum k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [binDigitSum_rec _ (by omega), show (2 * k) % 2 = 0 by omega,
      show (2 * k) / 2 = k by omega, Nat.zero_add]

/-- **Binary digit sum of an odd number.** For every natural number $k$, the binary digit sum of
$2k + 1$ is one more than the binary digit sum of $k$: the binary expansion of $2k + 1$ is that
of $k$ followed by the digit $1$. -/
@[simp]
theorem binDigitSum_two_mul_add_one (k : ℕ) :
    binDigitSum (2 * k + 1) = binDigitSum k + 1 := by
  rw [binDigitSum_rec _ (by omega), show (2 * k + 1) % 2 = 1 by omega,
    show (2 * k + 1) / 2 = k by omega]
  omega

/-- **Binary digit sum of one.** The binary digit sum of $1$ is $1$. -/
@[simp]
theorem binDigitSum_one : binDigitSum 1 = 1 := by
  simpa using binDigitSum_two_mul_add_one 0

private theorem binDigitSum_succ_le (u : ℕ) :
    binDigitSum (u + 1) ≤ binDigitSum u + 1 := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    obtain ⟨t, rfl | rfl⟩ : ∃ t, u = 2 * t ∨ u = 2 * t + 1 := ⟨u / 2, by omega⟩
    · rw [binDigitSum_two_mul_add_one, binDigitSum_two_mul]
    · have he : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      rw [he, binDigitSum_two_mul, binDigitSum_two_mul_add_one]
      have iht := ih t (by omega)
      omega

private theorem binDigitSum_add_le (n a b : ℕ) (hab : a + b = n) :
    binDigitSum n ≤ binDigitSum a + binDigitSum b := by
  revert a b hab
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    rcases eq_or_ne n 0 with hn0 | hn0
    · subst hn0
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp [binDigitSum_zero]
    · obtain ⟨r, rfl | rfl⟩ : ∃ t, a = 2 * t ∨ a = 2 * t + 1 := ⟨a / 2, by omega⟩
      · obtain ⟨t, rfl | rfl⟩ : ∃ t, b = 2 * t ∨ b = 2 * t + 1 := ⟨b / 2, by omega⟩
        · subst hab
          have hn : 2 * r + 2 * t = 2 * (r + t) := by omega
          rw [hn, binDigitSum_two_mul, binDigitSum_two_mul, binDigitSum_two_mul]
          exact ih _ (by omega) _ _ rfl
        · subst hab
          have hn : 2 * r + (2 * t + 1) = 2 * (r + t) + 1 := by omega
          rw [hn, binDigitSum_two_mul_add_one, binDigitSum_two_mul,
            binDigitSum_two_mul_add_one]
          have h := ih (r + t) (by omega) r t rfl
          omega
      · obtain ⟨t, rfl | rfl⟩ : ∃ t, b = 2 * t ∨ b = 2 * t + 1 := ⟨b / 2, by omega⟩
        · subst hab
          have hn : (2 * r + 1) + 2 * t = 2 * (r + t) + 1 := by omega
          rw [hn, binDigitSum_two_mul_add_one, binDigitSum_two_mul_add_one,
            binDigitSum_two_mul]
          have h := ih (r + t) (by omega) r t rfl
          omega
        · subst hab
          have hn : (2 * r + 1) + (2 * t + 1) = 2 * (r + t + 1) := by omega
          rw [hn, binDigitSum_two_mul, binDigitSum_two_mul_add_one,
            binDigitSum_two_mul_add_one]
          have h := ih (r + t) (by omega) r t rfl
          have hs := binDigitSum_succ_le (r + t)
          omega

private theorem transfer_even (k j : ℕ) (hjk : j ≤ k) :
    (binDigitSum (2 * j) + binDigitSum (2 * k - 2 * j) = binDigitSum (2 * k)) ↔
    (binDigitSum j + binDigitSum (k - j) = binDigitSum k) := by
  have hsub : 2 * k - 2 * j = 2 * (k - j) := by omega
  rw [binDigitSum_two_mul, hsub, binDigitSum_two_mul, binDigitSum_two_mul]

private theorem transfer_odd_lo (k j : ℕ) (hjk : j ≤ k) :
    (binDigitSum (2 * j) + binDigitSum (2 * k + 1 - 2 * j) =
      binDigitSum (2 * k + 1)) ↔
    (binDigitSum j + binDigitSum (k - j) = binDigitSum k) := by
  have hsub : 2 * k + 1 - 2 * j = 2 * (k - j) + 1 := by omega
  rw [binDigitSum_two_mul, hsub, binDigitSum_two_mul_add_one,
    binDigitSum_two_mul_add_one]
  constructor <;> intro h <;> omega

private theorem transfer_odd_hi (k j : ℕ) (hjk : j ≤ k) :
    (binDigitSum (2 * j + 1) + binDigitSum (2 * k + 1 - (2 * j + 1)) =
      binDigitSum (2 * k + 1)) ↔
    (binDigitSum j + binDigitSum (k - j) = binDigitSum k) := by
  have hsub : 2 * k + 1 - (2 * j + 1) = 2 * (k - j) := by omega
  rw [binDigitSum_two_mul_add_one, hsub, binDigitSum_two_mul,
    binDigitSum_two_mul_add_one]
  constructor <;> intro h <;> omega

private theorem odd_not_mem_even (k m : ℕ) (hm : m ≤ 2 * k) (hodd : Odd m) :
    ¬ (binDigitSum m + binDigitSum (2 * k - m) = binDigitSum (2 * k)) := by
  obtain ⟨r, rfl⟩ := hodd
  have h1 : binDigitSum (2 * r + 1) = binDigitSum r + 1 :=
    binDigitSum_two_mul_add_one r
  have hsub : 2 * k - (2 * r + 1) = 2 * (k - r - 1) + 1 := by omega
  have h2 : binDigitSum (2 * k - (2 * r + 1)) = binDigitSum (k - r - 1) + 1 := by
    rw [hsub, binDigitSum_two_mul_add_one]
  have h3 : binDigitSum (2 * k) = binDigitSum k := binDigitSum_two_mul k
  have hsplit : r + ((k - r - 1) + 1) = k := by omega
  have hle := binDigitSum_add_le k r ((k - r - 1) + 1) hsplit
  have hs := binDigitSum_succ_le (k - r - 1)
  rw [h1, h2, h3]
  intro hcon
  omega

/-- **Reindexing the carry-free set along `j ↦ 2 * j + c`.** Let $s(m)$ denote the binary digit
sum and let $c \le d \le 1$. Summing $x^{s(m)} y^{s(2k + d - m)}$ over the image of
$\{j \le k : s(j) + s(k - j) = s(k)\}$ under $j \mapsto 2j + c$ gives $x^c y^{d - c}$ times the
sum of $x^{s(j)} y^{s(k - j)}$ over that set, in any commutative semiring. -/
private theorem sum_image_two_mul_add {R : Type*} [CommSemiring R] (x y : R) (k c d : ℕ)
    (hcd : c ≤ d) (hd : d ≤ 1) :
    ∑ m ∈ Finset.image (fun j => 2 * j + c)
        (Finset.filter
          (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
          (Finset.range (k + 1))),
        x ^ binDigitSum m * y ^ binDigitSum (2 * k + d - m) =
      x ^ c * y ^ (d - c) *
        ∑ j ∈ Finset.filter
          (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
          (Finset.range (k + 1)),
          x ^ binDigitSum j * y ^ binDigitSum (k - j) := by
  have hinj : ∀ a b : ℕ, 2 * a + c = 2 * b + c → a = b := by omega
  rw [Finset.sum_image fun a _ b _ h => hinj a b h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hdig : ∀ t e, e ≤ 1 → binDigitSum (2 * t + e) = binDigitSum t + e := by
    intro t e he
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> simp
  have hsub : 2 * k + d - (2 * j + c) = 2 * (k - j) + (d - c) := by omega
  rw [hsub, hdig j c (by omega), hdig (k - j) (d - c) (by omega), pow_add, pow_add]
  ring

/--
**Digital binomial theorem over a commutative semiring.** Let $s(m)$ denote the binary digit sum
of a natural number $m$. For every natural number $n$ and all elements $x$, $y$ of a commutative
semiring, $(x + y)^{s(n)}$ equals the sum of $x^{s(m)} y^{s(n - m)}$ over all $m$ with
$0 \le m \le n$ and $s(m) + s(n - m) = s(n)$.
-/
theorem digital_binomial_theorem_general
    (n : ℕ) {R : Type*} [CommSemiring R] (x y : R) :
    (x + y) ^ binDigitSum n =
      ∑ m ∈ Finset.filter
        (fun m => binDigitSum m + binDigitSum (n - m) = binDigitSum n)
        (Finset.range (n + 1)),
        x ^ binDigitSum m * y ^ binDigitSum (n - m) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [binDigitSum_zero, pow_zero]
      have hset : Finset.filter
          (fun m => binDigitSum m + binDigitSum (0 - m) = 0)
          (Finset.range (0 + 1)) = {0} := by decide
      rw [hset, Finset.sum_singleton]
      simp [binDigitSum_zero]
    · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
      · -- even case: doubling reindexes the carry-free set for `k`
        have ihk := ih k (by omega)
        have hpow : (x + y) ^ binDigitSum (2 * k) = (x + y) ^ binDigitSum k := by
          rw [binDigitSum_two_mul]
        have hset : Finset.filter
              (fun m => binDigitSum m + binDigitSum (2 * k - m) = binDigitSum (2 * k))
              (Finset.range (2 * k + 1)) =
              Finset.image (fun j => 2 * j)
                (Finset.filter
                  (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
                  (Finset.range (k + 1))) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨hmem, hmcond⟩
            obtain ⟨j, rfl | rfl⟩ : ∃ t, m = 2 * t ∨ m = 2 * t + 1 :=
              ⟨m / 2, by omega⟩
            · exact ⟨j, ⟨by omega, (transfer_even k j (by omega)).mp hmcond⟩, rfl⟩
            · exact absurd hmcond (odd_not_mem_even k _ (by omega) ⟨j, rfl⟩)
          · rintro ⟨j, ⟨hjmem, hjcond⟩, rfl⟩
            exact ⟨by omega, (transfer_even k j (by omega)).mpr hjcond⟩
        have h := sum_image_two_mul_add x y k 0 0 le_rfl zero_le_one
        simp only [add_zero, Nat.sub_self, pow_zero, one_mul] at h
        rw [hpow, ihk, hset, h]
      · -- odd case: split into even and odd `m`, each copy gives the sum for `k`
        have ihk := ih k (by omega)
        have hpow : (x + y) ^ binDigitSum (2 * k + 1) =
            (x + y) ^ binDigitSum k * (x + y) := by
          rw [binDigitSum_two_mul_add_one, pow_succ]
        rw [hpow]
        have hsplit : Finset.filter
              (fun m => binDigitSum m + binDigitSum (2 * k + 1 - m) =
                binDigitSum (2 * k + 1))
              (Finset.range (2 * k + 1 + 1)) =
              Finset.image (fun j => 2 * j)
                (Finset.filter
                  (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
                  (Finset.range (k + 1))) ∪
              Finset.image (fun j => 2 * j + 1)
                (Finset.filter
                  (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
                  (Finset.range (k + 1))) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
            Finset.mem_image]
          constructor
          · rintro ⟨hmem, hmcond⟩
            obtain ⟨j, rfl | rfl⟩ : ∃ t, m = 2 * t ∨ m = 2 * t + 1 :=
              ⟨m / 2, by omega⟩
            · left
              exact ⟨j, ⟨by omega, (transfer_odd_lo k j (by omega)).mp hmcond⟩,
                rfl⟩
            · right
              exact ⟨j, ⟨by omega, (transfer_odd_hi k j (by omega)).mp hmcond⟩,
                rfl⟩
          · rintro (⟨j, ⟨hjmem, hjcond⟩, rfl⟩ | ⟨j, ⟨hjmem, hjcond⟩, rfl⟩)
            · exact ⟨by omega, (transfer_odd_lo k j (by omega)).mpr hjcond⟩
            · exact ⟨by omega, (transfer_odd_hi k j (by omega)).mpr hjcond⟩
        have hdisj : Disjoint
            (Finset.image (fun j => 2 * j)
              (Finset.filter
                (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
                (Finset.range (k + 1))))
            (Finset.image (fun j => 2 * j + 1)
              (Finset.filter
                (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
                (Finset.range (k + 1)))) := by
          rw [Finset.disjoint_left]
          intro m hm1 hm2
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm1
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm2
          have ht2 : 2 * t + 1 = 2 * j := ht
          omega
        have hE := sum_image_two_mul_add x y k 0 1 zero_le_one le_rfl
        have hO := sum_image_two_mul_add x y k 1 1 le_rfl le_rfl
        simp only [add_zero, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, one_mul,
          mul_one] at hE hO
        rw [hsplit, Finset.sum_union hdisj, hE, hO, ihk]
        ring

/--
**Digital binomial theorem.** Let $s(m)$ denote the binary digit sum of a natural number $m$. For
every natural number $n$ and all elements $x$, $y$ of a commutative ring, $(x + y)^{s(n)}$ equals
the sum of $x^{s(m)} y^{s(n - m)}$ over all $m$ with $0 \le m \le n$ and
$s(m) + s(n - m) = s(n)$.

The condition $s(m) + s(n - m) = s(n)$ says that adding $m$ and $n - m$ in binary produces no
carries; equivalently, $m$ has a binary digit $1$ only in positions where $n$ has one.

Proves `Wanted` entry `digital_binomial_theorem`.

Source: Hieu D. Nguyen,
"A Generalization of the Digital Binomial Theorem,"
Journal of Integer Sequences 18 (2015), Article 15.5.7,
Theorem (label th:digital-binomial-theorem),
equation (label eq:digital-binomial-theorem-carry-free), lines 107–113,
https://cs.uwaterloo.ca/journals/JIS/VOL18/Nguyen/nguyen6.tex
-/
theorem digital_binomial_theorem
    (n : ℕ) {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ binDigitSum n =
      ∑ m ∈ Finset.filter
        (fun m => binDigitSum m + binDigitSum (n - m) = binDigitSum n)
        (Finset.range (n + 1)),
        x ^ binDigitSum m * y ^ binDigitSum (n - m) :=
  digital_binomial_theorem_general n x y

end MetaMathlibExt
