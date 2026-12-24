/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.Enumerative.FenceTilingSum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.FenceTilingWeightNormalization

/-!
# Fence tilings with no bifence

A tiling of the $n$-board by half-squares and $(1/2, 1/2)$-fences is a set $F$ of fence
positions below $2n - 2$ with $k + 2 \notin F$ for every $k \in F$ (`fenceTilings`). Two fences
at positions $k$ and $k + 1$ form a bifence. `noBifenceTilingSum a b n` is the weighted number
$C_n$ of the tilings with no bifence, and `noBifenceTilingSum_eq_sum_choose` evaluates it for
nonzero $a$ and $b$ in a field:
$$C_n = \left(\frac{a}{b}\right)^{n \bmod 2}
  \sum_{i=0}^{\lfloor 2n/3 \rfloor} \binom{2n-2i}{i} (ab)^{n-i}.$$
The file also holds `noBifenceTilingSum_zero` and the values `fenceTilingSum_zero` and
`fenceTilingSum_one` of the weighted number of all fence tilings.

## Proof outline

A tiling with no bifence is a set of positions below $2n - 2$ any two of which differ by at
least $3$. The tiling with no fence has two half-squares in each cell, so it weighs
$(a/b)^{n \bmod 2} (ab)^n$, and each fence divides the weight by $ab$
(`fenceTilingWeight_mul_pow_card_eq_empty`). So $C_n$ is that weight times $P_{2n-2}$, where
$P_N = \sum_F y^{|F|}$ with $y = (ab)^{-1}$, over the sets $F$ of positions below $N$ any two of
which differ by at least $3$.

The other positions of such a set below $N + 1$ that contains $N$ lie below $N - 2$, so
$P_{N+1} = P_N + y P_{N-2}$, with $N - 2$ truncated at $0$. By Pascal's rule, for every bound
$K > \lfloor (N + 2)/3 \rfloor$ the sums $\sum_{i < K} \binom{N+2-2i}{i} y^i$ satisfy the same
recurrence and start from the same values $1$, $1 + y$ and $1 + 2y$ at $N = 0, 1, 2$, so they
equal $P_N$. For $n \ge 1$, $N = 2n - 2$ and $K = \lfloor 2n/3 \rfloor + 1$ this is the closed
formula.

## Implementation notes

The definitions and statements here, with their docstrings and source citations, are those of
their former entries in `WantedExt`.
-/

namespace MetaMathlibExt

open Finset

@[expose] public section

/-- **Weighted fence tilings of the empty board.** For elements $a$ and $b$ of a commutative
semiring $R$, the weighted number $S_0$ of tilings of the $0$-board by half-squares and
$(1/2, 1/2)$-fences equals $1$: the only tiling is the empty one.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
proof of Lemma 2.1. -/
@[simp]
theorem fenceTilingSum_zero {R : Type*} [CommSemiring R] (a b : R) : fenceTilingSum a b 0 = 1 := by
  simp [fenceTilingSum, fenceTilings, fenceTilingWeight, filter_singleton]

/-- **Weighted fence tilings of the one-cell board.** For elements $a$ and $b$ of a commutative
semiring $R$, the weighted number $S_1$ of tilings of a $1$-board by half-squares and
$(1/2, 1/2)$-fences, a half-square weighing $a$ in an odd cell and $b$ in an even cell, equals
$a^2$: the only tiling has two half-squares in cell $1$.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
proof of Theorem 2.2. -/
@[simp]
theorem fenceTilingSum_one {R : Type*} [CommSemiring R] (a b : R) :
    fenceTilingSum a b 1 = a ^ 2 := by
  simp [fenceTilingSum, fenceTilings, fenceTilingWeight, filter_singleton, prod_range_succ, sq]

/-- **Weighted count of bifence-free fence tilings.** Let $a$, $b$ be elements of a commutative
semiring and $n \ge 0$. Two fences at positions $k$ and $k + 1$ form a bifence. The weighted number
$C_n$ of tilings with no bifence is the sum of the weights, with half-square weights $a$ and $b$,
of the fence tilings $F$ of the $n$-board with no bifence, that is, with $k + 1 \notin F$ for every
$k \in F$.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
Lemma 3.15. -/
def noBifenceTilingSum {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) : R :=
  ∑ F ∈ (fenceTilings n).filter (fun F => ∀ k ∈ F, k + 1 ∉ F), fenceTilingWeight a b n F

/-- **Tilings of the empty board with no bifence.** For all elements $a$, $b$ of a commutative
semiring, the weighted number $C_0$ of tilings of the $0$-board with no bifence, with half-square
weights $a$ and $b$, equals $1$.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
Lemma 3.15. -/
@[simp]
theorem noBifenceTilingSum_zero {R : Type*} [CommSemiring R] (a b : R) :
    noBifenceTilingSum a b 0 = 1 := by
  simp [noBifenceTilingSum, fenceTilings, fenceTilingWeight, filter_singleton]

end

-- Sets of fence positions below `N` in which any two positions differ by at least `3`.
private def spacedStarts (N : ℕ) : Finset (Finset ℕ) :=
  (range N).powerset.filter fun F => ∀ k ∈ F, k + 1 ∉ F ∧ k + 2 ∉ F

-- Adding the position `N` to a set of positions below `N` keeps it spaced exactly when the set
-- is a spaced set below `N - 2`.
private theorem filter_insert_spaced (N : ℕ) :
    (range N).powerset.filter
        (fun F => ∀ k ∈ insert N F, k + 1 ∉ insert N F ∧ k + 2 ∉ insert N F) =
      spacedStarts (N - 2) := by
  ext F
  simp only [spacedStarts, mem_filter, mem_powerset, subset_iff, mem_range, mem_insert,
    forall_eq_or_imp, not_or]
  constructor
  · rintro ⟨hlt, -, hF⟩
    refine ⟨fun k hk => ?_, fun k hk => ⟨(hF k hk).1.2, (hF k hk).2.2⟩⟩
    obtain ⟨⟨h1, -⟩, h2, -⟩ := hF k hk
    have := hlt hk
    omega
  · rintro ⟨hlt, hF⟩
    have hbig : ∀ m, N ≤ m → m ∉ F := fun m hm h => by have := hlt h; omega
    refine ⟨fun k hk => by have := hlt hk; omega,
      ⟨⟨by omega, hbig _ (by omega)⟩, by omega, hbig _ (by omega)⟩, fun k hk => ?_⟩
    have := hlt hk
    exact ⟨⟨by omega, (hF k hk).1⟩, by omega, (hF k hk).2⟩

-- The generating sums of spaced sets by size satisfy `P (N + 1) = P N + y P (N - 2)`.
private theorem sum_spacedStarts_succ {R : Type*} [CommSemiring R] (y : R) (N : ℕ) :
    ∑ F ∈ spacedStarts (N + 1), y ^ F.card =
      ∑ F ∈ spacedStarts N, y ^ F.card + y * ∑ F ∈ spacedStarts (N - 2), y ^ F.card := by
  rw [← filter_insert_spaced]
  simp only [spacedStarts, range_add_one, sum_filter, sum_powerset_insert notMem_range_self,
    mul_sum]
  congr 1
  refine sum_congr rfl fun F hF => ?_
  have hN : N ∉ F := fun h => by simpa using mem_powerset.1 hF h
  rw [card_insert_of_notMem hN, pow_succ']
  split_ifs <;> simp

-- Pascal's rule for the coefficients `binom(N + 2 - 2i, i)`, with truncated subtraction.
private theorem choose_add_three_sub (N i : ℕ) :
    (N + 3 - 2 * i).choose (i + 1) =
      (N + 2 - 2 * i).choose (i + 1) + (N + 2 - 2 * i).choose i := by
  rcases le_or_gt (2 * i) (N + 2) with h | h
  · rw [show N + 3 - 2 * i = N + 2 - 2 * i + 1 by omega, Nat.choose_succ_succ', add_comm]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega)]

-- The generating sum of the spaced sets below `N` is a binomial sum, over any range of `i` past
-- `(N + 2) / 3`.
private theorem sum_spacedStarts_eq {R : Type*} [CommSemiring R] (y : R) :
    ∀ N K : ℕ, (N + 2) / 3 < K →
      ∑ F ∈ spacedStarts N, y ^ F.card = ∑ i ∈ range K, ((N + 2 - 2 * i).choose i : R) * y ^ i
  | 0, K, hK => by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    rw [sum_range_succ', sum_eq_zero (s := range m) fun i _ => by
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp]
    simp [spacedStarts, filter_singleton]
  | 1, K, hK => by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
    rw [sum_spacedStarts_succ, sum_range_succ', sum_range_succ',
      sum_eq_zero (s := range m) fun i _ => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp]
    simp [spacedStarts, filter_singleton]
    ring
  | 2, K, hK => by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
    rw [sum_spacedStarts_succ, sum_spacedStarts_succ, sum_range_succ', sum_range_succ',
      sum_eq_zero (s := range m) fun i _ => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp]
    simp [spacedStarts, filter_singleton]
    ring
  | N + 3, K, hK => by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    have hrec := sum_spacedStarts_succ y (N + 2)
    rw [show N + 2 - 2 = N by omega] at hrec
    rw [hrec, sum_spacedStarts_eq y (N + 2) (m + 1) (by omega),
      sum_spacedStarts_eq y N m (by omega), sum_range_succ', sum_range_succ', mul_sum,
      add_right_comm, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show N + 2 + 2 - 2 * (i + 1) = N + 2 - 2 * i by omega,
      show N + 3 + 2 - 2 * (i + 1) = N + 3 - 2 * i by omega, choose_add_three_sub]
    push_cast
    ring

-- The tiling with no fence has two half-squares in each cell: `a²` per odd cell, `b²` per even one.
private theorem fenceTilingWeight_empty_eq {K : Type*} [Field K] {a b : K} (hb : b ≠ 0) (n : ℕ) :
    fenceTilingWeight a b n ∅ = (a / b) ^ (n % 2) * (a * b) ^ n := by
  rw [fenceTilingWeight, image_empty, union_empty, sdiff_empty]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [mul_add_one, prod_range_succ, prod_range_succ, ih, Nat.mul_div_cancel_left m two_pos,
      show (2 * m + 1) / 2 = m by omega]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [ite_eq_left h, h, show (m + 1) % 2 = 1 by omega]
      field_simp
      ring
    · rw [ite_eq_right (by omega), h, show (m + 1) % 2 = 0 by omega]
      field_simp
      ring

/-- **Closed formula for bifence-free fence tilings.** Let $a$, $b$ be nonzero elements of a field
and let $\xi(n) = n \bmod 2$. For every natural number $n$, the weighted number $C_n$ of tilings of
the $n$-board by half-squares and $(1/2, 1/2)$-fences with no bifence, with half-square weights
$a$ and $b$, is
$$
C_n = \left(\frac{a}{b}\right)^{\xi(n)}
\sum_{i=0}^{\lfloor 2n/3 \rfloor} \binom{2n-2i}{i} (ab)^{n-i}.
$$

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
Lemma 3.15 (`fq-2024-belaggoun01132024-lem-3.15`). -/
public theorem noBifenceTilingSum_eq_sum_choose {K : Type*} [Field K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    noBifenceTilingSum a b n =
      (a / b) ^ (n % 2) *
        ∑ i ∈ range (2 * n / 3 + 1), ((2 * n - 2 * i).choose i : K) * (a * b) ^ (n - i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  -- The bifence-free tilings are the spaced sets of positions below `2n - 2`, and each fence
  -- divides the weight of the empty tiling by `ab`.
  have hsum : noBifenceTilingSum a b n =
      fenceTilingWeight a b n ∅ * ∑ F ∈ spacedStarts (2 * n - 2), (a * b)⁻¹ ^ F.card := by
    have hset : (fenceTilings n).filter (fun F => ∀ k ∈ F, k + 1 ∉ F) =
        spacedStarts (2 * n - 2) := by
      ext F
      simp only [fenceTilings, spacedStarts, mem_filter]
      exact ⟨fun ⟨⟨hF, h2⟩, h1⟩ => ⟨hF, fun k hk => ⟨h1 k hk, h2 k hk⟩⟩,
        fun ⟨hF, h⟩ => ⟨⟨hF, fun k hk => (h k hk).2⟩, fun k hk => (h k hk).1⟩⟩
    rw [noBifenceTilingSum, ← hset, mul_sum]
    refine sum_congr rfl fun F hF => ?_
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hab)]
    exact fenceTilingWeight_mul_pow_card_eq_empty a b (mem_filter.1 hF).1
  rw [hsum, fenceTilingWeight_empty_eq hb,
    sum_spacedStarts_eq (a * b)⁻¹ (2 * n - 2) (2 * n / 3 + 1) (by omega), mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := by have := mem_range.1 hi; omega
  rw [show 2 * n - 2 + 2 - 2 * i = 2 * n - 2 * i by omega, inv_pow, pow_sub₀ _ hab hin]
  ring

end MetaMathlibExt
