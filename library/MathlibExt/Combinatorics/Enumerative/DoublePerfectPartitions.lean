/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-!
# Perfect and double-perfect partitions

A double-perfect partition of order `r` has two distinct subpartitions at each interior sum
and one at each end. The theorem `isDoublePerfectOfOrder_add_replicate` shows that inserting
copies of the total minus `r` preserves this pattern. This module also defines the perfect
partitions associated to ordered factorizations and counts those factorizations.
The theorem `exists_partition_unique_subsums_but_one_iff` classifies the possible counts
when a single interior sum is allowed to have more than one subpartition.
For $r \ge 1$ and $n \ge 2(r+1)$, adding any number of parts equal to $n-r$ to a Type-A
partition of $n$ of order $r$ preserves its type and order. The new perfect core uses
quotient and remainder modulo $n-r$ to represent each subpartition sum uniquely.

**Remark on the lower bound in Munagi's Proposition 3.** The bound $n \ge 2(r+1)$ cannot
simply be omitted here. For $r = 1$ and $n = 2$, the partition $(1^2)$, obtained from the empty
perfect partition of $0$ by adding two parts $1$, is Type-A double-perfect of order $1$.
Adding $m = 2$ parts equal to $1$ gives $(1^4)$, which is not double-perfect of order $1$
because it contains only one partition of $2$.

## References

* Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
  A109, pp. 1–16, Definitions 1 and 4 (pp. 1 and 6), Theorem 2 (p. 7), and Proposition 3
  and Theorem 4 (p. 10). https://math.colgate.edu/~integers/z109/z109.pdf
* P. A. MacMahon, *The theory of perfect partitions and the compositions of multipartite
  numbers*, Messenger of Mathematics 20 (1891), pp. 103–119. Munagi credits MacMahon with
  the definition of a perfect partition.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Number of subpartitions with a given sum.** For a multiset $\lambda$ of natural numbers and
$m \in \mathbb{N}$, the number of partitions of $m$ contained in $\lambda$ is the number of
distinct sub-multisets of $\lambda$ whose elements sum to $m$.

Sub-multisets are counted as multisets, not by the positions of their parts: the paper's example
counts $(1)$ once in $(1^5, 2)$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Section 1 (Definitions 1, 3 and the example `(1^5, 2) ⊢ 7` after Definition 3). -/
def subpartitionCount (l : Multiset ℕ) (m : ℕ) : ℕ :=
  (l.powerset.toFinset.filter fun s => s.sum = m).card

/-- **Perfect partition.** Let $n$ be a natural number. A multiset $\lambda$ of natural numbers
is a perfect partition of $n$ when its elements are positive, they sum to $n$, and for every
integer $m$ with $1 \le m \le n$ exactly one partition of $m$ is contained in $\lambda$, that is,
exactly one sub-multiset of $\lambda$ has sum $m$ (equal sub-multisets are counted once).

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Definition 1. -/
def IsPerfectPartition (n : ℕ) (l : Multiset ℕ) : Prop :=
  (∀ a ∈ l, 0 < a) ∧ l.sum = n ∧ ∀ m ∈ Finset.Icc 1 n, subpartitionCount l m = 1

/-- **Double-perfect partitions of higher order.** A double-perfect partition of $N$ of order $r$
is a finite multiset $\lambda$ of positive integers with sum $N$ such that, for every integer $m$
with $1 \le m \le N$, the number of distinct sub-multisets of $\lambda$ with sum $m$ is $2$ if
$r + 1 \le m \le N - r - 1$ and $1$ otherwise. Their set is denoted $U_r(N)$; order $1$ gives the
double-perfect partitions.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Definition 4 and display (11). -/
def IsDoublePerfectOfOrder (r N : ℕ) (l : Multiset ℕ) : Prop :=
  (∀ a ∈ l, 0 < a) ∧ l.sum = N ∧
    ∀ m ∈ Finset.Icc 1 N,
      subpartitionCount l m = if r + 1 ≤ m ∧ m + r + 1 ≤ N then 2 else 1

/-- **Type-A double-perfect partition.** Let $r$ and $N$ be natural numbers. A multiset
$\lambda$ of natural numbers is a Type-A double-perfect partition of $N$ of order $r$ when
$\lambda$ is a double-perfect partition of $N$ of order $r$ and there is a perfect partition
$\beta$ of $N - r - 1$ (read as $0$ when $N \le r$) such that $\lambda$ is $\beta$ with $r + 1$
parts equal to $1$ added, or $\beta$ with one part equal to $r + 1$ added. The set of these
partitions is denoted $D_r(N)$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Section 3 (definition of `D_r(N)` after display (12)). -/
def IsTypeADoublePerfect (r N : ℕ) (l : Multiset ℕ) : Prop :=
  IsDoublePerfectOfOrder r N l ∧ ∃ β, IsPerfectPartition (N - r - 1) β ∧
    (l = β + Multiset.replicate (r + 1) 1 ∨ l = β + {r + 1})

/-- **MacMahon's partition of an ordered factorization.** To a finite sequence
$(a_1, \dots, a_k)$ of natural numbers, read as the ordered factorization $a_1 a_2 \cdots a_k$,
attach the multiset of parts
$(1^{a_1-1}, a_1^{a_2-1}, (a_1a_2)^{a_3-1}, \dots, (a_1\cdots a_{k-1})^{a_k-1})$, where $x^e$
denotes $e$ parts equal to $x$ and an exponent $a_i - 1$ is read as $0$ when $a_i = 0$. In
particular the empty sequence gives the empty multiset.

For factors $a_i \ge 2$ this is MacMahon's bijection (1): for each $n \ge 0$, it maps the ordered
factorizations of $n + 1$ into such factors onto the perfect partitions of $n$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, display (1). -/
def perfectPartitionOfFactorization : List ℕ → Multiset ℕ
  | [] => 0
  | a :: as => Multiset.replicate (a - 1) 1 + (perfectPartitionOfFactorization as).map (a * ·)

/-- **MacMahon's partition of the factorization 2 · 3.** MacMahon's bijection sends the ordered
factorization $6 = 2 \cdot 3$ to the partition $(1, 2^2) = (1, 2, 2)$ of $5$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Table 1. -/
theorem perfectPartitionOfFactorization_two_three :
    perfectPartitionOfFactorization [2, 3] = {1, 2, 2} := by
  decide

/-- **The partition of a factorization sums to the product minus one.** Let $k \ge 0$ and let
$a_1, \dots, a_k \ge 1$ be integers. The parts of the partition
$(1^{a_1-1}, a_1^{a_2-1}, (a_1a_2)^{a_3-1}, \dots, (a_1\cdots a_{k-1})^{a_k-1})$ that MacMahon's
bijection attaches to the ordered factorization $a_1 a_2 \cdots a_k$, where $x^e$ denotes $e$
parts equal to $x$, sum to $a_1 a_2 \cdots a_k - 1$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, display (1) (perfect partitions of `n` correspond to factorizations of `n + 1`). -/
theorem perfectPartitionOfFactorization_sum_add_one (a : List ℕ) (ha : ∀ x ∈ a, 1 ≤ x) :
    (perfectPartitionOfFactorization a).sum + 1 = a.prod := by
  induction a with
  | nil => simp [perfectPartitionOfFactorization]
  | cons x xs ih =>
    have hx := ha x (by simp)
    have h := ih fun y hy => ha y (by simp [hy])
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    simp only [perfectPartitionOfFactorization, Multiset.sum_add, Multiset.sum_replicate,
      Nat.nsmul_eq_mul, mul_one, List.prod_cons, Nat.add_sub_cancel]
    rw [Multiset.sum_map_mul_left, Multiset.map_id', ← h, Nat.mul_add, Nat.mul_one]
    generalize (y + 1) * (perfectPartitionOfFactorization xs).sum = t
    omega

/-- **Truncated recursion for ordered factorizations.** For natural numbers $k$ and $n$, define
$f_k(n)$ by recursion on $k$: $f_0(n) = 0$, $f_{k+1}(1) = 1$, and for $n \ne 1$, $f_{k+1}(n)$ is
the sum of $f_k(d)$ over the proper divisors $d$ of $n$, that is, the divisors $d$ of $n$ with
$1 \le d < n$ (there are none when $n = 0$).

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Section 1 (definition of `f(n)`; summing over the first factor `n / d` of an
ordered factorization gives the recursion). -/
def orderedFactorizationCountAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n = 1 then 1 else ∑ d ∈ n.properDivisors, orderedFactorizationCountAux k d

/-- **Number of ordered factorizations.** For $n \ge 2$, $f(n)$ is the number of ordered
factorizations $n = a_1 a_2 \cdots a_k$ of $n$ into factors $a_i > 1$ (OEIS A074206); moreover
$f(0) = 0$ and $f(1) = 1$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Section 1 (`f(n) := Σ_k f(n, k)`, `f(0) = 0`, `f(1) = 1`). -/
def orderedFactorizationCount (n : ℕ) : ℕ :=
  orderedFactorizationCountAux n n

/-- **The truncated ordered-factorization recursion stabilizes.** Let $f_k(n)$ be the truncated
recursion with $f_0(n) = 0$, $f_{k+1}(1) = 1$, and $f_{k+1}(n)$ the sum of $f_k(d)$ over the
proper divisors $d$ of $n$ when $n \ne 1$. For all natural numbers $n$ and $k$ with $n \le k$,
$f_k(n) = f(n)$, where $f(n)$ is the number of ordered factorizations of $n$ into factors
greater than $1$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Section 1 (definition of `f(n)`). -/
theorem orderedFactorizationCountAux_eq (n : ℕ) :
    ∀ k, n ≤ k → orderedFactorizationCountAux k n = orderedFactorizationCount n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    unfold orderedFactorizationCount
    rcases n with _ | n
    · cases k <;> simp [orderedFactorizationCountAux]
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [orderedFactorizationCountAux]
      split_ifs
      · rfl
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdn := Nat.mem_properDivisors.mp hd
        rw [ih d hdn.2 k (by omega), ih d hdn.2 n (by omega)]

/-- **Recursion for the number of ordered factorizations.** For every integer $n \ge 2$, the
number $f(n)$ of ordered factorizations of $n$ into factors greater than $1$ satisfies
$f(n) = \sum_{d \mid n,\ d < n} f(d)$, the sum running over the proper divisors $d$ of $n$.

The recursion comes from splitting off the first factor of an ordered factorization.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Section 1 (definition of `f(n)`). -/
theorem orderedFactorizationCount_eq_sum {n : ℕ} (hn : 2 ≤ n) :
    orderedFactorizationCount n = ∑ d ∈ n.properDivisors, orderedFactorizationCount d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [orderedFactorizationCount, orderedFactorizationCountAux]
  split_ifs with h
  · omega
  refine Finset.sum_congr rfl fun d hd => ?_
  have := Nat.mem_properDivisors.mp hd
  exact orderedFactorizationCountAux_eq d m (by omega)

/-- **Small values of the ordered factorization count.** The number $f(n)$ of ordered
factorizations of $n$ into factors greater than $1$ takes the values $f(0) = 0$, $f(1) = 1$,
$f(6) = 3$ and $f(12) = 8$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Section 1 (the eight ordered factorizations of `12`, Table 1 for `6`). -/
theorem orderedFactorizationCount_small :
    orderedFactorizationCount 0 = 0 ∧ orderedFactorizationCount 1 = 1 ∧
      orderedFactorizationCount 6 = 3 ∧ orderedFactorizationCount 12 = 8 := by
  decide

/-- **A perfect partition of seven.** The partition $(1^3, 4)$ of $7$, with three parts equal
to $1$ and one part equal to $4$, is a perfect partition of $7$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, example after Definition 1. -/
theorem isPerfectPartition_seven : IsPerfectPartition 7 {1, 1, 1, 4} := by
  unfold IsPerfectPartition subpartitionCount
  decide

/-- **A Type-A double-perfect partition of seven.** The partition $(1^5, 2)$ of $7$, with five
parts equal to $1$ and one part equal to $2$, is a Type-A double-perfect partition of $7$ of
order $1$.

It arises from the perfect partition $(1^5)$ of $5$ by adding the part $2$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, example after Definition 3 and Table 3. -/
theorem isTypeADoublePerfect_one_seven : IsTypeADoublePerfect 1 7 {1, 1, 1, 1, 1, 2} := by
  refine ⟨?_, {1, 1, 1, 1, 1}, ?_, Or.inr ?_⟩
  · unfold IsDoublePerfectOfOrder subpartitionCount
    decide +kernel
  · unfold IsPerfectPartition subpartitionCount
    decide
  · decide

private def subpartitions (l : Multiset ℕ) (k : ℕ) : Finset (Multiset ℕ) :=
  l.powerset.toFinset.filter fun s => s.sum = k

private theorem mem_subpartitions {l s : Multiset ℕ} {k : ℕ} :
    s ∈ subpartitions l k ↔ s ≤ l ∧ s.sum = k := by
  simp [subpartitions]

namespace exists_partition_unique_subsums_but_one_iff

-- Removing a one or inserting a one maps the two classes into neighboring sums.
private theorem card_le_neighbors {l : Multiset ℕ} (h₁ : 1 ∈ l) (m : ℕ) :
    (subpartitions l m).card ≤
      (subpartitions l (m - 1)).card + (subpartitions l (m + 1)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := subpartitions l m) (fun s => 1 ∈ s)]
  apply Nat.add_le_add
  · apply Finset.card_le_card_of_injOn (fun s => s.erase 1)
    · intro s hs
      obtain ⟨hs, hmem⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs, hsum⟩ := mem_subpartitions.mp hs
      refine mem_subpartitions.mpr ⟨(Multiset.erase_le _ _).trans hs, ?_⟩
      change (s.erase 1).sum = m - 1
      rw [← Multiset.cons_erase hmem, Multiset.sum_cons] at hsum
      omega
    · intro s hs t ht h
      simpa only [Multiset.cons_erase (Finset.mem_filter.mp hs).2,
        Multiset.cons_erase (Finset.mem_filter.mp ht).2] using congrArg (Multiset.cons 1) h
  · apply Finset.card_le_card_of_injOn (Multiset.cons 1)
    · intro s hs
      obtain ⟨hs, hmem⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs, hsum⟩ := mem_subpartitions.mp hs
      exact mem_subpartitions.mpr ⟨(Multiset.cons_le_of_notMem hmem).mpr ⟨h₁, hs⟩,
        by simp [hsum, Nat.add_comm]⟩
    · exact fun _ _ _ _ h => (Multiset.cons_inj_right 1).mp h

end exists_partition_unique_subsums_but_one_iff

/-- **Partitions with unique subsums except one.** The partitions of $m$ contained in a
partition $\lambda$ are the distinct sub-multisets of the parts of $\lambda$ with sum $m$. Let
$v \ge 1$. There are a natural number $n$ and a partition $\lambda$ of $n$ that contains exactly
$v$ partitions of some $m$ with $v \le m \le n - v$ and exactly one partition of every positive
integer $m' < n$ other than $m$ if and only if $v = 1$ or $v = 2$.

The hypothesis $v \ge 1$ is needed: for $v = 0$ the partition $(2)$ of $2$ qualifies with
$m = 1$, since it contains no partition of $1$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Lemma 1 (`integers-2025-A109-lem-1`). -/
theorem exists_partition_unique_subsums_but_one_iff (v : ℕ) (hv : 1 ≤ v) :
    (∃ n : ℕ, ∃ p : n.Partition,
      let c : ℕ → ℕ := fun m => (p.parts.powerset.toFinset.filter fun s => s.sum = m).card
      ∃ m, v ≤ m ∧ m ≤ n - v ∧ c m = v ∧ ∀ m', 0 < m' → m' < n → m' ≠ m → c m' = 1) ↔
      v = 1 ∨ v = 2 := by
  constructor
  · rintro ⟨n, p, m, hvm, hmn, hm, hother⟩
    by_contra! h
    have hv₃ : 3 ≤ v := by omega
    change (subpartitions p.parts m).card = v at hm
    change ∀ k, 0 < k → k < n → k ≠ m → (subpartitions p.parts k).card = 1 at hother
    -- A subpartition of sum one supplies a part equal to one.
    have hc := hother 1 (by decide) (by omega) (by omega)
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (subpartitions p.parts 1).card)
    obtain ⟨hs, hsum⟩ := mem_subpartitions.mp hs
    have hne : s ≠ 0 := by rintro rfl; simp at hsum
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hap := Multiset.mem_of_le hs ha
    have hpos := p.parts_pos hap
    have hle := Multiset.le_sum_of_mem ha
    have ha₁ : a = 1 := by omega
    have hbound := exists_partition_unique_subsums_but_one_iff.card_le_neighbors (ha₁ ▸ hap) m
    rw [hm, hother (m - 1) (by omega) (by omega) (by omega),
      hother (m + 1) (by omega) (by omega) (by omega)] at hbound
    omega
  · rintro (rfl | rfl)
    · refine ⟨2, Nat.Partition.ofSums 2 {1, 1} (by decide), 1, by decide, by decide, by decide, ?_⟩
      intro k hk hkn hne
      omega
    · refine ⟨4, Nat.Partition.ofSums 4 {1, 1, 2} (by decide), 2, by decide, by decide,
        by decide, ?_⟩
      intro k hk hkn hne
      have : k = 1 ∨ k = 3 := by omega
      rcases this with rfl | rfl <;> decide

private theorem sum_le_of_le {s l : Multiset ℕ} (h : s ≤ l) : s.sum ≤ l.sum := by
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp

private theorem nat_sup_mem {l : Multiset ℕ} (hl : l ≠ 0) : l.sup ∈ l := by
  induction l using Multiset.induction_on with
  | empty => exact (hl rfl).elim
  | cons a l ih =>
    rw [Multiset.sup_cons]
    by_cases h : l.sup ≤ a
    · simp [sup_eq_left.mpr h]
    · have hn : l ≠ 0 := by
        intro he
        simp [he] at h
      rw [sup_eq_right.mpr (le_of_not_ge h)]
      exact Multiset.mem_cons_of_mem (ih hn)

private theorem exists_subpartition_of_below_sup (l : Multiset ℕ)
    (h : ∀ k < l.sup, ∃ t ≤ l, (t : Multiset ℕ).sum = k) :
    ∀ k ≤ l.sum, ∃ t ≤ l, (t : Multiset ℕ).sum = k := by
  revert h
  refine (measure (Multiset.card : Multiset ℕ → ℕ)).wf.induction
    (C := fun l => (∀ k < l.sup, ∃ t ≤ l, (t : Multiset ℕ).sum = k) →
      ∀ k ≤ l.sum, ∃ t ≤ l, (t : Multiset ℕ).sum = k) l ?_
  intro l ih h k hk
  by_cases hl : l = 0
  · subst l
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact ⟨0, le_rfl, rfl⟩
  let d := l.sup
  let p := l.erase d
  have hd : d ∈ l := nat_sup_mem hl
  have hcons : d ::ₘ p = l := Multiset.cons_erase hd
  have hsize : p.card < l.card := by
    have := congrArg Multiset.card hcons
    simp only [Multiset.card_cons] at this
    omega
  have hbelow (j : ℕ) (hj : j < d) : ∃ t ≤ p, (t : Multiset ℕ).sum = j := by
    obtain ⟨t, htl, hsum⟩ := h j hj
    have hnot : d ∉ t := by
      intro hdt
      have := Multiset.le_sum_of_mem hdt
      omega
    have ht : t ≤ d ::ₘ p := hcons ▸ htl
    exact ⟨t, (Multiset.le_cons_of_notMem hnot).mp ht, hsum⟩
  have hgap : d ≤ p.sum + 1 := by
    by_contra! hg
    obtain ⟨t, ht, hs⟩ := hbelow (p.sum + 1) hg
    have := sum_le_of_le ht
    omega
  have hpsup : p.sup ≤ d := Multiset.sup_le.mpr fun a ha =>
    Multiset.le_sup (Multiset.mem_of_le (Multiset.erase_le d l) ha)
  have hfill : ∀ j ≤ p.sum, ∃ t ≤ p, (t : Multiset ℕ).sum = j :=
    ih p hsize fun j hj => hbelow j (hj.trans_le hpsup)
  by_cases hkp : k ≤ p.sum
  · obtain ⟨t, ht, hs⟩ := hfill k hkp
    exact ⟨t, ht.trans (Multiset.erase_le _ _), hs⟩
  · have htotal : d + p.sum = l.sum := by rw [← Multiset.sum_cons, hcons]
    obtain ⟨t, ht, hs⟩ := hfill (k - d) (by omega)
    refine ⟨d ::ₘ t, hcons ▸ Multiset.cons_le_cons d ht, ?_⟩
    rw [Multiset.sum_cons, hs]
    omega

private theorem core_subpartition {l s : Multiset ℕ} {d : ℕ} (hs : s ≤ l) (hd : d ∉ s) :
    s ≤ l.filter (· ≠ d) :=
  Multiset.le_filter.mpr ⟨hs, fun _ ha h => hd (h ▸ ha)⟩

-- Uniqueness through the greatest part forces uniqueness at all sums: each block of
-- subpartitions with a fixed number of greatest parts is separated from the next one.
private theorem subpartition_unique_of_below_sup {l : Multiset ℕ}
    (hfill : ∀ k < l.sup, ∃ s ≤ l, (s : Multiset ℕ).sum = k)
    (hu : ∀ s t : Multiset ℕ, s ≤ l → t ≤ l → s.sum = t.sum → s.sum ≤ l.sup → s = t) :
    ∀ s t : Multiset ℕ, s ≤ l → t ≤ l → s.sum = t.sum → s = t := by
  by_cases hl : l = 0
  · subst l
    intro s t hs ht _
    simpa using (Multiset.le_zero.mp hs).trans (Multiset.le_zero.mp ht).symm
  let d := l.sup
  let p := l.filter (· ≠ d)
  have hd : d ∈ l := nat_sup_mem hl
  have hple : p ≤ l := Multiset.filter_le _ _
  have hpsup : p.sup ≤ d := Multiset.sup_le.mpr fun a ha =>
    Multiset.le_sup (Multiset.mem_of_le hple ha)
  have hbelow (k : ℕ) (hk : k < d) : ∃ s ≤ p, (s : Multiset ℕ).sum = k := by
    obtain ⟨s, hs, hsum⟩ := hfill k hk
    refine ⟨s, core_subpartition hs ?_, hsum⟩
    intro hds
    have := Multiset.le_sum_of_mem hds
    omega
  have hsize : p.sum < d := by
    by_contra! hbig
    obtain ⟨s, hs, hsum⟩ := exists_subpartition_of_below_sup p
      (fun k hk => hbelow k (hk.trans_le hpsup)) d hbig
    have hspec : ({d} : Multiset ℕ).sum = s.sum := by simpa using hsum.symm
    have he := hu {d} s (Multiset.singleton_le.mpr hd) (hs.trans hple) hspec (by simp [d])
    have hds : d ∈ s := he ▸ Multiset.mem_singleton_self d
    exact (Multiset.mem_filter.mp (Multiset.mem_of_le hs hds)).2 rfl
  intro s
  refine (measure (Multiset.card : Multiset ℕ → ℕ)).wf.induction
    (C := fun s => ∀ t : Multiset ℕ, s ≤ l → t ≤ l → s.sum = t.sum → s = t) s ?_
  intro s ih t hs ht he
  by_cases hds : d ∈ s <;> by_cases hdt : d ∈ t
  · have hcard : (s.erase d).card < s.card := by
      have := congrArg Multiset.card (Multiset.cons_erase hds)
      simp only [Multiset.card_cons] at this
      omega
    have hsum : (s.erase d).sum = (t.erase d).sum := by
      rw [← Multiset.cons_erase hds, ← Multiset.cons_erase hdt, Multiset.sum_cons,
        Multiset.sum_cons] at he
      omega
    have h := ih (s.erase d) hcard (t.erase d) ((Multiset.erase_le _ _).trans hs)
      ((Multiset.erase_le _ _).trans ht) hsum
    calc
      s = d ::ₘ s.erase d := (Multiset.cons_erase hds).symm
      _ = d ::ₘ t.erase d := congrArg (Multiset.cons d) h
      _ = t := Multiset.cons_erase hdt
  · have h₁ := Multiset.le_sum_of_mem hds
    have h₂ : t.sum ≤ p.sum := sum_le_of_le (core_subpartition ht hdt)
    omega
  · have h₁ := Multiset.le_sum_of_mem hdt
    have h₂ : s.sum ≤ p.sum := sum_le_of_le (core_subpartition hs hds)
    omega
  · exact hu s t hs ht he ((sum_le_of_le (core_subpartition hs hds)).trans_lt hsize).le

-- Extend the defining counts to zero and to sums beyond the total.
private theorem count_at {r n : ℕ} {l : Multiset ℕ} (h : IsDoublePerfectOfOrder r n l) (k : ℕ) :
    subpartitionCount l k =
      if k ≤ n then (if r + 1 ≤ k ∧ k + r + 1 ≤ n then 2 else 1) else 0 := by
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn]
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · rw [ite_eq_right (by omega)]
      change (subpartitions l 0).card = 1
      apply Finset.card_eq_one.mpr
      refine ⟨0, Finset.ext fun s => ?_⟩
      rw [mem_subpartitions, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hsum⟩
        by_contra hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos := h.1 a (Multiset.mem_of_le hs ha)
        have hle := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) a ha
        omega
      · rintro rfl
        simp
    · exact h.2.2 k (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
  · rw [ite_eq_right hkn]
    change (subpartitions l k).card = 0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs, hsum⟩ := mem_subpartitions.mp hs
    exact hkn (hsum ▸ h.2.1 ▸ sum_le_of_le hs)

private theorem fill_of_double_perfect {r n : ℕ} {l : Multiset ℕ}
    (h : IsDoublePerfectOfOrder r n l) (k : ℕ) (hk : k ≤ n) :
    ∃ s ≤ l, (s : Multiset ℕ).sum = k := by
  have hpos : 0 < subpartitionCount l k := by
    rw [count_at h, ite_eq_left hk]
    split_ifs <;> decide
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < (subpartitions l k).card from hpos)
  exact ⟨s, mem_subpartitions.mp hs⟩

private theorem greatest_gt_order {r n : ℕ} {l : Multiset ℕ} (hn : 2 * (r + 1) ≤ n)
    (h : IsDoublePerfectOfOrder r n l) (hne : l.sup ≠ r + 1) : r + 1 < l.sup := by
  have hl : l ≠ 0 := by
    intro he
    have hs := h.2.1
    rw [he, Multiset.sum_zero] at hs
    omega
  have hsup : l.sup ≤ n := h.2.1 ▸ Multiset.le_sum_of_mem (nat_sup_mem hl)
  by_contra! hle
  have huniq (s t : Multiset ℕ) (hs : s ≤ l) (ht : t ≤ l) (he : s.sum = t.sum)
      (hsum : s.sum ≤ l.sup) : s = t := by
    have hcard : (subpartitions l s.sum).card ≤ 1 := by
      change subpartitionCount l s.sum ≤ 1
      rw [count_at h, ite_eq_left (hsum.trans hsup), ite_eq_right (by omega)]
    exact Finset.card_le_one_iff.mp hcard (mem_subpartitions.mpr ⟨hs, rfl⟩)
      (mem_subpartitions.mpr ⟨ht, he.symm⟩)
  have hglobal := subpartition_unique_of_below_sup
    (fun k hk => fill_of_double_perfect h k (hk.le.trans hsup)) huniq
  have hone : (subpartitions l (r + 1)).card ≤ 1 :=
    Finset.card_le_one_iff.mpr fun hs ht => by
      obtain ⟨hs', hsSum⟩ := mem_subpartitions.mp hs
      obtain ⟨ht', htSum⟩ := mem_subpartitions.mp ht
      exact hglobal _ _ hs' ht' (hsSum.trans htSum.symm)
  change subpartitionCount l (r + 1) ≤ 1 at hone
  rw [count_at h, ite_eq_left (by omega), ite_eq_left (by omega)] at hone
  omega

private theorem count_core_below {l : Multiset ℕ} {d k : ℕ} (hk : k < d) :
    subpartitionCount (l.filter (· ≠ d)) k = subpartitionCount l k := by
  change (subpartitions (l.filter (· ≠ d)) k).card = (subpartitions l k).card
  congr 1
  ext s
  simp only [mem_subpartitions]
  constructor
  · rintro ⟨hs, hsum⟩
    exact ⟨hs.trans (Multiset.filter_le _ _), hsum⟩
  · rintro ⟨hs, hsum⟩
    refine ⟨core_subpartition hs ?_, hsum⟩
    intro hds
    have := Multiset.le_sum_of_mem hds
    omega

private theorem count_complement {l : Multiset ℕ} {k : ℕ} (hk : k ≤ l.sum) :
    subpartitionCount l k = subpartitionCount l (l.sum - k) := by
  have hsum (s : Multiset ℕ) (hs : s ≤ l) : (l - s).sum + s.sum = l.sum := by
    rw [← Multiset.sum_add, Multiset.sub_add_cancel hs]
  have hsub (s : Multiset ℕ) (hs : s ≤ l) : l - (l - s) = s := by
    calc
      _ = (l - s + s) - (l - s) := by rw [Multiset.sub_add_cancel hs]
      _ = _ := by simp
  change (subpartitions l k).card = (subpartitions l (l.sum - k)).card
  refine Finset.card_bij' (fun s _ => l - s) (fun s _ => l - s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hle, hs⟩ := mem_subpartitions.mp hs
    have haux := hsum s hle
    exact mem_subpartitions.mpr ⟨Multiset.sub_le_self _ _, by omega⟩
  · intro s hs
    obtain ⟨hle, hs⟩ := mem_subpartitions.mp hs
    have haux := hsum s hle
    exact mem_subpartitions.mpr ⟨Multiset.sub_le_self _ _, by omega⟩
  · intro s hs
    exact hsub s (mem_subpartitions.mp hs).1
  · intro s hs
    exact hsub s (mem_subpartitions.mp hs).1

-- A part of size n - r would leave only r for all the other parts combined.
private theorem new_part_notMem {r n : ℕ} {l : Multiset ℕ} (hn : 2 * (r + 1) ≤ n)
    (hl : IsDoublePerfectOfOrder r n l) : n - r ∉ l := by
  have hc : 0 < (subpartitions l (r + 1)).card := by
    change 0 < subpartitionCount l (r + 1)
    rw [count_at hl]
    split_ifs <;> omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hc
  obtain ⟨hs, hsum⟩ := mem_subpartitions.mp hs
  intro hd
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hd
  have hsmall : n - r ∉ s := by
    intro h
    have hle := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ h
    omega
  rw [ht, Multiset.le_cons_of_notMem hsmall] at hs
  have hle := sum_le_of_le hs
  have htotal := hl.2.1
  rw [ht, Multiset.sum_cons] at htotal
  omega

private theorem le_add_replicate_iff {s l : Multiset ℕ} {d : ℕ} (hd : d ∉ s) (m : ℕ) :
    s ≤ l + Multiset.replicate m d ↔ s ≤ l := by
  induction m with
  | zero => simp
  | succ m ih => simpa only [Multiset.replicate_succ, Multiset.add_cons,
      Multiset.le_cons_of_notMem hd] using ih

/-- **Splitting off a block.** Let `A`, `T` and `c` be multisets of natural numbers such that the
sub-multisets of `A` are exactly the sub-multisets of `c + T` that do not contain `c`. Then for
every `k`, the number of sub-multisets of `c + T` with sum `k` is the number of sub-multisets of
`A` with sum `k`, plus, when `c.sum ≤ k`, the number of sub-multisets of `T` with sum
`k - c.sum`. -/
private theorem subpartitionCount_add_block {A T c : Multiset ℕ}
    (hA : ∀ s, s ≤ A ↔ s ≤ c + T ∧ ¬ c ≤ s) (k : ℕ) :
    subpartitionCount (c + T) k =
      subpartitionCount A k + if c.sum ≤ k then subpartitionCount T (k - c.sum) else 0 := by
  let shifted := T.powerset.toFinset.filter fun s => c.sum + s.sum = k
  let ins : Multiset ℕ ↪ Multiset ℕ := ⟨(c + ·), fun _ _ => add_left_cancel⟩
  have hshift {s : Multiset ℕ} : s ∈ shifted ↔ s ≤ T ∧ c.sum + s.sum = k := by
    simp [shifted]
  -- A sub-multiset either contains the block `c`, or it lies in `A`.
  have hunion : subpartitions (c + T) k = subpartitions A k ∪ shifted.map ins := by
    ext s
    simp only [mem_subpartitions, Finset.mem_union, Finset.mem_map, hshift]
    constructor
    · rintro ⟨hs, hsum⟩
      by_cases hcs : c ≤ s
      · obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp hcs
        exact Or.inr ⟨u, ⟨le_of_add_le_add_left hs, by simpa using hsum⟩, rfl⟩
      · exact Or.inl ⟨(hA s).mpr ⟨hs, hcs⟩, hsum⟩
    · rintro (⟨hs, hsum⟩ | ⟨u, ⟨hu, hsum⟩, rfl⟩)
      · exact ⟨((hA s).mp hs).1, hsum⟩
      · exact ⟨add_le_add_right hu c, (Multiset.sum_add _ _).trans hsum⟩
  have hdisj : Disjoint (subpartitions A k) (shifted.map ins) := by
    refine Finset.disjoint_left.mpr fun s hs ht => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
    exact ((hA _).mp (mem_subpartitions.mp hs).1).2 (Multiset.le_add_right c u)
  change (subpartitions (c + T) k).card = _
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  congr 1
  by_cases hck : c.sum ≤ k
  · rw [ite_eq_left hck]
    change shifted.card = (subpartitions T (k - c.sum)).card
    congr 1
    ext s
    rw [hshift, mem_subpartitions]
    exact and_congr_right fun _ => by omega
  · rw [ite_eq_right hck, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    have := (hshift.mp hs).2
    omega

-- The core without the greatest parts has sum d + r, where d is that greatest part.
private theorem greatest_core_sum {r n : ℕ} {l : Multiset ℕ} (hn : 2 * (r + 1) ≤ n)
    (hl : IsDoublePerfectOfOrder r n l) (hne : l.sup ≠ r + 1) :
    (l.filter (· ≠ l.sup)).sum = l.sup + r := by
  let d := l.sup
  let p := l.filter (· ≠ d)
  have hdr : r + 1 < d := greatest_gt_order hn hl hne
  have hlne : l ≠ 0 := by
    intro he
    have hs := hl.2.1
    rw [he, Multiset.sum_zero] at hs
    omega
  have hd : d ∈ l := nat_sup_mem hlne
  have hple : p ≤ l := Multiset.filter_le _ _
  have hpsup : p.sup ≤ d := Multiset.sup_le.mpr fun a ha =>
    Multiset.le_sup (Multiset.mem_of_le hple ha)
  have htotalBound : d ≤ n := hl.2.1 ▸ Multiset.le_sum_of_mem hd
  have hbelow (k : ℕ) (hk : k < d) : ∃ s ≤ p, (s : Multiset ℕ).sum = k := by
    obtain ⟨s, hs, hsum⟩ := fill_of_double_perfect hl k (hk.le.trans htotalBound)
    refine ⟨s, core_subpartition hs ?_, hsum⟩
    intro hds
    have := Multiset.le_sum_of_mem hds
    omega
  have hlarge : d + (r + 1) ≤ n := by
    obtain ⟨s, hs, hsum⟩ := hbelow (r + 1) hdr
    have hds : d ∉ s := fun hm => (Multiset.mem_filter.mp (Multiset.mem_of_le hs hm)).2 rfl
    have hle : d ::ₘ s ≤ l := (Multiset.cons_le_of_notMem hds).mpr ⟨hd, hs.trans hple⟩
    have := sum_le_of_le hle
    simpa [Multiset.sum_cons, hsum, hl.2.1] using this
  have hcorecount (k : ℕ) (hk : k < d) :
      subpartitionCount p k = if r + 1 ≤ k then 2 else 1 := by
    change subpartitionCount (l.filter (· ≠ d)) k = _
    rw [count_core_below hk, count_at hl, ite_eq_left (by omega)]
    split_ifs <;> omega
  -- The two representations of r + 1 avoid d. After adding d to them, a third
  -- representation from the core alone would violate double perfection.
  have hupper : p.sum ≤ d + r := by
    by_contra! hbig
    obtain ⟨s, hs, hsum⟩ := exists_subpartition_of_below_sup p
      (fun k hk => hbelow k (hk.trans_le hpsup)) (d + (r + 1)) (by omega)
    let e : Multiset ℕ ↪ Multiset ℕ := ⟨Multiset.cons d, fun _ _ => (Multiset.cons_inj_right d).mp⟩
    let T := (subpartitions p (r + 1)).map e
    have hsample : insert s T ⊆ subpartitions l (d + (r + 1)) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact mem_subpartitions.mpr ⟨hs.trans hple, hsum⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
        obtain ⟨hle, hsum⟩ := mem_subpartitions.mp hu
        have hdu : d ∉ u := fun hm => (Multiset.mem_filter.mp (Multiset.mem_of_le hle hm)).2 rfl
        refine mem_subpartitions.mpr ⟨(Multiset.cons_le_of_notMem hdu).mpr ⟨hd, hle.trans hple⟩, ?_⟩
        change (d ::ₘ u).sum = d + (r + 1)
        rw [Multiset.sum_cons, hsum]
    have hnot : s ∉ T := by
      intro ht
      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp ht
      have hds : d ∈ s := hu ▸ Multiset.mem_cons_self d u
      exact (Multiset.mem_filter.mp (Multiset.mem_of_le hs hds)).2 rfl
    have hTc : T.card = 2 := by
      rw [show T = (subpartitions p (r + 1)).map e from rfl, Finset.card_map]
      change subpartitionCount p (r + 1) = 2
      rw [hcorecount _ hdr, ite_eq_left le_rfl]
    have hcard := Finset.card_le_card hsample
    rw [Finset.card_insert_of_notMem hnot, hTc] at hcard
    change 3 ≤ subpartitionCount l (d + (r + 1)) at hcard
    rw [count_at hl, ite_eq_left hlarge] at hcard
    split_ifs at hcard <;> omega
  let a := l.count d
  have hsplit : p + Multiset.replicate a d = l := by
    dsimp [p, a]
    rw [← Multiset.filter_eq' l d]
    simpa using Multiset.filter_add_not (· ≠ d) l
  have hsum : p.sum + a * d = n := by
    rw [← hl.2.1, ← hsplit, Multiset.sum_add, Multiset.sum_replicate, Nat.nsmul_eq_mul]
  have hlowersample : 2 ≤ subpartitionCount l (a * d + (d - 1)) := by
    let b := Multiset.replicate a d
    let e : Multiset ℕ ↪ Multiset ℕ := ⟨(b + ·), fun _ _ => add_left_cancel⟩
    have hIncl : (subpartitions p (d - 1)).map e ⊆ subpartitions l (a * d + (d - 1)) := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
      obtain ⟨hu, hsumU⟩ := mem_subpartitions.mp hu
      refine mem_subpartitions.mpr ⟨?_, ?_⟩
      · change b + u ≤ l
        rw [← hsplit]
        calc
          b + u ≤ b + p := add_le_add_right hu b
          _ = p + b := add_comm _ _
      · change (b + u).sum = _
        simp only [b, Multiset.sum_add, Multiset.sum_replicate, Nat.nsmul_eq_mul, hsumU]
    have hcard := Finset.card_le_card hIncl
    rw [Finset.card_map] at hcard
    change subpartitionCount p (d - 1) ≤ _ at hcard
    rw [hcorecount _ (by omega), ite_eq_left (by omega)] at hcard
    exact hcard
  change p.sum = d + r
  rw [count_at hl] at hlowersample
  split_ifs at hlowersample <;> omega

-- Separate subpartitions using no new part from those where one copy can be removed.
private theorem count_add_replicate_succ {l : Multiset ℕ} {d : ℕ} (hd : d ∉ l) (m k : ℕ) :
    subpartitionCount (l + Multiset.replicate (m + 1) d) k =
      subpartitionCount l k +
        if d ≤ k then subpartitionCount (l + Multiset.replicate m d) (k - d) else 0 := by
  rw [Multiset.replicate_succ, Multiset.add_cons, ← Multiset.singleton_add,
    subpartitionCount_add_block (A := l), Multiset.sum_singleton]
  intro s
  rw [Multiset.singleton_add, Multiset.singleton_le]
  constructor
  · intro hs
    exact ⟨(hs.trans (Multiset.le_add_right _ _)).trans (Multiset.le_cons_self _ _),
      fun hds => hd (Multiset.mem_of_le hs hds)⟩
  · rintro ⟨hs, hds⟩
    exact (le_add_replicate_iff hds m).mp ((Multiset.le_cons_of_notMem hds).mp hs)

/-- **Inserting copies of a part into a double-perfect partition.** Let $r \ge 1$,
$n \ge 2(r+1)$, and let $\lambda$ be a double-perfect partition of $n$ of order $r$. For every
$m \ge 0$, adding $m$ parts equal to $n - r$ to $\lambda$ gives a double-perfect partition of
$n + m(n - r)$ of order $r$.

The hypothesis $n \ge 2(r+1)$ is needed: for $r = 1$, $(1^2)$ is a double-perfect partition of $2$
of order $1$, but adding $m = 2$ parts equal to $1$ gives $(1^4)$, which is not double-perfect of
order $1$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 4 (`integers-2025-A109-thm-4`). -/
theorem isDoublePerfectOfOrder_add_replicate (r n : ℕ) (hr : 1 ≤ r)
    (hn : 2 * (r + 1) ≤ n) (l : Multiset ℕ) (hl : IsDoublePerfectOfOrder r n l) (m : ℕ) :
    IsDoublePerfectOfOrder r (n + m * (n - r)) (l + Multiset.replicate m (n - r)) := by
  set d := n - r with hd_eq
  have hd : 0 < d := by omega
  have hnew : d ∉ l := new_part_notMem hn hl
  induction m with
  | zero => simpa using hl
  | succ m ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact hl.1 a ha
      · exact Multiset.eq_of_mem_replicate ha ▸ hd
    · rw [Multiset.sum_add, hl.2.1, Multiset.sum_replicate, Nat.nsmul_eq_mul]
    · intro k hk
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      rw [count_add_replicate_succ hnew, count_at hl, count_at ih]
      rw [Nat.succ_mul] at hk₂ ⊢
      -- Both counts contribute on [d, n], where k and k - d each have one representation.
      have htotal : d + r = n := by omega
      split_ifs <;> omega


namespace isTypeADoublePerfect_iff

private theorem perfect_count {n : ℕ} {β : Multiset ℕ} (hβ : IsPerfectPartition n β)
    (m : ℕ) : subpartitionCount β m = if m ≤ n then 1 else 0 := by
  -- Reuse the endpoint count with an empty interval of doubled counts.
  have h : IsDoublePerfectOfOrder n n β := ⟨hβ.1, hβ.2.1, fun k hk => by
    have hkN := (Finset.mem_Icc.mp hk).2
    rw [ite_eq_right (by omega)]
    exact hβ.2.2 k hk⟩
  rw [count_at h]
  split_ifs <;> omega

private theorem le_of_count_le {s β : Multiset ℕ} {d q : ℕ}
    (hs : s ≤ β + Multiset.replicate q d) (hc : s.count d ≤ β.count d) : s ≤ β := by
  refine Multiset.le_iff_count.mpr fun a => ?_
  by_cases ha : d = a
  · simpa only [← ha] using hc
  · simpa only [Multiset.count_add, Multiset.count_replicate, ite_eq_right ha, Nat.add_zero] using
      Multiset.le_iff_count.mp hs a

private theorem subpartitions_mono {s t : Multiset ℕ} (hst : s ≤ t) (m : ℕ) :
    subpartitions s m ⊆ subpartitions t m := by
  intro u hu
  obtain ⟨hu, hsum⟩ := mem_subpartitions.mp hu
  exact mem_subpartitions.mpr ⟨hu.trans hst, hsum⟩

-- The low multiplicities are the old subpartitions. Removing the full new block
-- from a high multiplicity leaves another old subpartition.
private theorem count_add_block (β : Multiset ℕ) (d m : ℕ) :
    let b := Multiset.replicate (β.count d + 1) d
    subpartitionCount (β + b) m =
      subpartitionCount β m + if b.sum ≤ m then subpartitionCount β (m - b.sum) else 0 := by
  intro b
  rw [add_comm β b, subpartitionCount_add_block (A := β)]
  intro s
  constructor
  · intro hs
    refine ⟨hs.trans (Multiset.le_add_left _ _), fun hb => ?_⟩
    have h := Multiset.le_iff_count.mp (hb.trans hs) d
    simp only [b, Multiset.count_replicate_self] at h
    omega
  · rintro ⟨hs, hb⟩
    rw [add_comm] at hs
    exact le_of_count_le hs (by
      have := mt Multiset.le_count_iff_replicate_le.mp hb
      omega)

private theorem double_perfect_add_block {r N d : ℕ} {β : Multiset ℕ}
    (hN : 2 * (r + 1) ≤ N) (hβ : IsPerfectPartition (N - r - 1) β) (hd : 0 < d)
    (hsize : (Multiset.replicate (β.count d + 1) d).sum = r + 1) :
    IsDoublePerfectOfOrder r N (β + Multiset.replicate (β.count d + 1) d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact hβ.1 a ha
    · exact Multiset.eq_of_mem_replicate ha ▸ hd
  · rw [Multiset.sum_add, hβ.2.1, hsize]
    omega
  · intro m hm
    have hmN := (Finset.mem_Icc.mp hm).2
    rw [count_add_block, hsize, perfect_count hβ, perfect_count hβ]
    split_ifs <;> omega

private theorem replicate_ones_sum (q : ℕ) : (Multiset.replicate q (1 : ℕ)).sum = q := by
  simp [Multiset.sum_replicate]

private theorem count_mul_le_sum (s : Multiset ℕ) (d : ℕ) : s.count d * d ≤ s.sum := by
  simpa only [Multiset.sum_replicate, Nat.nsmul_eq_mul] using
    sum_le_of_le (Multiset.le_count_iff_replicate_le.mp (le_refl (s.count d)))

private theorem subpartitions_ne_at_first_doubled_sum {r N : ℕ} {β l : Multiset ℕ}
    (hN : 2 * (r + 1) ≤ N) (hβ : IsPerfectPartition (N - r - 1) β)
    (hl : IsDoublePerfectOfOrder r N l) : subpartitions l (r + 1) ≠ subpartitions β (r + 1) := by
  intro heq
  have hc : subpartitionCount l (r + 1) = subpartitionCount β (r + 1) :=
    congrArg Finset.card heq
  rw [count_at hl, perfect_count hβ, ite_eq_left (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega)] at hc
  contradiction

private theorem count_ones_of_add_ones {r N : ℕ} {β : Multiset ℕ}
    (hN : 2 * (r + 1) ≤ N) (hβ : IsPerfectPartition (N - r - 1) β)
    (hl : IsDoublePerfectOfOrder r N (β + Multiset.replicate (r + 1) 1)) :
    β.count 1 = r := by
  have hle : β ≤ β + Multiset.replicate (r + 1) 1 := Multiset.le_add_right _ _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hsmall | hlarge
  · -- A new all-ones subpartition would duplicate a sum below the doubled interval.
    let k := β.count 1 + 1
    have hcounts : (subpartitions β k).card = 1 := by
      change subpartitionCount β k = 1
      rw [perfect_count hβ, ite_eq_left (by dsimp [k]; omega)]
    have hcountl : (subpartitions (β + Multiset.replicate (r + 1) 1) k).card = 1 := by
      change subpartitionCount (β + Multiset.replicate (r + 1) 1) k = 1
      rw [count_at hl, ite_eq_left (by dsimp [k]; omega), ite_eq_right (by dsimp [k]; omega)]
    have hstrict : subpartitions β k ⊂ subpartitions (β + Multiset.replicate (r + 1) 1) k := by
      refine (Finset.ssubset_iff_of_subset (subpartitions_mono hle k)).mpr
        ⟨Multiset.replicate k 1, ?_, ?_⟩
      · exact mem_subpartitions.mpr
          ⟨(Multiset.replicate_le_replicate 1 |>.mpr (by dsimp [k]; omega)).trans
            (Multiset.le_add_left _ _), replicate_ones_sum k⟩
      · intro hs
        have := Multiset.le_count_iff_replicate_le.mpr (mem_subpartitions.mp hs).1
        dsimp [k] at this
        omega
    have := Finset.card_lt_card hstrict
    omega
  · -- Every subpartition at the first doubled sum already fits in the old partition.
    apply subpartitions_ne_at_first_doubled_sum hN hβ hl
    refine Finset.Subset.antisymm ?_ (subpartitions_mono hle _)
    intro s hs
    obtain ⟨hs, hsum⟩ := mem_subpartitions.mp hs
    have hc : s.count 1 ≤ s.sum := by simpa using count_mul_le_sum s 1
    exact mem_subpartitions.mpr ⟨le_of_count_le hs (by omega), hsum⟩

private theorem not_mem_of_add_singleton {r N : ℕ} {β : Multiset ℕ}
    (hd : 0 < r + 1) (hN : 2 * (r + 1) ≤ N) (hβ : IsPerfectPartition (N - r - 1) β)
    (hl : IsDoublePerfectOfOrder r N (β + {r + 1})) : r + 1 ∉ β := by
  intro hmem
  apply subpartitions_ne_at_first_doubled_sum hN hβ hl
  refine Finset.Subset.antisymm ?_ (subpartitions_mono (Multiset.le_add_right _ _) _)
  intro s hs
  obtain ⟨hs, hsum⟩ := mem_subpartitions.mp hs
  have hc : s.count (r + 1) ≤ 1 := by
    apply Nat.le_of_mul_le_mul_right _ hd
    simpa only [Nat.one_mul, hsum] using count_mul_le_sum s (r + 1)
  rw [← Multiset.replicate_one] at hs
  exact mem_subpartitions.mpr
    ⟨le_of_count_le hs (hc.trans (Multiset.count_pos.mpr hmem)), hsum⟩

-- If there are exactly r ones, the first sum they cannot represent needs a part r + 1.
private theorem mem_succ_of_count_ones {r n : ℕ} {β : Multiset ℕ} (hn : r + 1 ≤ n)
    (hβ : IsPerfectPartition n β) (hc : β.count 1 = r) : r + 1 ∈ β := by
  have hsmall {a : ℕ} (ha : a ∈ β) (har : a ≤ r) : a = 1 := by
    have hcount : (subpartitions β a).card ≤ 1 := by
      change subpartitionCount β a ≤ 1
      rw [perfect_count hβ, ite_eq_left (by omega)]
    have h₁ : ({a} : Multiset ℕ) ∈ subpartitions β a :=
      mem_subpartitions.mpr ⟨Multiset.singleton_le.mpr ha, Multiset.sum_singleton a⟩
    have h₂ : Multiset.replicate a 1 ∈ subpartitions β a :=
      mem_subpartitions.mpr
        ⟨Multiset.le_count_iff_replicate_le.mp (by omega), replicate_ones_sum a⟩
    have heq := Finset.card_le_one.mp hcount _ h₁ _ h₂
    have hmem : a ∈ Multiset.replicate a 1 := heq ▸ Multiset.mem_singleton_self a
    exact Multiset.eq_of_mem_replicate hmem
  have hcount : 0 < (subpartitions β (r + 1)).card := by
    change 0 < subpartitionCount β (r + 1)
    rw [perfect_count hβ, ite_eq_left hn]
    exact Nat.zero_lt_one
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hcount
  obtain ⟨hs, hsum⟩ := mem_subpartitions.mp hs
  have hnotall : ¬ ∀ a ∈ s, a = 1 := by
    intro hall
    have hrep := Multiset.eq_replicate_of_mem hall
    rw [hrep, replicate_ones_sum] at hsum
    have hle := Multiset.le_iff_count.mp hs 1
    rw [hrep, Multiset.count_replicate_self, hsum, hc] at hle
    omega
  push Not at hnotall
  obtain ⟨a, ha, hne⟩ := hnotall
  have hab := Multiset.mem_of_le hs ha
  have hlt : r < a := lt_of_not_ge (fun har => hne (hsmall hab har))
  have hle := Multiset.le_sum_of_mem ha
  exact (show a = r + 1 by omega) ▸ hab

end isTypeADoublePerfect_iff

/-- **Characterization of Type-A double-perfect partitions.** Let $r \ge 1$ and $N \ge 2(r+1)$
be integers. A multiset $\lambda$ of natural numbers is a Type-A double-perfect partition of $N$
of order $r$ if and only if there is a perfect partition $\beta$ of $N - r - 1$ such that either
$1$ occurs exactly $r$ times in $\beta$ and $\lambda$ is $\beta$ with $r + 1$ parts equal to $1$
added, or $1$ does not occur exactly $r$ times in $\beta$, $r + 1$ is not a part of $\beta$, and
$\lambda$ is $\beta$ with one part equal to $r + 1$ added.

The condition that $r + 1$ is not a part of $\beta$ in the second case is needed, and the printed
statement of Theorem 2 omits it: for $r = 3$ and $N = 11$, $\beta = (1, 2, 4)$ is a perfect
partition of $7$ with one part $1$, but $(1, 2, 4^2)$ is not double-perfect of order $3$, since
it contains only one partition of $4$. The paper uses this condition in the proof of Theorem 3,
part (ia), and it matches the set $W(2)$ of Proposition 2.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 2, display (13) (`integers-2025-A109-thm-2`). -/
theorem isTypeADoublePerfect_iff (r N : ℕ) (hr : 1 ≤ r) (hN : 2 * (r + 1) ≤ N)
    (l : Multiset ℕ) :
    IsTypeADoublePerfect r N l ↔ ∃ β, IsPerfectPartition (N - r - 1) β ∧
      ((β.count 1 = r ∧ l = β + Multiset.replicate (r + 1) 1) ∨
        (β.count 1 ≠ r ∧ r + 1 ∉ β ∧ l = β + {r + 1})) := by
  constructor
  · rintro ⟨hl, β, hβ, rfl | rfl⟩
    · exact ⟨β, hβ, Or.inl ⟨isTypeADoublePerfect_iff.count_ones_of_add_ones hN hβ hl, rfl⟩⟩
    · have hpos := Nat.zero_lt_of_lt (Nat.lt_succ_of_le hr)
      have hnot := isTypeADoublePerfect_iff.not_mem_of_add_singleton hpos hN hβ hl
      have hne : β.count 1 ≠ r := fun hc =>
        hnot (isTypeADoublePerfect_iff.mem_succ_of_count_ones (by omega) hβ hc)
      exact ⟨β, hβ, Or.inr ⟨hne, hnot, rfl⟩⟩
  · rintro ⟨β, hβ, ⟨hc, rfl⟩ | ⟨_, hnot, rfl⟩⟩
    · refine ⟨?_, β, hβ, Or.inl rfl⟩
      have h := isTypeADoublePerfect_iff.double_perfect_add_block hN hβ
        (d := 1) Nat.zero_lt_one (by rw [isTypeADoublePerfect_iff.replicate_ones_sum, hc])
      simpa only [hc] using h
    · refine ⟨?_, β, hβ, Or.inr rfl⟩
      have hc := Multiset.count_eq_zero_of_notMem hnot
      have h := isTypeADoublePerfect_iff.double_perfect_add_block hN hβ
        (d := r + 1) (by omega) (by simp [hc])
      simpa only [hc, Nat.zero_add, Multiset.replicate_one] using h

/-- **Perfect partitions give unique subpartitions.** A multiset of natural numbers is a
perfect partition of $n$ if and only if its sum is $n$ and for every $0 \le k \le n$ there is
exactly one sub-multiset with sum $k$. Uniqueness at $0$ forces the parts to be positive. -/
theorem isPerfectPartition_iff_existsUnique {n : ℕ} {l : Multiset ℕ} :
    IsPerfectPartition n l ↔ l.sum = n ∧ ∀ k ≤ n, ∃! s : Multiset ℕ, s ≤ l ∧ s.sum = k := by
  have hcount (k : ℕ) : subpartitionCount l k = 1 ↔ ∃! s : Multiset ℕ, s ≤ l ∧ s.sum = k := by
    change (subpartitions l k).card = 1 ↔ _
    simp only [Finset.card_eq_one_iff_existsUnique, mem_subpartitions]
  constructor
  · intro hl
    refine ⟨hl.2.1, fun k hk => (hcount k).mp ?_⟩
    rw [isTypeADoublePerfect_iff.perfect_count hl, ite_eq_left hk]
  · rintro ⟨hsum, huniq⟩
    refine ⟨?_, hsum, fun k hk => (hcount k).mpr (huniq k (Finset.mem_Icc.mp hk).2)⟩
    intro a ha
    by_contra hpos
    have ha₀ : a = 0 := by omega
    obtain ⟨s, _, hs⟩ := huniq 0 (Nat.zero_le n)
    have h₀ : (0 : Multiset ℕ) = s := hs 0 (by simp)
    have h₁ : ({a} : Multiset ℕ) = s := hs {a} ⟨Multiset.singleton_le.mpr ha, by simp [ha₀]⟩
    simpa using congrArg Multiset.card (h₁.trans h₀.symm)

-- Adding `m` parts `d` to a perfect partition of `d - 1` gives a perfect partition of
-- `d - 1 + m * d`: appending copies of one more than the total adds a digit.
theorem perfect_add_replicate {d : ℕ} {β : Multiset ℕ}
    (hd : 0 < d) (hβ : IsPerfectPartition (d - 1) β) (m : ℕ) :
    IsPerfectPartition (d - 1 + m * d) (β + Multiset.replicate m d) := by
  rw [isPerfectPartition_iff_existsUnique] at hβ ⊢
  obtain ⟨hβsum, hβuniq⟩ := hβ
  refine ⟨by simp [hβsum, Multiset.sum_replicate], ?_⟩
  intro k hk
  have hq : k / d ≤ m := by
    apply Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr ?_)
    rw [Nat.succ_mul]
    omega
  obtain ⟨s, ⟨hs, hssum⟩, huniq⟩ := hβuniq (k % d) (by have := Nat.mod_lt k hd; omega)
  refine ⟨s + Multiset.replicate (k / d) d, ⟨add_le_add hs (Multiset.replicate_mono d hq), ?_⟩,
    ?_⟩
  · rw [Multiset.sum_add, hssum, Multiset.sum_replicate, Nat.nsmul_eq_mul, mul_comm]
    exact Nat.mod_add_div k d
  · rintro t ⟨ht, htsum⟩
    obtain ⟨j, _, hj⟩ := Multiset.le_replicate_iff.mp (tsub_le_iff_left.mpr ht)
    have hsmall : (t ∩ β).sum < d := by
      have := sum_le_of_le (Multiset.inter_le_right : t ∩ β ≤ β)
      omega
    have hdecomp : (t ∩ β).sum + j * d = k := by
      calc
        _ = (t ∩ β + (t - β)).sum := by
          rw [Multiset.sum_add, hj, Multiset.sum_replicate, Nat.nsmul_eq_mul]
        _ = k := by rw [add_comm, Multiset.sub_add_inter, htsum]
    have hrem : (t ∩ β).sum = k % d := by
      rw [← hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsmall]
    have hquot : j = k / d := by
      rw [← hdecomp, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hsmall, zero_add]
    rw [← Multiset.sub_add_inter t β, hj, hquot, huniq _ ⟨Multiset.inter_le_right, hrem⟩, add_comm]

/-- **Adding equal parts to a Type-A double-perfect partition.** Let $r \ge 1$ and
$n \ge 2(r+1)$ be integers, and let $\lambda$ be a Type-A double-perfect partition of $n$ of
order $r$. Then for every natural number $m$, the partition obtained from $\lambda$ by adding $m$
parts equal to $n - r$ is a Type-A double-perfect partition of $n + m(n - r)$ of order $r$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Proposition 3 (`integers-2025-A109-prop-3`). -/
theorem isTypeADoublePerfect_add_replicate (r n : ℕ) (hr : 1 ≤ r)
    (hn : 2 * (r + 1) ≤ n) (l : Multiset ℕ) (hl : IsTypeADoublePerfect r n l) (m : ℕ) :
    IsTypeADoublePerfect r (n + m * (n - r)) (l + Multiset.replicate m (n - r)) := by
  obtain ⟨hdouble, β, hβ, hshape⟩ := hl
  refine ⟨isDoublePerfectOfOrder_add_replicate r n hr hn l hdouble m,
    β + Multiset.replicate m (n - r), ?_, ?_⟩
  · have hcore := perfect_add_replicate (d := n - r) (by omega) hβ m
    convert hcore using 1
    omega
  · rcases hshape with h | h
    · exact Or.inl (by rw [h, add_right_comm])
    · exact Or.inr (by rw [h, add_right_comm])

-- An additional copy cannot enter a subpartition until the full increased multiplicity fits.
private theorem count_add_singleton_of_lt {l : Multiset ℕ} {d k : ℕ}
    (hk : k < (l.count d + 1) * d) :
    subpartitionCount (l + {d}) k = subpartitionCount l k := by
  change (subpartitions (l + {d}) k).card = (subpartitions l k).card
  congr 1
  ext s
  simp only [mem_subpartitions]
  constructor
  · rintro ⟨hs, hsum⟩
    have hcount : s.count d ≤ l.count d := by
      by_contra! h
      have hb : Multiset.replicate (l.count d + 1) d ≤ s := by
        refine Multiset.le_iff_count.mpr fun a => ?_
        by_cases ha : d = a
        · subst a
          simpa only [Multiset.count_replicate_self] using (Nat.succ_le_of_lt h)
        · rw [Multiset.count_replicate, ite_eq_right ha]
          exact Nat.zero_le _
      have hle := sum_le_of_le hb
      rw [Multiset.sum_replicate, Nat.nsmul_eq_mul, hsum] at hle
      omega
    refine ⟨Multiset.le_iff_count.mpr fun a => ?_, hsum⟩
    by_cases ha : a = d
    · subst a
      exact hcount
    · have h := Multiset.le_iff_count.mp hs a
      rwa [Multiset.count_add, Multiset.count_singleton, ite_eq_right ha, Nat.add_zero] at h
  · rintro ⟨hs, hsum⟩
    exact ⟨hs.trans (Multiset.le_add_right _ _), hsum⟩

private theorem add_greatest_of_ne_order {r n : ℕ} {l : Multiset ℕ}
    (hn : 2 * (r + 1) ≤ n) (hl : IsDoublePerfectOfOrder r n l) (hne : l.sup ≠ r + 1) :
    IsDoublePerfectOfOrder r (n + l.sup) (l + {l.sup}) := by
  let d := l.sup
  have hdr : r + 1 < d := greatest_gt_order hn hl hne
  have hlne : l ≠ 0 := by
    intro he
    have hs := hl.2.1
    rw [he, Multiset.sum_zero] at hs
    omega
  have hcore := greatest_core_sum hn hl hne
  change (l.filter (· ≠ d)).sum = d + r at hcore
  have hsplit : l.filter (· ≠ d) + Multiset.replicate (l.count d) d = l := by
    rw [← Multiset.filter_eq' l d]
    simpa using Multiset.filter_add_not (· ≠ d) l
  have hsplitSum := congrArg Multiset.sum hsplit
  rw [Multiset.sum_add, Multiset.sum_replicate, Nat.nsmul_eq_mul, hl.2.1, hcore] at hsplitSum
  have hcut : (l.count d + 1) * d = n - r := by
    rw [Nat.add_mul, one_mul]
    omega
  have ha : 0 < l.count d := Multiset.count_pos.mpr (nat_sup_mem hlne)
  have hmul : d ≤ l.count d * d := Nat.le_mul_of_pos_left _ ha
  have hnewSum : (l + {d}).sum = n + d := by simp [hl.2.1]
  have hlow (k : ℕ) (hk : k < n - r) :
      subpartitionCount (l + {d}) k = if r + 1 ≤ k ∧ k + r + 1 ≤ n + d then 2 else 1 := by
    rw [count_add_singleton_of_lt (by rwa [hcut]), count_at hl, ite_eq_left (by omega)]
    split_ifs <;> omega
  refine ⟨?_, hnewSum, ?_⟩
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact hl.1 a ha
    · have he := Multiset.mem_singleton.mp ha
      omega
  · intro k hk
    have hkN := (Finset.mem_Icc.mp hk).2
    by_cases hlt : k < n - r
    · exact hlow k hlt
    · have hsmall : n + d - k < n - r := by omega
      rw [count_complement (by rwa [hnewSum]), hnewSum, hlow _ hsmall]
      split_ifs <;> omega

set_option maxRecDepth 2048 in
/-- **Adding a copy of the largest part to a double-perfect partition.** Let $r \ge 1$,
$n \ge 2(r+1)$, and let $\lambda$ be a double-perfect partition of $n$ of order $r$ whose largest
part $\ell$ is not $r + 1$. Then $\lambda$ with one more part $\ell$ is a double-perfect partition
of $n + \ell$ of order $r$. The condition $\ell \ne r + 1$ cannot be dropped: $(1^2, 3^4, 6)$ is
a Type-A double-perfect partition of $20$ of order $5$, but $(1^2, 3^4, 6^2)$ is not a
double-perfect partition of $26$ of order $5$.

The hypothesis $n \ge 2(r+1)$ is needed: for $r = 1$, $(1^3)$ is a double-perfect partition of
$3$ of order $1$, but $(1^4)$ is not a double-perfect partition of $4$ of order $1$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Corollary 3 (`integers-2025-A109-cor-3`). -/
theorem isDoublePerfectOfOrder_add_largest :
    (∀ (r n : ℕ), 1 ≤ r → 2 * (r + 1) ≤ n → ∀ l : Multiset ℕ, IsDoublePerfectOfOrder r n l →
      l.sup ≠ r + 1 → IsDoublePerfectOfOrder r (n + l.sup) (l + {l.sup})) ∧
    IsTypeADoublePerfect 5 20 {1, 1, 3, 3, 3, 3, 6} ∧
    ¬ IsDoublePerfectOfOrder 5 26 {1, 1, 3, 3, 3, 3, 6, 6} := by
  -- Munagi states the result for positive order; the counting argument also works at order zero.
  refine ⟨fun _ _ _hr hn _ hl hne => add_greatest_of_ne_order hn hl hne, ?_, ?_⟩
  · apply (isTypeADoublePerfect_iff 5 20 (by decide) (by decide) _).mpr
    refine ⟨{1, 1, 3, 3, 3, 3}, ?_, Or.inr ⟨by decide, by decide, by decide⟩⟩
    unfold IsPerfectPartition subpartitionCount
    decide
  · intro h
    have hc : subpartitionCount {1, 1, 3, 3, 3, 3, 6, 6} 12 = 2 :=
      (h.2.2 12 (by decide)).trans (by decide)
    let S : Finset (Multiset ℕ) := {{6, 6}, {6, 3, 3}, {3, 3, 3, 3}}
    have hle : S ⊆ subpartitions {1, 1, 3, 3, 3, 3, 6, 6} 12 := by
      intro s hs
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> exact mem_subpartitions.mpr ⟨by decide, by decide⟩
    have hthree : S.card = 3 := by decide
    have hcard := Finset.card_le_card hle
    change S.card ≤ subpartitionCount {1, 1, 3, 3, 3, 3, 6, 6} 12 at hcard
    omega

-- The first four subpartition counts depend only on the parts that can occur in a sum ≤ 4.
private def smallParts : Multiset ℕ := {1, 1, 1, 1, 2, 2, 3, 4}

private theorem le_smallParts_of_sum_le {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a)
    (hm : s.sum ≤ 4) : s ≤ smallParts := by
  apply Multiset.le_iff_count.mpr
  intro a
  by_cases ha : a ∈ s
  · have hp := hs a ha
    have hb := Multiset.le_sum_of_mem ha
    have hc := isTypeADoublePerfect_iff.count_mul_le_sum s a
    have cases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> change _ ≤ _ <;>
      first | (change _ ≤ 4; omega) | (change _ ≤ 2; omega) | (change _ ≤ 1; omega)
  · simp [Multiset.count_eq_zero_of_notMem ha]

private theorem subpartitionCount_cap {l : Multiset ℕ} (hp : ∀ a ∈ l, 0 < a) (k : ℕ)
    (hk : k ≤ 4) : subpartitionCount (l ∩ smallParts) k = subpartitionCount l k := by
  change (subpartitions (l ∩ smallParts) k).card = (subpartitions l k).card
  congr 1
  ext s
  simp only [mem_subpartitions]
  constructor
  · rintro ⟨hs, rfl⟩
    exact ⟨hs.trans (inf_le_left : l ∩ smallParts ≤ l), rfl⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨le_inf hs (le_smallParts_of_sum_le (fun a ha ↦ hp a (Multiset.mem_of_le hs ha)) hk), rfl⟩

-- A repeated pair of twos forces precisely three ones. With two ones, the two
-- representations of 3 need a part 3; four ones or a 3 would then overcount 4.
private theorem order_one_small_counts {N : ℕ} {l : Multiset ℕ} (hN : 3 < N)
    (hl : IsDoublePerfectOfOrder 1 N l) : l.count 2 = 1 ∨ l.count 1 = 3 := by
  have cert : ∀ s ∈ smallParts.powerset.toFinset, subpartitionCount s 2 = 2 →
      (s.sum ≤ 4 ∨ subpartitionCount s 3 = 2) → subpartitionCount s 4 ≤ 2 →
      s.count 2 = 1 ∨ s.count 1 = 3 := by decide +kernel
  have hmem : l ∩ smallParts ∈ smallParts.powerset.toFinset := by
    exact Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr Multiset.inter_le_right)
  have h2 : subpartitionCount l 2 = 2 := by rw [count_at hl]; split_ifs <;> omega
  have h3 : (l ∩ smallParts).sum ≤ 4 ∨ subpartitionCount l 3 = 2 := by
    by_cases h : N ≤ 4
    · exact Or.inl ((sum_le_of_le (inf_le_left : l ∩ smallParts ≤ l)).trans (hl.2.1 ▸ h))
    · right; rw [count_at hl]; split_ifs <;> omega
  have h4 : subpartitionCount l 4 ≤ 2 := by rw [count_at hl]; split_ifs <;> omega
  rw [← subpartitionCount_cap hl.1 _ (by decide)] at h2 h4
  rw [← subpartitionCount_cap hl.1 3 (by decide)] at h3
  have result := cert _ hmem h2 h3 h4
  simp only [Multiset.count_inter] at result
  change min (l.count 2) 2 = 1 ∨ min (l.count 1) 4 = 3 at result
  omega

-- Removing a block of weight two cancels one copy of each interior subsum.
private theorem perfect_of_double_add_block {N d : ℕ} {β : Multiset ℕ} (hN : 3 < N)
    (hsize : (Multiset.replicate (β.count d + 1) d).sum = 2)
    (hl : IsDoublePerfectOfOrder 1 N (β + Multiset.replicate (β.count d + 1) d)) :
    IsPerfectPartition (N - 2) β := by
  have hsum := hl.2.1
  rw [Multiset.sum_add, hsize] at hsum
  refine ⟨fun a ha ↦ hl.1 a (Multiset.mem_add.mpr (Or.inl ha)), by omega, ?_⟩
  have counts (k : ℕ) (hk : k ≤ N - 2) : subpartitionCount β k = 1 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hc := count_at hl k
      rw [isTypeADoublePerfect_iff.count_add_block, hsize] at hc
      by_cases h : 2 ≤ k
      · have prev := ih (k - 2) (by omega) (by omega)
        split_ifs at hc <;> omega
      · split_ifs at hc <;> omega
  exact fun m hm ↦ counts m (Finset.mem_Icc.mp hm).2

/-- **Double-perfect partitions from perfect partitions.** Let $N > 3$. A multiset $\lambda$ of
natural numbers is a double-perfect partition of $N$ of order $1$ if and only if there is a
perfect partition $\beta$ of $N - 2$ such that either $1$ occurs exactly once in $\beta$ and
$\lambda$ is $\beta$ with two more parts equal to $1$, or $2$ is not a part of $\beta$ and
$\lambda$ is $\beta$ with one more part equal to $2$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Proposition 2 (`integers-2025-A109-prop-2`). -/
theorem isDoublePerfect_one_iff (N : ℕ) (hN : 3 < N) (l : Multiset ℕ) :
    IsDoublePerfectOfOrder 1 N l ↔ ∃ β, IsPerfectPartition (N - 2) β ∧
      ((β.count 1 = 1 ∧ l = β + {1, 1}) ∨ (2 ∉ β ∧ l = β + {2})) := by
  constructor
  · intro hl
    rcases order_one_small_counts hN hl with h₂ | h₁
    · let β := l.erase 2
      have hm := Multiset.count_pos.mp (show 0 < l.count 2 by omega)
      have hβ : β.count 2 = 0 := by simp [β, Multiset.count_erase_self, h₂]
      have he : β + {2} = l := by
        rw [add_comm, Multiset.singleton_add]
        exact Multiset.cons_erase hm
      have hb : Multiset.replicate (β.count 2 + 1) 2 = {2} := by simp [hβ]
      refine ⟨β, perfect_of_double_add_block (d := 2) hN (by rw [hb]; rfl) ?_,
        Or.inr ⟨Multiset.count_eq_zero.mp hβ, he.symm⟩⟩
      simpa only [hb, he] using hl
    · let β := l - {1, 1}
      have hsub : ({1, 1} : Multiset ℕ) ≤ l :=
        Multiset.le_count_iff_replicate_le.mp (show 2 ≤ l.count 1 by omega)
      have he : β + {1, 1} = l := Multiset.sub_add_cancel hsub
      have hβ : β.count 1 = 1 := by simp [β, h₁]
      have hb : Multiset.replicate (β.count 1 + 1) 1 = {1, 1} := by rw [hβ]; rfl
      refine ⟨β, perfect_of_double_add_block (d := 1) hN (by rw [hb]; rfl) ?_,
        Or.inl ⟨hβ, he.symm⟩⟩
      simpa only [hb, he] using hl
  · rintro ⟨β, hβ, ⟨hc, rfl⟩ | ⟨hm, rfl⟩⟩
    · have hb : Multiset.replicate (β.count 1 + 1) 1 = {1, 1} := by rw [hc]; rfl
      have h := isTypeADoublePerfect_iff.double_perfect_add_block (r := 1) (d := 1)
        (N := N) (by omega) (by rw [show N - 1 - 1 = N - 2 by omega]; exact hβ)
        (by decide) (by rw [hb]; rfl)
      simpa only [hb] using h
    · have hc := Multiset.count_eq_zero_of_notMem hm
      have hb : Multiset.replicate (β.count 2 + 1) 2 = {2} := by simp [hc]
      have h := isTypeADoublePerfect_iff.double_perfect_add_block (r := 1) (d := 2)
        (N := N) (by omega) (by rw [show N - 1 - 1 = N - 2 by omega]; exact hβ)
        (by decide) (by rw [hb]; rfl)
      simpa only [hb] using h

end

end MetaMathlibExt
