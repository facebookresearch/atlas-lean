/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.Query.FreeM
import Mathlib.Tactic

/-!
# Finding a local minimum of an array by comparing adjacent entries

A local minimum of an array $a_0, \dots, a_{n-1}$ is an index whose entry is no larger than its
existing neighbors; every array with $n \ge 1$ entries has one. Comparing two adjacent entries tells
on which side of them a local minimum lies, so binary search on the slope finds one with at most
$\lceil \log_2 n \rceil$ comparisons of adjacent entries. For every program that is right on all
integer arrays, some array needs at least $\lceil \log_2 n \rceil$ such comparisons.

* `Ask`, `oracle`, `IsLocalMinimum`: comparisons of adjacent entries, their answers, and local
  minima.
* `go`, `search`: binary search on the slope.
* `isLocalMinimum_search`, `countQueries_search`: it finds a local minimum with at most
  $\lceil \log_2 n \rceil$ comparisons.
* `exists_le_countQueries`: every correct program needs $\lceil \log_2 n \rceil$ comparisons on
  some integer array.

Programs are trees of queries in the free monad of Cslib (`Cslib.FreeM`), run by `FreeM.eval` and
charged by `FreeM.countQueries`; $\lceil \log_2 n \rceil$ is `Nat.clog 2 n`.

**Reading.** For the array $3, 1, 4, 1, 5, 9, 2, 6$ the search answers a local minimum with at most
$3$ comparisons, and for every correct program some array of $8$ entries needs at least $3$ (tests).

## References

* J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter 5, exercises.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LocalMinimum

open Cslib

/-- **Comparisons of adjacent entries.** The query with an index $i$ asks whether $a_i \le a_{i+1}$
and receives a Boolean.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
5, exercises. -/
inductive Ask : Type → Type
  /-- Ask whether $a_i \le a_{i+1}$. -/
  | le (i : ℕ) : Ask Bool

variable {α : Type*} [LinearOrder α]

/-- **The answers of an array.** For a linear order $\alpha$ and an array $a_0, a_1, \dots$ of
elements of $\alpha$, the query with the index $i$ receives whether $a_i \le a_{i+1}$.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
5, exercises. -/
def oracle (a : ℕ → α) : {ι : Type} → Ask ι → ι
  | _, .le i => decide (a i ≤ a (i + 1))

/-- **A local minimum.** For a linear order $\alpha$, an array $a_0, a_1, \dots$ of elements of
$\alpha$, a natural number $n$ and an index $i$: $i < n$, and $a_i$ is no larger than its existing
neighbors among $a_0, \dots, a_{n-1}$, so $a_i \le a_{i-1}$ when $i > 0$ and $a_i \le a_{i+1}$ when
$i + 1 < n$.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
5, exercises. -/
def IsLocalMinimum (a : ℕ → α) (n i : ℕ) : Prop :=
  i < n ∧ (0 < i → a i ≤ a (i - 1)) ∧ (i + 1 < n → a i ≤ a (i + 1))

/-- **Binary search on the slope.** For indices $lo$ and $hi$: if $lo < hi$, compare the middle
entry $a_m$, with $m = \lfloor (lo + hi)/2 \rfloor$, with $a_{m+1}$; if $a_m \le a_{m+1}$ go on with
$lo, \dots, m$, otherwise with $m + 1, \dots, hi$. When $lo \ge hi$, answer $lo$.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
5, exercises. -/
def go (lo hi : ℕ) : FreeM Ask ℕ :=
  if h : lo < hi then
    FreeM.lift (Ask.le ((lo + hi) / 2)) >>= fun b =>
      if b then go lo ((lo + hi) / 2) else go ((lo + hi) / 2 + 1) hi
  else pure lo
termination_by hi - lo

/-- **The search for a local minimum.** For a natural number $n$, binary search on the slope over
the indices $0, \dots, n - 1$; for $n = 0$ it answers $0$ without a query.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
5, exercises. -/
def search (n : ℕ) : FreeM Ask ℕ := go 0 (n - 1)

-- Binary search on the slope keeps a local minimum between `lo` and `hi`: if the left end is `0`
-- or not above its left neighbor, and the right end is `n - 1` or not above its right neighbor,
-- the answer is a local minimum.
private theorem isLocalMinimum_go (a : ℕ → α) {n : ℕ} (lo hi : ℕ) (hlh : lo ≤ hi) (hn : hi < n)
    (hl : 0 < lo → a lo ≤ a (lo - 1)) (hr : hi + 1 < n → a hi ≤ a (hi + 1)) :
    IsLocalMinimum a n ((go lo hi).eval (oracle a)) := by
  rw [go]
  split_ifs with h
  · simp only [FreeM.eval_liftBind, oracle]
    by_cases hb : a ((lo + hi) / 2) ≤ a ((lo + hi) / 2 + 1)
    · simp only [hb, decide_true, ↓reduceIte]
      exact isLocalMinimum_go a lo _ (by omega) (by omega) hl fun _ => hb
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine isLocalMinimum_go a _ hi (by omega) hn (fun _ => ?_) hr
      rw [show (lo + hi) / 2 + 1 - 1 = (lo + hi) / 2 by omega]
      exact (lt_of_not_ge hb).le
  · obtain rfl : lo = hi := by omega
    exact ⟨hn, hl, hr⟩
termination_by hi - lo

/-- **Binary search on the slope finds a local minimum.** For every linear order $\alpha$, every
array $a_0, a_1, \dots$ of elements of $\alpha$ and every $n \ge 1$, the search answers an index
$i < n$ whose entry is no larger than its existing neighbors among $a_0, \dots, a_{n-1}$.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006),
Chapter 5, exercises. -/
theorem isLocalMinimum_search (a : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    IsLocalMinimum a n ((search n).eval (oracle a)) :=
  isLocalMinimum_go a 0 (n - 1) (Nat.zero_le _) (by omega) (fun h => absurd h (lt_irrefl 0))
    (fun h => absurd h (by omega))

-- Binary search on the slope between `lo` and `hi` asks at most `⌈log₂ (hi + 1 - lo)⌉` queries.
private theorem countQueries_go (a : ℕ → α) (lo hi : ℕ) :
    (go lo hi).countQueries (oracle a) ≤ Nat.clog 2 (hi + 1 - lo) := by
  rw [go]
  split_ifs with h
  · have hlog : Nat.clog 2 (hi + 1 - lo) = Nat.clog 2 ((hi - lo) / 2 + 1) + 1 := by
      rw [Nat.clog_of_two_le (by norm_num) (by omega)]
      congr 2
      omega
    simp only [FreeM.countQueries_liftBind, oracle]
    rw [hlog, add_comm]
    refine Nat.add_le_add_right ?_ 1
    by_cases hb : a ((lo + hi) / 2) ≤ a ((lo + hi) / 2 + 1)
    · simp only [hb, decide_true, ↓reduceIte]
      exact (countQueries_go a _ _).trans (Nat.clog_mono_right 2 (by omega))
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (countQueries_go a _ _).trans (Nat.clog_mono_right 2 (by omega))
  · simp
termination_by hi - lo

/-- **Binary search on the slope asks at most $\lceil \log_2 n \rceil$ queries.** For every linear
order $\alpha$, every array of elements of $\alpha$ and every natural number $n$, the search asks
at most $\lceil \log_2 n \rceil$ comparisons of adjacent entries, the integer logarithm rounded up,
which is $0$ for $n \le 1$.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006),
Chapter 5, exercises. -/
theorem countQueries_search (a : ℕ → α) (n : ℕ) :
    (search n).countQueries (oracle a) ≤ Nat.clog 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [search, go]
  · exact (countQueries_go a 0 (n - 1)).trans (Nat.clog_mono_right 2 (by omega))

-- The array `|j - i|` has the only local minimum `i`.
private theorem eq_of_isLocalMinimum_dist {n i j : ℕ}
    (h : IsLocalMinimum (fun j : ℕ => |(j : ℤ) - i|) n j) (hi : i < n) : j = i := by
  obtain ⟨hj, hl, hr⟩ := h
  rcases lt_trichotomy j i with hji | rfl | hji
  · have := hr (by omega)
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [abs_of_neg (by omega), abs_of_nonpos (by omega)] at this
    omega
  · rfl
  · have := hl (by omega)
    simp only at this
    rw [Nat.cast_sub (by omega : 1 ≤ j), abs_of_pos (by omega),
      abs_of_nonneg (by push_cast; omega)] at this
    push_cast at this
    omega

/-- **For every program that is right on all integer arrays, some array needs at least
$\lceil \log_2 n \rceil$ queries.** For every $n \ge 1$ and every program of comparisons of adjacent
entries, which chooses the next comparison from the earlier answers and answers a local minimum of
$a_0, \dots, a_{n-1}$ for every integer array $a$, some integer array makes it ask at least
$\lceil \log_2 n \rceil$ comparisons. The arrays are integer arrays because an order with one value
makes every index a local minimum, and then no query is needed.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
5, exercises. -/
theorem exists_le_countQueries {n : ℕ} (hn : 1 ≤ n) (p : FreeM Ask ℕ)
    (hp : ∀ a : ℕ → ℤ, IsLocalMinimum a n (p.eval (oracle a))) :
    ∃ a : ℕ → ℤ, Nat.clog 2 n ≤ p.countQueries (oracle a) := by
  have hev : ∀ i : Fin n, p.eval (oracle fun j : ℕ => |(j : ℤ) - (i : ℕ)|) = i := fun i =>
    eq_of_isLocalMinimum_dist (hp _) i.isLt
  have hcard : ∀ {ρ : Type}, Ask ρ → Cardinal.mk ρ ≤ 2 := by
    intro ρ q
    cases q
    simp [Cardinal.mk_fintype]
  obtain ⟨i, hi⟩ := FreeM.exists_countQueries_ge_clog 2 hcard p
    (fun i : Fin n => oracle fun j : ℕ => |(j : ℤ) - (i : ℕ)|) hn
    (fun i i' h => Fin.ext (by simpa [hev] using h))
  exact ⟨_, hi⟩

end Cslib.Algorithms.Lean.LocalMinimum
