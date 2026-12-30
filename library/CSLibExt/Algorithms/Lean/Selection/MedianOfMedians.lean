/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Selection.MedianOfMedians.Groups
public import CSLibExt.Algorithms.Lean.Selection.MedianOfMedians.Discard
public import CSLibExt.Algorithms.Lean.Selection.Quickselect
public import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic

/-!
# Median-of-medians selection

This module formalizes selection from MIT 6.046J, Spring 2015, Lecture 2,
pages 4 and 5. Ranks are zero based; three-way partitioning retains duplicates.
The bounded base case reuses deterministic quickselect, and larger inputs use
recursive medians of groups of five.

One `TimeM` tick counts one order comparison. The actual comparison counter is
at most eighty times the input length. List construction, rank checks and
recursion are free in this model; no machine-time or workspace bound is claimed.
-/

@[expose] public section

set_option autoImplicit false
universe u

namespace Cslib.Algorithms.Lean.TimeM

/-- **Median-of-medians selection.** Given a list $L$ over a linear order and a zero-based rank
$k$, median-of-medians selection returns either an element of $L$ or nothing, charging one unit
of cost per order comparison. If $k \ge |L|$, where $|L|$ is the length of $L$, it returns
nothing at no cost. Otherwise it runs the following recursive procedure on $(L, k)$ with a budget
of $|L|$ nested calls, returning nothing if the budget runs out. A list of length at most $140$
is handled by deterministic quickselect at the current rank. A longer list is cut into
consecutive groups of five entries, the last possibly shorter; each group is sorted by insertion
sort and its lower median is kept, giving a list $M$ of $m$ medians. The procedure recursively
selects the entry of $M$ at rank $\lfloor m/2 \rfloor$ as the pivot $x$ (returning nothing if
that call does), and splits the list by a three-way partition into the entries below $x$, equal
to $x$ and above $x$, with $b$ entries below and $e$ equal. If the current rank $r$ satisfies
$r < b$ it recurses on the lower part with rank $r$; if $b \le r < b + e$ it returns $x$;
otherwise it recurses on the upper part with rank $r - b - e$. -/
def medianOfMedians {α : Type u} [LinearOrder α] (xs : List α) (k : Nat) :
    TimeM Nat (Option α) :=
  let rec loop : Nat → List α → Nat → TimeM Nat (Option α)
    | 0, _, _ => pure none
    | fuel + 1, ys, rank =>
        if ys.length ≤ 140 then quickselect ys rank else do
          let medians ← medianOfMediansGroups ys
          let pivot ← loop fuel medians (medians.length / 2)
          match pivot with
          | none => pure none
          | some x => do
              let parts ← partition3 x ys
              if rank < parts.below.length then
                loop fuel parts.below rank
              else if rank < parts.below.length + parts.equal.length then
                pure (some x)
              else
                loop fuel parts.above (rank - (parts.below.length + parts.equal.length))
  if k < xs.length then loop xs.length xs k else pure none

/-- **Median-of-medians selection is quickselect on short lists.** For every list $L$ of length
at most $140$ over a linearly ordered type and every natural number $k$, median-of-medians
selection of rank $k$ in $L$ coincides with timed quickselect of rank $k$ in $L$: both return
the same result and are charged the same number of comparisons. -/
theorem medianOfMedians_eq_quickselect_of_length_le {α : Type u} [LinearOrder α]
    (xs : List α) (k : Nat) (hlen : xs.length ≤ 140) :
    medianOfMedians xs k = quickselect xs k := by
  cases xs with
  | nil => simp [medianOfMedians, quickselect]
  | cons x xs =>
      have hlen' : xs.length + 1 ≤ 140 := by simpa using hlen
      by_cases hk : k < xs.length + 1
      · simp [medianOfMedians, medianOfMedians.loop, hk, hlen']
      · simp [medianOfMedians, quickselect, hk]

/-- **Out-of-range ranks cost no comparisons.** For every list $L$ over a linearly ordered type
and every natural number $k$ at least the length of $L$, median-of-medians selection of rank $k$
in $L$ returns nothing and is charged zero comparisons. -/
theorem medianOfMedians_eq_pure_none_of_length_le_rank {α : Type u} [LinearOrder α]
    (xs : List α) (k : Nat) (hk : xs.length ≤ k) :
    medianOfMedians xs k = pure none := by
  simp [medianOfMedians, Nat.not_lt.mpr hk]

/-- **Comparison bound for median-of-medians selection on short lists.** For every list $L$ of
length $n \le 140$ over a linearly ordered type and every natural number $k$, median-of-medians
selection of rank $k$ in $L$ is charged at most $80n$ comparisons. -/
theorem medianOfMedians_base_time {α : Type u} [LinearOrder α]
    (xs : List α) (k : Nat) (hlen : xs.length ≤ 140) :
    (medianOfMedians xs k).time ≤ 80 * xs.length := by
  rw [medianOfMedians_eq_quickselect_of_length_le xs k hlen]
  have hcost := quickselect_time xs k
  have hsub : xs.length - 1 ≤ 139 := by omega
  have hmul := Nat.mul_le_mul_left xs.length hsub
  omega

/-- **Correctness of median-of-medians selection on short lists.** Let $L$ be a list of length
at most $140$ over a linearly ordered type and let $k$ be a natural number. If median-of-medians
selection of rank $k$ in $L$ returns an element $x$, then $x$ occurs in $L$, the number of entries
of $L$ less than $x$, counted with multiplicity, is at most $k$, and $k$ is less than the number
of entries of $L$ that are at most $x$. -/
theorem medianOfMedians_base_correct {α : Type u} [LinearOrder α]
    {xs : List α} {k : Nat} {x : α} (hlen : xs.length ≤ 140)
    (hresult : (medianOfMedians xs k).ret = some x) :
    x ∈ xs ∧ xs.countP (fun y => decide (y < x)) ≤ k ∧
      k < xs.countP (fun y => decide (y ≤ x)) := by
  rw [medianOfMedians_eq_quickselect_of_length_le xs k hlen] at hresult
  exact quickselect_correct hresult

/-- Specification of the selection loop with budget `fuel` on a list `xs` over a linear order and
a rank `k`. A returned `x` occurs in `xs`, at most `k` entries of `xs` are less than `x` and more
than `k` entries are at most `x`. If `xs.length ≤ fuel` and `k < xs.length`, the loop returns an
entry. It charges at most `80 * xs.length` comparisons. -/
private theorem medianOfMedians_loop_spec {α : Type u} [LinearOrder α] (fuel : Nat)
    (xs : List α) (k : Nat) :
    (∀ x, (medianOfMedians.loop fuel xs k).ret = some x →
      x ∈ xs ∧ xs.countP (fun y => decide (y < x)) ≤ k ∧
        k < xs.countP (fun y => decide (y ≤ x))) ∧
      (xs.length ≤ fuel → k < xs.length → (medianOfMedians.loop fuel xs k).ret ≠ none) ∧
      (medianOfMedians.loop fuel xs k).time ≤ 80 * xs.length := by
  fun_induction medianOfMedians.loop fuel xs k with
  | case1 xs k => exact ⟨by simp, fun _ _ => by omega, by simp⟩
  | case2 fuel xs k hbase =>
    refine ⟨fun x => quickselect_correct, fun _ hk => ?_, ?_⟩
    · rw [ne_eq, quickselect_eq_none_iff]
      omega
    · rw [← medianOfMedians_eq_quickselect_of_length_le xs k hbase]
      exact medianOfMedians_base_time xs k hbase
  | case3 fuel xs k hbase ih1 ih2 ih3 =>
    have hm := medianOfMediansGroups_length xs
    have hg := medianOfMediansGroups_time xs
    obtain ⟨hcorrect, hexists, htime⟩ := ih1 (medianOfMediansGroups xs).ret
    simp only [ret_bind, time_bind]
    split
    · rename_i hnone
      simp only [ret_pure, time_pure]
      exact ⟨by simp, fun h _ => absurd hnone (hexists (by omega) (by omega)), by omega⟩
    rename_i pivot hpivot
    obtain ⟨hpmem, hprank⟩ := hcorrect pivot hpivot
    have hpmem := medianOfMediansGroups_mem hpmem
    have hgroups := medianOfMediansGroups_correct xs
    have hweak := medianOfMedians_weak_discard_bound (xs.toChunks 5) _ pivot
      (by simpa only [List.flatten_toChunks] using hgroups.length_eq.trans hm)
      (fun group hg => List.length_eq_of_mem_dropLast_toChunks 5 xs group hg) hgroups hprank
    simp only [List.flatten_toChunks] at hweak
    have hcompl := List.length_eq_countP_add_countP (fun y => decide (y < pivot)) (l := xs)
    simp only [decide_eq_true_eq, not_lt] at hcompl
    have hlength := partition3_length pivot xs
    have hlt := partition3_count_lt pivot xs
    have hle := partition3_count_le pivot xs
    have hpos : 0 < (partition3 pivot xs).ret.equal.length :=
      List.length_pos_of_mem (a := pivot) (by simp [partition3_equal_eq_filter, hpmem])
    obtain ⟨hperm, hbelow, hequal, habove⟩ := partition3_correct pivot xs
    simp only [ret_bind, time_bind, partition3_time]
    split
    · obtain ⟨h1, h2, h3⟩ := ih2 (partition3 pivot xs).ret
      refine ⟨fun x hx => ?_, fun _ _ => h2 (by omega) (by omega), by omega⟩
      obtain ⟨hx, h4, h5⟩ := h1 x hx
      have hxp := hbelow x hx
      rw [partition3_countP_eq_below pivot xs (fun y => decide (y < x)) (by grind) (by grind),
        partition3_countP_eq_below pivot xs (fun y => decide (y ≤ x)) (by grind) (by grind)]
      exact ⟨hperm.mem_iff.1 (by simp [hx]), h4, h5⟩
    · split
      · simp only [ret_pure, time_pure]
        refine ⟨fun x hx => ?_, by simp, by omega⟩
        obtain rfl : pivot = x := by simpa using hx
        exact ⟨hpmem, by omega, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := ih3 (partition3 pivot xs).ret
        refine ⟨fun x hx => ?_, fun _ _ => h2 (by omega) (by omega), by omega⟩
        obtain ⟨hx, h4, h5⟩ := h1 x hx
        have hxp := habove x hx
        rw [partition3_countP_eq_block_add_above pivot xs (fun y => decide (y < x))
            (by grind) (by grind),
          partition3_countP_eq_block_add_above pivot xs (fun y => decide (y ≤ x))
            (by grind) (by grind)]
        exact ⟨hperm.mem_iff.1 (by simp [hx]), by omega, by omega⟩

/-- **Correctness of median-of-medians selection.** Let $L$ be a list over a linearly ordered type
and let $k$ be a natural number. If median-of-medians selection of rank $k$ in $L$ returns an
element $x$, then $x$ occurs in $L$, the number of entries of $L$ less than $x$, counted with
multiplicity, is at most $k$, and $k$ is less than the number of entries of $L$ that are at
most $x$. -/
theorem medianOfMedians_correct {α : Type u} [LinearOrder α]
    {xs : List α} {k : Nat} {x : α} (hresult : (medianOfMedians xs k).ret = some x) :
    x ∈ xs ∧ xs.countP (fun y => decide (y < x)) ≤ k ∧
      k < xs.countP (fun y => decide (y ≤ x)) := by
  by_cases hk : k < xs.length
  · simp only [medianOfMedians, ite_eq_left hk] at hresult
    exact (medianOfMedians_loop_spec xs.length xs k).1 x hresult
  · simp [medianOfMedians, hk] at hresult

/-- **Median-of-medians selection succeeds on valid ranks.** For every list $L$ over a linearly
ordered type and every natural number $k$ less than the length of $L$, median-of-medians
selection of rank $k$ in $L$ returns some element. -/
theorem medianOfMedians_exists {α : Type u} [LinearOrder α]
    (xs : List α) (k : Nat) (hk : k < xs.length) :
    ∃ x, (medianOfMedians xs k).ret = some x := by
  have h := (medianOfMedians_loop_spec xs.length xs k).2.1 le_rfl hk
  simpa only [medianOfMedians, ite_eq_left hk] using Option.ne_none_iff_exists'.1 h

/-- **Median-of-medians selection fails exactly on out-of-range ranks.** For every list $L$ over
a linearly ordered type and every natural number $k$, median-of-medians selection of rank $k$ in
$L$ returns nothing if and only if $k$ is at least the length of $L$. -/
theorem medianOfMedians_eq_none_iff {α : Type u} [LinearOrder α] (xs : List α) (k : Nat) :
    (medianOfMedians xs k).ret = none ↔ xs.length ≤ k := by
  constructor
  · intro hnone
    by_contra hlen
    have hk : k < xs.length := by omega
    obtain ⟨x, hx⟩ := medianOfMedians_exists xs k hk
    rw [hnone] at hx
    cases hx
  · intro hk
    rw [medianOfMedians_eq_pure_none_of_length_le_rank xs k hk]
    rfl

/-- **Median-of-medians selection agrees with sorting.** For every list $L$ over a linearly
ordered type and every natural number $k$, median-of-medians selection of rank $k$ in $L$ returns
the entry at zero-based position $k$ of the insertion sort of $L$ by $\le$ when $k$ is less than
the length of $L$, and returns nothing otherwise. -/
theorem medianOfMedians_eq_getElem?_insertionSort {α : Type u} [LinearOrder α]
    (xs : List α) (k : Nat) :
    (medianOfMedians xs k).ret = (xs.insertionSort (· ≤ ·))[k]? := by
  cases hresult : (medianOfMedians xs k).ret with
  | none =>
      have hk := (medianOfMedians_eq_none_iff xs k).mp hresult
      symm
      exact List.getElem?_eq_none_iff.mpr (by simpa using hk)
  | some x =>
      obtain ⟨_, hlt, hle⟩ := medianOfMedians_correct hresult
      rw [← quickselect_eq_getElem?_insertionSort]
      exact (quickselect_eq_some_of_count_rank hlt hle).symm

/-- **Set rank of a median-of-medians result.** Let $L$ be a list without repeated entries over a
linear order and let $k \in \mathbb{N}$. If median-of-medians selection on $L$ at zero-based rank
$k$ returns an element $x$, then the set $\{y \in L : y \le x\}$ has exactly $k + 1$ elements. -/
theorem medianOfMedians_set_rank {α : Type u} [LinearOrder α]
    {xs : List α} {k : Nat} {x : α} (hnodup : xs.Nodup)
    (hresult : (medianOfMedians xs k).ret = some x) :
    (xs.toFinset.filter (fun y => y ≤ x)).card = k + 1 := by
  obtain ⟨hmem, hlt, hle⟩ := medianOfMedians_correct hresult
  have hequal : (partition3 x xs).ret.equal.length = 1 := by
    rw [partition3_equal_eq_filter, List.filter_eq x, List.length_replicate,
      List.count_eq_one_of_mem hnodup hmem]
  rw [partition3_count_lt] at hlt
  rw [partition3_count_le] at hle
  rw [hnodup.card_eq_countP, partition3_count_le, hequal]
  omega

/-- **One-based rank of a median-of-medians result.** Let $L$ be a list without repeated entries
over a linear order and let $i \ge 1$. If median-of-medians selection on $L$ at zero-based rank
$i - 1$ returns an element $x$, then the set $\{y \in L : y \le x\}$ has exactly $i$ elements. -/
theorem medianOfMedians_source_rank {α : Type u} [LinearOrder α]
    {xs : List α} (i : Nat) (hi : 0 < i) (hnodup : xs.Nodup) {x : α}
    (hresult : (medianOfMedians xs (i - 1)).ret = some x) :
    (xs.toFinset.filter (fun y => y ≤ x)).card = i := by
  have hrank := medianOfMedians_set_rank hnodup hresult
  omega

/-- **Median of medians selects every one-based rank.** Let $L$ be a list without repeated
entries over a linear order, of length $n$, and let $1 \le i \le n$. Then median-of-medians
selection on $L$ at zero-based rank $i - 1$ returns an element $x$ of $L$, and the set
$\{y \in L : y \le x\}$ has exactly $i$ elements. -/
theorem medianOfMedians_source_exists {α : Type u} [LinearOrder α]
    (xs : List α) (i : Nat) (hi : 0 < i) (hlen : i ≤ xs.length) (hnodup : xs.Nodup) :
    ∃ x, (medianOfMedians xs (i - 1)).ret = some x ∧ x ∈ xs ∧
      (xs.toFinset.filter (fun y => y ≤ x)).card = i := by
  obtain ⟨x, hx⟩ := medianOfMedians_exists xs (i - 1) (by omega)
  exact ⟨x, hx, (medianOfMedians_correct hx).1, medianOfMedians_source_rank i hi hnodup hx⟩

/-- **Median of medians finds the lower median.** Let $L$ be a nonempty list of length $n$ over a
linear order, and let $k = \lfloor (n - 1)/2 \rfloor$. Then median-of-medians selection on $L$ at
zero-based rank $k$ returns an element $x$ of $L$ such that at most $k$ entries of $L$ are less
than $x$ and more than $k$ entries of $L$ are at most $x$, where entries are counted with
repetition. -/
theorem medianOfMedians_lower_median {α : Type u} [LinearOrder α]
    (xs : List α) (hnonempty : 0 < xs.length) :
    ∃ x, (medianOfMedians xs ((xs.length - 1) / 2)).ret = some x ∧
      x ∈ xs ∧ xs.countP (fun y => decide (y < x)) ≤ (xs.length - 1) / 2 ∧
        (xs.length - 1) / 2 < xs.countP (fun y => decide (y ≤ x)) := by
  obtain ⟨x, hx⟩ := medianOfMedians_exists xs ((xs.length - 1) / 2) (by omega)
  exact ⟨x, hx, medianOfMedians_correct hx⟩

/-- **Median of medians finds the upper median.** Let $L$ be a nonempty list of length $n$ over a
linear order, and let $k = \lfloor n/2 \rfloor$. Then median-of-medians selection on $L$ at
zero-based rank $k$ returns an element $x$ of $L$ such that at most $k$ entries of $L$ are less
than $x$ and more than $k$ entries of $L$ are at most $x$, where entries are counted with
repetition. -/
theorem medianOfMedians_upper_median {α : Type u} [LinearOrder α]
    (xs : List α) (hnonempty : 0 < xs.length) :
    ∃ x, (medianOfMedians xs (xs.length / 2)).ret = some x ∧
      x ∈ xs ∧ xs.countP (fun y => decide (y < x)) ≤ xs.length / 2 ∧
        xs.length / 2 < xs.countP (fun y => decide (y ≤ x)) := by
  obtain ⟨x, hx⟩ := medianOfMedians_exists xs (xs.length / 2) (by omega)
  exact ⟨x, hx, medianOfMedians_correct hx⟩

/-- **Size budget for the two median-of-medians recursive calls.** Let $n$, $m$ and $p$ be natural
numbers with $n \ge 140$, $m \le \lfloor (n + 4)/5 \rfloor$ and
$p \le \lfloor 7n/10 \rfloor + 6$. Then $20m + 20p + n \le 20n$. -/
theorem medianOfMedians_child_size_budget (n m p : Nat) (hn : 140 ≤ n)
    (hm : m ≤ (n + 4) / 5) (hp : p ≤ 7 * n / 10 + 6) :
    20 * m + 20 * p + n ≤ 20 * n := by
  omega

/-- **Cost budget for one median-of-medians step.** Let $n$, $m$, $p$, $a$, $c_1$ and $c_2$ be
natural numbers with $n \ge 140$, $m \le \lfloor (n + 4)/5 \rfloor$,
$p \le \lfloor 7n/10 \rfloor + 6$, $c_1 \le 20am$ and $c_2 \le 20ap$. Then
$c_1 + c_2 + an \le 20an$. -/
theorem medianOfMedians_combine_time (n m p a leftCost rightCost : Nat)
    (hn : 140 ≤ n) (hm : m ≤ (n + 4) / 5) (hp : p ≤ 7 * n / 10 + 6)
    (hleft : leftCost ≤ 20 * a * m) (hright : rightCost ≤ 20 * a * p) :
    leftCost + rightCost + a * n ≤ 20 * a * n := by
  have hsize := medianOfMedians_child_size_budget n m p hn hm hp
  calc leftCost + rightCost + a * n
      ≤ 20 * a * m + 20 * a * p + a * n :=
        Nat.add_le_add (Nat.add_le_add hleft hright) (Nat.le_refl _)
    _ = a * (20 * m + 20 * p + n) := by
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm a 20]
    _ ≤ a * (20 * n) := Nat.mul_le_mul (Nat.le_refl a) hsize
    _ = 20 * a * n := by rw [← Nat.mul_assoc, Nat.mul_comm a 20]

/-- **Median of medians makes linearly many comparisons.** For every list $L$ of length $n$ over
a linear order and every $k \in \mathbb{N}$, median-of-medians selection on $L$ at rank $k$
charges at most $80n$ comparisons, where $n$ counts repeated entries.

Only order comparisons are charged; list construction, rank checks and recursion are free. -/
theorem medianOfMedians_time {α : Type u} [LinearOrder α] (xs : List α) (k : Nat) :
    (medianOfMedians xs k).time ≤ 80 * xs.length := by
  by_cases hk : k < xs.length
  · simpa only [medianOfMedians, ite_eq_left hk] using
      (medianOfMedians_loop_spec xs.length xs k).2.2
  · simp [medianOfMedians, hk]

/-- **Linear solution of the median-of-medians recurrence.** Let $T : \mathbb{N} \to \mathbb{N}$
and $a \in \mathbb{N}$. Suppose that $T(n) \le 20an$ for every $n \le 140$, and that for every
$n > 140$ there are $m, p \in \mathbb{N}$ with $m \le \lfloor (n + 4)/5 \rfloor$,
$p \le \lfloor 7n/10 \rfloor + 6$ and $T(n) \le T(m) + T(p) + an$. Then $T(n) \le 20an$ for
every $n \in \mathbb{N}$. -/
theorem medianOfMedians_linear_recurrence (T : Nat → Nat) (a : Nat)
    (hbase : ∀ n, n ≤ 140 → T n ≤ 20 * a * n)
    (hstep : ∀ n, 140 < n → ∃ m p,
      m ≤ (n + 4) / 5 ∧ p ≤ 7 * n / 10 + 6 ∧ T n ≤ T m + T p + a * n) :
    ∀ n, T n ≤ 20 * a * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 141 with hle | hge
    · exact hbase n (by omega)
    · have hgt : 140 < n := by omega
      obtain ⟨m, p, hm, hp, hT⟩ := hstep n hgt
      have hmn : m < n := by omega
      have hpn : p < n := by omega
      have hleft := ih m hmn
      have hright := ih p hpn
      have hcomb := medianOfMedians_combine_time n m p a (T m) (T p)
        (Nat.le_of_lt hgt) hm hp hleft hright
      exact Nat.le_trans hT hcomb

end Cslib.Algorithms.Lean.TimeM
