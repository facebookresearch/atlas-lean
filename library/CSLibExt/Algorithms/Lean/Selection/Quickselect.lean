/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.Partition
public import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic

/-!
# Deterministic quickselect

This module adapts selection by partitioning from Cormen, Leiserson, Rivest, and Stein,
*Introduction to Algorithms*, 4th ed., Section 9.2, to immutable lists. Ranks are zero-based,
the first element is the deterministic pivot, and a three-way partition handles duplicate ranks.

Each element comparison costs one tick; rank checks, dispatch, list construction, and recursion
are free. The proved bound is worst-case; there is no randomized or expected-linear claim.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM

universe u

variable {α : Type u} [LinearOrder α]

/-- **Quickselect.** Deterministic quickselect takes a list $L$ over a linear order and a
zero-based rank $k$ and returns an element or no element, together with its cost, the number
of element comparisons it makes. If $k \ge |L|$, it returns no element at no cost. Otherwise
it runs the following recursion, starting from the list $L$ and the rank $k$. On an empty list
it returns no element. On a list with first entry $p$ and remaining entries $T$, and a rank
$r$, it forms the three-way partition of $T$ around $p$, with blocks $B$, $E$, $A$ of entries
below, equal to and above $p$, at a cost of $|T|$ comparisons. If $r < |B|$, it recurses on
$B$ with rank $r$; if $|B| \le r < |B| + |E| + 1$, it returns $p$; otherwise it recurses on
$A$ with rank $r - (|B| + |E| + 1)$.

The recursion carries a fuel counter that starts at $|L|$ and drops by one per call, and it
returns no element when the fuel is exhausted; since every recursive call is on a strictly
shorter list, the fuel never runs out on a nonempty list. -/
def quickselect (xs : List α) (k : Nat) : TimeM Nat (Option α) :=
  let rec loop : Nat → List α → Nat → TimeM Nat (Option α)
    | 0, _, _ => pure none
    | _ + 1, [], _ => pure none
    | fuel + 1, pivot :: tail, rank => do
        let parts ← partition3 pivot tail
        if rank < parts.below.length then
          loop fuel parts.below rank
        else if rank < parts.below.length + parts.equal.length + 1 then
          return some pivot
        else
          loop fuel parts.above
            (rank - (parts.below.length + parts.equal.length + 1))
  if k < xs.length then loop xs.length xs k else pure none

/-- **Counting through the below block.** Let $L$ be a list over a linear order, let $p$ be an
element, let $q$ be a Boolean predicate on the elements, and let $B$, $E$, $A$ be the blocks of
entries below, equal to and above $p$ in the three-way partition of $L$ around $p$. If $q$ is
false on every entry of $E$ and on every entry of $A$, then the number of entries of $L$
satisfying $q$ equals the number of entries of $B$ satisfying $q$, both counted with
multiplicity. -/
theorem partition3_countP_eq_below {α : Type u} [LinearOrder α]
    (pivot : α) (xs : List α) (p : α → Bool)
    (hequal : ∀ x ∈ (partition3 pivot xs).ret.equal, p x = false)
    (habove : ∀ x ∈ (partition3 pivot xs).ret.above, p x = false) :
    xs.countP p = (partition3 pivot xs).ret.below.countP p := by
  have he := List.countP_eq_zero.2 fun x hx => Bool.ne_true_of_eq_false (hequal x hx)
  have ha := List.countP_eq_zero.2 fun x hx => Bool.ne_true_of_eq_false (habove x hx)
  rw [← (partition3_correct pivot xs).1.countP_eq p]
  simp [he, ha]

/-- **Counting through the above block.** Let $L$ be a list over a linear order, let $p$ be an
element, let $q$ be a Boolean predicate on the elements, and let $B$, $E$, $A$ be the blocks of
entries below, equal to and above $p$ in the three-way partition of $L$ around $p$. If $q$ is
true on every entry of $B$ and on every entry of $E$, then the number of entries of $L$
satisfying $q$ equals $|B| + |E|$ plus the number of entries of $A$ satisfying $q$, all counted
with multiplicity. -/
theorem partition3_countP_eq_block_add_above {α : Type u} [LinearOrder α]
    (pivot : α) (xs : List α) (p : α → Bool)
    (hbelow : ∀ x ∈ (partition3 pivot xs).ret.below, p x = true)
    (hequal : ∀ x ∈ (partition3 pivot xs).ret.equal, p x = true) :
    xs.countP p = (partition3 pivot xs).ret.below.length +
      (partition3 pivot xs).ret.equal.length + (partition3 pivot xs).ret.above.countP p := by
  rw [← (partition3_correct pivot xs).1.countP_eq p, List.countP_append, List.countP_append,
    List.countP_eq_length.2 hbelow, List.countP_eq_length.2 hequal]

/-- **Entries below the pivot.** Let $L$ be a list over a linear order, let $p$ be an element,
and let $B$ be the block of entries below $p$ in the three-way partition of $L$ around $p$.
Then the number of entries of $L$ that are strictly less than $p$, counted with multiplicity,
equals $|B|$. -/
theorem partition3_count_lt {α : Type u} [LinearOrder α] (pivot : α) (xs : List α) :
    xs.countP (fun x => decide (x < pivot)) = (partition3 pivot xs).ret.below.length := by
  rw [List.countP_eq_length_filter, partition3_below_eq_filter]

/-- **Entries at most the pivot.** Let $L$ be a list over a linear order, let $p$ be an element,
and let $B$ and $E$ be the blocks of entries below and equal to $p$ in the three-way partition
of $L$ around $p$. Then the number of entries of $L$ that are at most $p$, counted with
multiplicity, equals $|B| + |E|$. -/
theorem partition3_count_le {α : Type u} [LinearOrder α] (pivot : α) (xs : List α) :
    xs.countP (fun x => decide (x ≤ pivot)) =
      (partition3 pivot xs).ret.below.length + (partition3 pivot xs).ret.equal.length := by
  obtain ⟨-, hbelow, hequal, habove⟩ := partition3_correct pivot xs
  rw [partition3_countP_eq_block_add_above pivot xs _
    (fun x hx => by simp [(hbelow x hx).le]) (fun x hx => by simp [hequal x hx])]
  simpa using habove

/-- Let $p$ be the head of a list over a linear order and let $q$ be a downward-closed Boolean
predicate. Partition the tail into blocks below, equal to and above $p$. If $q$ holds at $p$,
the count of matches in the list is one plus the sizes of the first two blocks plus the count
in the last block. Otherwise it is the count in the first block. -/
private theorem countP_cons_partition3 (pivot : α) (xs : List α) (p : α → Bool)
    (hp : ∀ a b, a ≤ b → p b = true → p a = true) :
    (pivot :: xs).countP p =
      if p pivot then (partition3 pivot xs).ret.below.length +
        (partition3 pivot xs).ret.equal.length + 1 + (partition3 pivot xs).ret.above.countP p
      else (partition3 pivot xs).ret.below.countP p := by
  obtain ⟨-, hbelow, hequal, habove⟩ := partition3_correct pivot xs
  split <;> rename_i hpivot
  · rw [List.countP_cons_of_pos hpivot, partition3_countP_eq_block_add_above pivot xs p
      (fun x hx => hp _ _ (hbelow x hx).le hpivot) (fun x hx => by rwa [hequal x hx])]
    omega
  · rw [List.countP_cons_of_neg hpivot, partition3_countP_eq_below pivot xs p
      (fun x hx => by rwa [hequal x hx, Bool.eq_false_iff])
      (fun x hx => Bool.eq_false_iff.mpr fun h => hpivot (hp _ _ (habove x hx).le h))]

/-- On a list of length $n$ over a linear order, with at least $n$ units of fuel and any natural
rank $k$, the loop makes at most $\binom{n}{2}$ comparisons and returns no element exactly when
$n \le k$. If it returns $x$, then $x$ occurs in the list, at most $k$ entries are less than
$x$, and more than $k$ entries are at most $x$. -/
private theorem quickselect_loop_spec (fuel : Nat) (xs : List α) (k : Nat)
    (hlen : xs.length ≤ fuel) :
    ((quickselect.loop fuel xs k).ret = none ↔ xs.length ≤ k) ∧
      (∀ x, (quickselect.loop fuel xs k).ret = some x → x ∈ xs ∧
        xs.countP (fun y => decide (y < x)) ≤ k ∧ k < xs.countP (fun y => decide (y ≤ x))) ∧
      (quickselect.loop fuel xs k).time ≤ xs.length.choose 2 := by
  fun_induction quickselect.loop fuel xs k with
  | case1 xs k => simp_all
  | case2 fuel k => simp
  | case3 fuel pivot tail k ihBelow ihAbove =>
    obtain ⟨hperm, hbelow, -, habove⟩ := partition3_correct pivot tail
    have hlength := partition3_length pivot tail
    have hcountLT := fun x => countP_cons_partition3 pivot tail (fun y => decide (y < x))
      fun _ _ hab hb => decide_eq_true (hab.trans_lt (of_decide_eq_true hb))
    have hcountLE := fun x => countP_cons_partition3 pivot tail (fun y => decide (y ≤ x))
      fun _ _ hab hb => decide_eq_true (hab.trans (of_decide_eq_true hb))
    have hpivotLT := partition3_count_lt pivot tail
    have hpivotLE := partition3_count_le pivot tail
    simp only [List.length_cons] at hlen ⊢
    simp only [ret_bind, time_bind, partition3_time]
    rw [Nat.choose_succ_succ tail.length 1, Nat.choose_one_right]
    generalize (partition3 pivot tail).ret = parts at *
    split
    · obtain ⟨hnone, hsome, htime⟩ := ihBelow parts (by omega)
      refine ⟨hnone.trans (by omega), fun x hx => ?_,
        Nat.add_le_add_left (htime.trans (Nat.choose_le_choose 2 (by omega))) _⟩
      obtain ⟨hxBelow, hlt, hle⟩ := hsome x hx
      have hxp := hbelow x hxBelow
      have hxTail : x ∈ tail := hperm.mem_iff.mp (by simp [hxBelow])
      rw [hcountLT x, hcountLE x]
      simp [hxTail, not_lt_of_ge hxp.le, not_le_of_gt hxp, hlt, hle]
    · split
      · refine ⟨by simp; omega, fun x hx => ?_, by simp⟩
        obtain rfl : pivot = x := by simpa using hx
        simp [hpivotLT, hpivotLE]
        omega
      · obtain ⟨hnone, hsome, htime⟩ := ihAbove parts (by omega)
        refine ⟨hnone.trans (by omega), fun x hx => ?_,
          Nat.add_le_add_left (htime.trans (Nat.choose_le_choose 2 (by omega))) _⟩
        obtain ⟨hxAbove, hlt, hle⟩ := hsome x hx
        have hpx := habove x hxAbove
        have hxTail : x ∈ tail := hperm.mem_iff.mp (by simp [hxAbove])
        rw [hcountLT x, hcountLE x]
        simp [hxTail, hpx, hpx.le]
        omega

/-- **Quickselect fails exactly out of range.** Let $L$ be a list over a linear order and let
$k$ be a natural number. Quickselect on $L$ with zero-based rank $k$ returns no element if and
only if $|L| \le k$. -/
theorem quickselect_eq_none_iff (xs : List α) (k : Nat) :
    (quickselect xs k).ret = none ↔ xs.length ≤ k := by
  by_cases hk : k < xs.length
  · simpa [quickselect, hk] using (quickselect_loop_spec xs.length xs k le_rfl).1
  · simp [quickselect, hk]
    omega

/-- **Correctness of quickselect.** Let $L$ be a list over a linear order and let $k$ be a
natural number. If quickselect on $L$ with zero-based rank $k$ returns an element $x$, then $x$
is an entry of $L$, and, counting entries of $L$ with multiplicity, the number of entries less
than $x$ is at most $k$ and $k$ is less than the number of entries at most $x$.

Thus $x$ occupies zero-based position $k$ in the sorted order of $L$, also when $x$ is repeated. -/
theorem quickselect_correct {xs : List α} {k : Nat} {x : α}
    (hresult : (quickselect xs k).ret = some x) :
    x ∈ xs ∧
      xs.countP (fun y => decide (y < x)) ≤ k ∧
      k < xs.countP (fun y => decide (y ≤ x)) := by
  by_cases hk : k < xs.length
  · exact (quickselect_loop_spec xs.length xs k le_rfl).2.1 x
      (by simpa [quickselect, hk] using hresult)
  · simp [quickselect, hk] at hresult

private theorem getElem?_eq_some_of_count_rank {ys : List α} {k : Nat} {x : α}
    (hsorted : ys.Pairwise (· ≤ ·))
    (hlt : ys.countP (fun y => decide (y < x)) ≤ k)
    (hle : k < ys.countP (fun y => decide (y ≤ x))) : ys[k]? = some x := by
  induction ys generalizing k with
  | nil => simp at hle
  | cons a tail ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
      have hax : a ≤ x := by
        by_contra h
        have hxa : x < a := lt_of_not_ge h
        have hzero : tail.countP (fun y => decide (y ≤ x)) = 0 :=
          List.countP_eq_zero.2 fun y hy => by
            simp [not_le_of_gt (hxa.trans_le (hhead y hy))]
        simp [hzero, not_le_of_gt hxa] at hle
      cases k with
      | zero =>
          have hxa : x ≤ a := by
            by_contra h
            have hltax : a < x := lt_of_not_ge h
            simp [hltax] at hlt
          simp [le_antisymm hax hxa]
      | succ k =>
          have hleTail : k < tail.countP (fun y => decide (y ≤ x)) := by
            simp [hax] at hle
            omega
          have hltTail : tail.countP (fun y => decide (y < x)) ≤ k := by
            by_cases hltax : a < x
            · simp [hltax] at hlt
              omega
            · have hxa : x ≤ a := le_of_not_gt hltax
              have hzero : tail.countP (fun y => decide (y < x)) = 0 :=
                List.countP_eq_zero.2 fun y hy => by
                  simp [not_lt_of_ge (hxa.trans (hhead y hy))]
              simp [hzero]
          simpa only [List.getElem?_cons_succ] using ih htail hltTail hleTail

/-- **Quickselect agrees with sorting.** Let $L$ be a list over a linear order, let $S$ be the
insertion sort of $L$ in nondecreasing order, and let $k$ be a natural number. If $k < |L|$,
quickselect on $L$ with zero-based rank $k$ returns the entry of $S$ at zero-based position $k$;
if $k \ge |L|$, it returns no element. -/
theorem quickselect_eq_getElem?_insertionSort (xs : List α) (k : Nat) :
    (quickselect xs k).ret = (xs.insertionSort (· ≤ ·))[k]? := by
  cases hresult : (quickselect xs k).ret with
  | none =>
      have hk := (quickselect_eq_none_iff xs k).mp hresult
      symm
      exact List.getElem?_eq_none_iff.mpr (by simpa using hk)
  | some x =>
      obtain ⟨_, hlt, hle⟩ := quickselect_correct hresult
      have hperm := List.perm_insertionSort (fun a b : α => a ≤ b) xs
      have hltSort := hperm.countP_eq (fun y => decide (y < x))
      have hleSort := hperm.countP_eq (fun y => decide (y ≤ x))
      symm
      apply getElem?_eq_some_of_count_rank (List.pairwise_insertionSort _ xs)
      · omega
      · omega

/-- **Rank inequalities determine the quickselect value.** Let $L$ be a list over a linear
order, let $k$ be a natural number and let $x$ be an element. Counting entries of $L$ with
multiplicity, if the number of entries less than $x$ is at most $k$ and $k$ is less than the
number of entries at most $x$, then quickselect on $L$ with zero-based rank $k$ returns $x$. -/
theorem quickselect_eq_some_of_count_rank {α : Type u} [LinearOrder α]
    {xs : List α} {k : Nat} {x : α}
    (hlt : xs.countP (fun y => decide (y < x)) ≤ k)
    (hle : k < xs.countP (fun y => decide (y ≤ x))) :
    (quickselect xs k).ret = some x := by
  rw [quickselect_eq_getElem?_insertionSort]
  have hperm := List.perm_insertionSort (fun a b : α => a ≤ b) xs
  apply getElem?_eq_some_of_count_rank (List.pairwise_insertionSort _ xs)
  · simpa only [hperm.countP_eq (fun y => decide (y < x))] using hlt
  · simpa only [hperm.countP_eq (fun y => decide (y ≤ x))] using hle

/-- **Worst-case comparison bound for quickselect.** For every list $L$ over a linear order, of
length $n$, and every natural number $k$, quickselect on $L$ with rank $k$ makes at most
$n(n-1)/2$ comparisons. -/
theorem quickselect_time (xs : List α) (k : Nat) :
    (quickselect xs k).time ≤ xs.length * (xs.length - 1) / 2 := by
  rw [← Nat.choose_two_right]
  by_cases hk : k < xs.length
  · simpa [quickselect, hk] using (quickselect_loop_spec xs.length xs k le_rfl).2.2
  · simp [quickselect, hk]

end Cslib.Algorithms.Lean.TimeM
