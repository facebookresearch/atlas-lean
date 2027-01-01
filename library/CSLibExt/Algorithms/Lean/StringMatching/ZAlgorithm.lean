/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM

import Batteries.Data.Vector.Lemmas

/-!
# Z algorithm

Gusfield's linear Z-box algorithm computes the maximal common-prefix length at every suffix.
The source leaves its first entry undefined; this module completes it with `Z[0] = n`.
Boxes use zero-based half-open endpoints, and exhaustion performs no symbol comparison.

## Main definitions and statements

`computeZ` returns every Z value. `computeZ_prefix_iff` characterizes all bounded matching
prefixes, and `computeZ_getElem_le` bounds each suffix value. `computeZ_time_le` and
`computeZ_time_ge` give the linear event bounds. The separate repeated-input vector and time
theorems, and `computeZ_replicate_push_time`, give exact witness-family behavior.

## Implementation notes

For a lawful equality test, private proofs maintain correct earlier entries and, for a box that
ends past the current index, its match with a prefix.
Short copies transfer a known mismatch; extension transfers its seed and then compares directly.
The frontier potential bounds successes, while each extension has at most one actual failure.
The cost counts executed positive-index visits and actual symbol comparisons. Allocation,
indexing, updates, arithmetic and other control operations are free in this event model.

Retained Lean is authored by Codex at Adam Kiezun's explicit selection.

## References

Dan Gusfield, *Algorithms on Strings, Trees, and Sequences*, Cambridge University Press, 1997,
Sections 1.3-1.4, pages 7-10. The printed final strict endpoint bound on page 10 is corrected
to a non-strict bound; an actual box can end at the last character.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StringMatching

universe u

@[no_expose] private def extendPrefix {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) (i : Fin n) (q : Fin (n - i.val + 1)) :
    TimeM Nat (Fin (n - i.val + 1)) :=
  if h : i.val + q.val < n then do
    TimeM.tick 1
    if input[q.val]'(by omega) == input[i.val + q.val]'h then
      extendPrefix input i ⟨q.val + 1, by omega⟩
    else
      pure q
  else
    pure q
termination_by n - (i.val + q.val)

private theorem extendPrefix_ge {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) (i : Fin n) (q : Fin (n - i.val + 1)) :
    q.val ≤ (extendPrefix input i q).ret.val := by
  fun_induction extendPrefix input i q with
  | case1 q h ih =>
    simp only [TimeM.ret_bind]
    split
    · exact Nat.le_trans (Nat.le_succ _) ih
    · simp
  | case2 => simp

private theorem extendPrefix_time {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) (i : Fin n) (q : Fin (n - i.val + 1)) :
    (extendPrefix input i q).time = (extendPrefix input i q).ret.val - q.val +
      if i.val + (extendPrefix input i q).ret.val < n then 1 else 0 := by
  fun_induction extendPrefix input i q with
  | case1 q h ih =>
    have := extendPrefix_ge input i ⟨q.val + 1, by omega⟩
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    split
    · simp only at ih this ⊢
      omega
    · simp [h]
  | case2 q h => simp [h]

@[no_expose] private def Agrees {α : Type u} {n : Nat}
    (input : Vector α n) (i q : Nat) : Prop :=
  ∀ k < q, input[k]? = input[i + k]?

@[no_expose] private def IsZ {α : Type u} {n : Nat}
    (input : Vector α n) (i z : Nat) : Prop :=
  i + z ≤ n ∧ Agrees input i z ∧ (i + z = n ∨ input[z]? ≠ input[i + z]?)

private theorem extendPrefix_isZ {α : Type u} [BEq α] [LawfulBEq α] {n : Nat}
    (input : Vector α n) (i : Fin n) (q : Fin (n - i.val + 1))
    (hq : Agrees input i.val q.val) : IsZ input i.val (extendPrefix input i q).ret.val := by
  fun_induction extendPrefix input i q with
  | case1 q h ih =>
    simp only [TimeM.ret_bind]
    split
    · refine ih fun k hk => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hq k hk
      · rw [Vector.getElem?_eq_getElem h, Vector.getElem?_eq_getElem (by omega)]
        simp_all
    · grind [IsZ]
  | case2 q h => simp only [TimeM.ret_pure]; grind [IsZ]

private theorem isZ_prefix_iff {α : Type u} {n : Nat} (input : Vector α n)
    (i z : Nat) (hz : IsZ input i z) (q : Nat) :
    q ≤ z ↔ q ≤ n - i ∧ input.toList.take q = (input.toList.drop i).take q := by
  have ht : input.toList.take q = (input.toList.drop i).take q ↔ Agrees input i q := by
    simp only [List.ext_getElem?_iff, List.getElem?_take, List.getElem?_drop,
      Vector.getElem?_toList, Agrees]
    grind
  grind [IsZ, Agrees]

private theorem isZ_unique {α : Type u} {n : Nat} (input : Vector α n)
    (i z w : Nat) (hz : IsZ input i z) (hw : IsZ input i w) : z = w := by
  grind [IsZ, Agrees]

private structure ZState (n : Nat) where
  table : Vector Nat n
  left : Nat
  right : Fin (n + 1)

@[no_expose] private def zStep {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) (i : Fin n) (s : ZState n) : TimeM Nat (ZState n) := do
  TimeM.tick 1
  if hi : i.val < s.right.val then
    let j := i.val - s.left
    let b : Fin (n - i.val + 1) := ⟨s.right.val - i.val, by omega⟩
    if s.table[j]'(by omega) < b.val then
      pure { s with table := s.table.set i.val s.table[j] }
    else
      let q ← extendPrefix input i b
      pure ⟨s.table.set i.val q.val, i.val, ⟨i.val + q.val, by omega⟩⟩
  else
    let q ← extendPrefix input i ⟨0, by omega⟩
    if q.val = 0 then
      pure { s with table := s.table.set i.val 0 }
    else
      pure ⟨s.table.set i.val q.val, i.val, ⟨i.val + q.val, by omega⟩⟩

@[no_expose] private def zScan {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) (i : Nat) (s : ZState n) : TimeM Nat (Vector Nat n) :=
  if h : i < n then do
    let s ← zStep input ⟨i, h⟩ s
    zScan input (i + 1) s
  else
    pure s.table
termination_by n - i

/-- **Z-algorithm.** Given a word $s = s_0 \dots s_{n-1}$ over a type $\alpha$ with a Boolean
equality test, Gusfield's Z-box algorithm returns an array $Z$ of $n$ natural numbers with
$Z_0 = n$. It visits $i = 1, \dots, n - 1$ in turn, keeping a box $[\ell, r)$, initially empty,
that is the rightmost match of a prefix of $s$ found so far. If $\ell \le i < r$ and
$Z_{i - \ell} < r - i$, it sets $Z_i = Z_{i - \ell}$. Otherwise it finds $Z_i$ by comparing
symbols directly, starting at offset $r - i$ if $i < r$ and at offset $0$ if not, and if
$Z_i > 0$ the box becomes $[i, i + Z_i)$. When the equality test is lawful, $Z_i$ is the length
of the longest common prefix of $s$ and its suffix $s_i \dots s_{n-1}$. The cost counts one unit
for each visited position $i \ge 1$ and one unit for each symbol comparison; on the empty word the
result is empty with cost $0$. -/
public def computeZ {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) : TimeM Nat (Vector Nat n) :=
  if h : 0 < n then
    zScan input 1 ⟨(Vector.replicate n 0).set 0 n h, 0, ⟨0, by omega⟩⟩
  else
    pure (Vector.replicate n 0)

@[no_expose] private def StateInv {α : Type u} {n : Nat}
    (input : Vector α n) (i : Nat) (s : ZState n) : Prop :=
  (∀ j : Fin n, 1 ≤ j.val → j.val < i → IsZ input j.val s.table[j.val]) ∧
    (i < s.right.val → 1 ≤ s.left ∧ s.left < i ∧
      Agrees input s.left (s.right.val - s.left))

private theorem zStep_inv {α : Type u} [BEq α] [LawfulBEq α] {n : Nat}
    (input : Vector α n) (i : Fin n) (s : ZState n) (hi : 1 ≤ i.val)
    (hs : StateInv input i.val s) : StateInv input (i.val + 1) (zStep input i s).ret := by
  have hset (z : Nat) (hz : IsZ input i.val z) (j : Fin n) (hj : 1 ≤ j.val)
      (hji : j.val < i.val + 1) : IsZ input j.val (s.table.set i.val z)[j.val] := by
    grind [StateInv]
  rw [zStep]
  simp only [TimeM.ret_bind]
  split
  · rename_i hins
    obtain ⟨hL, hLi, hbox⟩ := hs.2 hins
    have hz := hs.1 ⟨i.val - s.left, by omega⟩ (by simp; omega) (by simp; omega)
    have hbt (k : Nat) (hk : i.val + k < s.right.val) :
        input[i.val - s.left + k]? = input[i.val + k]? := by
      simpa only [show s.left + (i.val - s.left + k) = i.val + k by omega] using
        hbox (i.val - s.left + k) (by omega)
    simp only [IsZ, Agrees] at hz
    split
    · exact ⟨hset _ ⟨by omega, fun k hk => (hz.2.1 k hk).trans (hbt k (by omega)), Or.inr
        (by rw [← hbt _ (by omega)]; exact hz.2.2.resolve_left (by omega))⟩, by grind⟩
    · have he := extendPrefix_isZ input i ⟨s.right.val - i.val, by omega⟩ (by grind [Agrees])
      exact ⟨hset _ he, fun _ => ⟨hi, by simp, by simpa using he.2.1⟩⟩
  · have he := extendPrefix_isZ input i ⟨0, by omega⟩ (by simp [Agrees])
    simp only [TimeM.ret_bind]
    split
    · exact ⟨hset _ (by simp_all), fun h => by grind⟩
    · exact ⟨hset _ he, fun _ => ⟨hi, by simp, by simpa using he.2.1⟩⟩

private theorem zScan_isZ {α : Type u} [BEq α] [LawfulBEq α] {n : Nat}
    (input : Vector α n) (i : Nat) (s : ZState n) (hi : 1 ≤ i)
    (hs : StateInv input i s) (j : Fin n) (hj : 1 ≤ j.val) :
    IsZ input j.val (zScan input i s).ret[j.val] := by
  fun_induction zScan input i s with
  | case1 i s h ih => simpa using ih _ (by omega) (zStep_inv input ⟨i, h⟩ s hi hs)
  | case2 i s h => exact hs.1 j hj (by omega)

private theorem zStep_table {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) (i : Fin n) (s : ZState n) :
    ∃ z ≤ n - i.val, (zStep input i s).ret.table = s.table.set i.val z := by
  rw [zStep]
  simp only [TimeM.ret_bind]
  split <;> [skip; simp only [TimeM.ret_bind]] <;> split
  all_goals refine ⟨_, ?_, rfl⟩; omega

private theorem zScan_table {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) (i : Nat) (s : ZState n)
    (hs : ∀ j : Fin n, s.table[j.val] ≤ n - j.val) (j : Fin n) :
    (zScan input i s).ret[j.val] ≤ n - j.val ∧
      (j.val < i → (zScan input i s).ret[j.val] = s.table[j.val]) := by
  fun_induction zScan input i s with
  | case1 i s h ih =>
    obtain ⟨z, hz, ht⟩ := zStep_table input ⟨i, h⟩ s
    have := ih (zStep input ⟨i, h⟩ s).ret (by grind)
    simp only [TimeM.ret_bind]
    grind
  | case2 i s h => exact ⟨hs j, fun _ => rfl⟩

/-- **The first Z-value is the word length.** Let $\alpha$ be a type with a Boolean equality
test. For every nonempty word of length $n$ over $\alpha$, the Z-array $Z$ computed by the
Z-algorithm has $Z_0 = n$.

Gusfield leaves this entry undefined; this convention completes it. -/
public theorem computeZ_zero {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) (h : 0 < n) : (computeZ input).ret[0] = n := by
  rw [computeZ, dite_eq_left h]
  exact ((zScan_table input 1 _ (by grind) ⟨0, h⟩).2 (by simp)).trans (by simp)

private theorem stateInv_one {α : Type u} {n : Nat} (input : Vector α n) (t : Vector Nat n) :
    StateInv input 1 ⟨t, 0, ⟨0, by omega⟩⟩ :=
  ⟨fun _ _ _ => by omega, by simp⟩

private theorem computeZ_isZ {α : Type u} [BEq α] [LawfulBEq α] {n : Nat}
    (input : Vector α n) (i : Fin n) : IsZ input i.val (computeZ input).ret[i.val] := by
  have hn := i.isLt
  by_cases hi : i.val = 0
  · simp only [hi, computeZ_zero input (show 0 < n by omega)]
    exact ⟨by omega, fun k _ => by simp, Or.inl (by omega)⟩
  · rw [computeZ, dite_eq_left (by omega)]
    exact zScan_isZ input 1 _ (by omega) (stateInv_one input _) i (by omega)

/-- **Z-values are longest common prefix lengths.** Let $\alpha$ be a type with a lawful Boolean
equality test, let $s = s_0 \dots s_{n-1}$ be a word over $\alpha$, and let $Z$ be the Z-array
computed by the Z-algorithm on $s$. For every position $i < n$ and every natural number $q$,
$q \le Z_i$ holds if and only if $q \le n - i$ and $s_k = s_{i+k}$ for all $k < q$. Hence $Z_i$ is
the length of the longest common prefix of $s$ and its suffix $s_i \dots s_{n-1}$. -/
public theorem computeZ_prefix_iff {α : Type u} [BEq α] [LawfulBEq α] {n : Nat}
    (input : Vector α n) (i : Fin n) (q : Nat) :
    q ≤ (computeZ input).ret[i.val] ↔ q ≤ n - i.val ∧
      input.toList.take q = (input.toList.drop i.val).take q :=
  isZ_prefix_iff input i.val _ (computeZ_isZ input i) q

/-- **Z-values are at most the suffix length.** Let $\alpha$ be a type with a Boolean equality
test, not necessarily lawful, and let $s$ be a word of length $n$ over $\alpha$. For every position
$i < n$, the entry at $i$ of the Z-array computed by the Z-algorithm on $s$ is at most $n - i$. -/
public theorem computeZ_getElem_le {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) (i : Fin n) : (computeZ input).ret[i.val] ≤ n - i.val := by
  rw [computeZ, dite_eq_left (Nat.zero_lt_of_lt i.isLt)]
  exact (zScan_table input 1 _ (by grind) i).1

private theorem zStep_cost {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) (i : Fin n) (s : ZState n) (hi : 1 ≤ i.val) :
    1 ≤ (zStep input i s).time ∧ (zStep input i s).time + max 1 s.right.val ≤
      2 + max 1 (zStep input i s).ret.right.val := by
  rw [zStep]
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  split
  · split
    · simp
    · have hg := extendPrefix_ge input i ⟨s.right.val - i.val, by omega⟩
      have hc := extendPrefix_time input i ⟨s.right.val - i.val, by omega⟩
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure] at hg hc ⊢
      grind
  · have hc := extendPrefix_time input i ⟨0, by omega⟩
    simp only [TimeM.ret_bind, TimeM.time_bind] at hc ⊢
    split <;> simp only [TimeM.ret_pure, TimeM.time_pure] <;> grind

private theorem zScan_time {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) (i : Nat) (s : ZState n) (hi : 1 ≤ i) :
    n - i ≤ (zScan input i s).time ∧
      (zScan input i s).time ≤ 2 * (n - i) + n - max 1 s.right.val := by
  fun_induction zScan input i s with
  | case1 i s h ih =>
    have hs := zStep_cost input ⟨i, h⟩ s hi
    have ih := ih (zStep input ⟨i, h⟩ s).ret (by omega)
    simp only [TimeM.time_bind]
    omega
  | case2 i s h => simp only [TimeM.time_pure]; omega

/-- **Linear upper bound for the Z-algorithm.** Let $\alpha$ be a type with a Boolean equality
test, not necessarily lawful. On every word of length $n$ over $\alpha$, the Z-algorithm has cost
at most $3(n - 1)$, read as $0$ when $n = 0$, where the cost counts one unit for each visited
position $i \ge 1$ and one unit for each symbol comparison. -/
public theorem computeZ_time_le {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) : (computeZ input).time ≤ 3 * (n - 1) := by
  rw [computeZ]
  split
  · rename_i h
    have := (zScan_time input 1
      ⟨(Vector.replicate n 0).set 0 n h, 0, ⟨0, by omega⟩⟩ (by omega)).2
    simp only at this
    omega
  · simp

/-- **Linear lower bound for the Z-algorithm.** Let $\alpha$ be a type with a Boolean equality
test, not necessarily lawful. On every word of length $n$ over $\alpha$, the Z-algorithm has cost
at least $n - 1$, where the cost counts one unit for each visited position $i \ge 1$ and one unit
for each symbol comparison. -/
public theorem computeZ_time_ge {α : Type u} [BEq α] {n : Nat}
    (input : Vector α n) : n - 1 ≤ (computeZ input).time := by
  rw [computeZ]
  split
  · exact (zScan_time input 1 _ (by omega)).1
  · simp only [TimeM.time_pure]
    omega

private theorem isZ_replicate {α : Type u} (a : α) (n i : Nat) (hi : i ≤ n) :
    IsZ (Vector.replicate n a) i (n - i) := by
  grind [IsZ, Agrees]

/-- **Z-array of a repeated symbol.** Let $\alpha$ be a type with a lawful Boolean equality
test, let $a \in \alpha$ and $n \in \mathbb{N}$. The Z-array computed by the Z-algorithm on the word
$a^n$ has entry $n - i$ at every position $i < n$. -/
public theorem computeZ_replicate {α : Type u} [BEq α] [LawfulBEq α]
    (a : α) (n : Nat) :
    (computeZ (Vector.replicate n a)).ret = Vector.ofFn (fun i : Fin n => n - i.val) := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn hi]
  exact isZ_unique _ i _ _ (computeZ_isZ (Vector.replicate n a) ⟨i, hi⟩)
    (isZ_replicate a n i hi.le)

/- Let the equality test be lawful, let `N ≤ m`, let the Z-value at every position `1 ≤ i < m` of an
input of length `m` be `N - i`, and let the state before step `i ≥ 1` satisfy the invariant with a
box ending at or before `N`. Then step `i` pays for its visit, for one successful comparison at
each position from the larger of `i` and the old box end up to, but not including, `N`, and for one
failed comparison if `N < m`. The new box ends at or before `N`, and exactly at `N` if `i < N`. -/
private theorem zStep_full {α : Type u} [BEq α] [LawfulBEq α] {m N : Nat}
    (input : Vector α m) (hN : N ≤ m)
    (hz : ∀ i, 1 ≤ i → i < m → IsZ input i (N - i)) (i : Fin m) (s : ZState m) (hi : 1 ≤ i.val)
    (hs : StateInv input i.val s) (hr : s.right.val ≤ N) :
    (zStep input i s).time = 1 + (N - max i.val s.right.val) + (if N < m then 1 else 0) ∧
      (zStep input i s).ret.right.val ≤ N ∧
      N ≤ max i.val (zStep input i s).ret.right.val := by
  have hext (q : Fin (m - i.val + 1)) (hq : q.val ≤ N - i.val) :
      (extendPrefix input i q).ret.val = N - i.val :=
    isZ_unique input i.val _ _ (extendPrefix_isZ input i q
      fun k hk => (hz i.val hi i.isLt).2.1 k (by omega)) (hz i.val hi i.isLt)
  have hNi := (hz i.val hi i.isLt).1
  rw [zStep]
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  split
  · rename_i hins
    obtain ⟨hL, hLi, -⟩ := hs.2 hins
    have hv := isZ_unique input _ _ _
      (hs.1 ⟨i.val - s.left, by omega⟩ (by simp; omega) (by simp; omega))
      (hz (i.val - s.left) (by omega) (by omega))
    simp only at hv
    rw [ite_eq_right (by omega)]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
      extendPrefix_time]
    rw [hext _ (by simp only; omega)]
    grind
  · simp only [TimeM.ret_bind, TimeM.time_bind, extendPrefix_time, hext ⟨0, by omega⟩ (by simp)]
    by_cases h0 : N - i.val = 0 <;>
      simp only [h0, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure] <;> grind

private theorem zScan_full {α : Type u} [BEq α] [LawfulBEq α] {m N : Nat}
    (input : Vector α m) (hN : N ≤ m)
    (hz : ∀ i, 1 ≤ i → i < m → IsZ input i (N - i)) (i : Nat) (s : ZState m) (hi : 1 ≤ i)
    (hs : StateInv input i s) (hr : s.right.val ≤ N) :
    (zScan input i s).time =
      (m - i) * (1 + if N < m then 1 else 0) + (N - max i s.right.val) := by
  fun_induction zScan input i s with
  | case1 i s h ih =>
    obtain ⟨ht, hr', hr''⟩ := zStep_full input hN hz ⟨i, h⟩ s hi hs hr
    have ih := ih _ (by omega) (zStep_inv input ⟨i, h⟩ s hi hs) hr'
    simp only [TimeM.time_bind, ht, ih]
    simp only at hr''
    split <;> omega
  | case2 i s h =>
    simp only [TimeM.time_pure]
    split <;> omega

/-- **Z-algorithm cost on a repeated symbol.** Let $\alpha$ be a type with a lawful Boolean
equality test, let $a \in \alpha$ and $n \in \mathbb{N}$. The Z-algorithm run on the word $a^n$ has
cost exactly $2(n - 1)$, read as $0$ when $n = 0$, where the cost counts one unit for each visited
position $i \ge 1$ and one unit for each symbol comparison. Thus it makes $n - 1$ visits and
$n - 1$ comparisons. -/
public theorem computeZ_replicate_time {α : Type u} [BEq α] [LawfulBEq α]
    (a : α) (n : Nat) : (computeZ (Vector.replicate n a)).time = 2 * (n - 1) := by
  rw [computeZ]
  split
  · rw [zScan_full _ (Nat.le_refl n) (fun i _ hi => isZ_replicate a n i hi.le) 1 _
      (Nat.le_refl 1) (stateInv_one _ _) (Nat.zero_le n)]
    simp
    omega
  · simp only [TimeM.time_pure]
    omega

/-- **Z-algorithm cost on a repeated symbol followed by a distinct one.** Let $\alpha$ be a type
with a lawful Boolean equality test and let $a \ne b$ be elements of $\alpha$. For every $n \ge 1$,
the Z-algorithm run on the word $a^n b$ has cost exactly $3n - 1$, where the cost counts one unit
for each visited position $i \ge 1$ and one unit for each symbol comparison. In terms of the
input length $N = n + 1$, this is $3N - 4$. -/
public theorem computeZ_replicate_push_time {α : Type u} [BEq α] [LawfulBEq α]
    (a b : α) (hab : a ≠ b) (n : Nat) (hn : 0 < n) :
    (computeZ ((Vector.replicate n a).push b)).time = 3 * n - 1 := by
  rw [computeZ, dite_eq_left (by omega), zScan_full (N := n) _ (by omega)
    (fun i hi hin => by grind [IsZ, Agrees]) 1 _ (Nat.le_refl 1) (stateInv_one _ _) (Nat.zero_le n)]
  simp
  omega

end Cslib.Algorithms.Lean.StringMatching
