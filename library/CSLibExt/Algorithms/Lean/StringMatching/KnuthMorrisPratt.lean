/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Batteries/Data/Array/Match.lean` (Batteries, commit `66e469188fe07963e5cf666c7d4433f45b8131c5`):
Copyright (c) 2023 F. G. Dorais. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: F. G. Dorais
-/

module

public import Batteries.Data.List.Basic
public import CSLibExt.Algorithms.Lean.StringMatching.Basic
public import Cslib.Algorithms.Lean.TimeM

import Batteries.Data.List.Lemmas

/-!
# Knuth-Morris-Pratt string matching

This module uses Batteries' prefix table and transition. Its cost counts one unit for every
symbol comparison performed while constructing the table or scanning the text; list operations,
array access, arithmetic, and control flow are free.

## Implementation notes

`kmpSearch` is opaque to downstream modules; its timed construction and scan recursors are private.
The kernel-checked semantic bridge uses transparent `List.dropInfix?`. No equality is claimed with
the Batteries matcher, whose empty-pattern behavior also differs from this API.
The prefix-table representation and operations adapt `Array.PrefixTable`,
`Array.PrefixTable.step`, `Array.PrefixTable.extend`, and `Array.mkPrefixTable` from Batteries
revision `f2effa3d803fda822b1f97b806c47cf2adfbcbc2`. Batteries v4.36.0 moved
`Batteries.Data.Array.Match` to the separate package `fgdorais/batteries-kmp`, so these definitions,
with the `Inhabited` instance and `Array.PrefixTable.size`, are copied below from Batteries revision
`66e469188fe07963e5cf666c7d4433f45b8131c5` (Copyright (c) 2023 F. G. Dorais, Apache License,
Version 2.0). Changes: explicit binders for `autoImplicit false`.

## References

- Donald E. Knuth, James H. Morris, Jr., and Vaughan R. Pratt, “Fast Pattern Matching in Strings,”
  *SIAM Journal on Computing* 6(2), 323–350 (1977), DOI 10.1137/0206024.
-/
set_option autoImplicit false

public section

namespace Array

universe u

/-- Prefix table for the Knuth-Morris-Pratt matching algorithm

  This is an array of the form `t = [(x₀,n₀), (x₁,n₁), (x₂, n₂), ...]` where for each `i`, `nᵢ` is
  the length of the longest proper prefix of `xs = [x₀,x₁,...,xᵢ]` which is also a suffix of `xs`.
-/
structure PrefixTable (α : Type u) extends Array (α × Nat) where
  /-- Validity condition to help with termination proofs -/
  valid {i : Nat} : (h : i < toArray.size) → toArray[i].2 ≤ i

variable {α : Type u}

instance : Inhabited (PrefixTable α) where
  default := ⟨#[], nofun⟩

/-- Returns the size of the prefix table -/
abbrev PrefixTable.size (t : PrefixTable α) := t.toArray.size

/-- Transition function for the KMP matcher

  Assuming we have an input `xs` with a suffix that matches the pattern prefix `t.pattern[:len]`
  where `len : Fin (t.size+1)`. Then `xs.push x` has a suffix that matches the pattern prefix
  `t.pattern[:t.step x len]`. If `len` is as large as possible then `t.step x len` will also be
  as large as possible.
-/
def PrefixTable.step [BEq α] (t : PrefixTable α) (x : α) : Fin (t.size+1) → Fin (t.size+1)
  | ⟨k, hk⟩ =>
    let cont := fun () =>
      match k with
      | 0 => ⟨0, Nat.zero_lt_succ _⟩
      | k + 1 =>
        have h2 : k < t.size := Nat.lt_of_succ_lt_succ hk
        let k' := t.toArray[k].2
        have hk' : k' < k + 1 := Nat.lt_succ_of_le (t.valid h2)
        step t x ⟨k', Nat.lt_trans hk' hk⟩
    if hsz : k < t.size then
      if x == t.toArray[k].1 then
        ⟨k+1, Nat.succ_lt_succ hsz⟩
      else cont ()
    else cont ()
termination_by k => k.val

/-- Extend a prefix table by one element

  If `t` is the prefix table for `xs` then `t.extend x` is the prefix table for `xs.push x`.
-/
def PrefixTable.extend [BEq α] (t : PrefixTable α) (x : α) : PrefixTable α where
  toArray := t.toArray.push (x, t.step x ⟨t.size, Nat.lt_succ_self _⟩)
  valid _ := by
    rw [Array.getElem_push]
    split
    · exact t.valid ..
    · next h => exact Nat.le_trans (Nat.lt_succ_iff.1 <| Fin.isLt ..) (Nat.not_lt.1 h)

/-- Make prefix table from a pattern array -/
def mkPrefixTable [BEq α] (xs : Array α) : PrefixTable α := xs.foldl (·.extend) default

end Array

end

namespace Cslib.Algorithms.Lean.TimeM
universe u
variable {α : Type u}
private def timedStep [BEq α] (table : Array.PrefixTable α) (x : α) :
    Fin (table.size + 1) → TimeM Nat (Fin (table.size + 1))
  | ⟨k, hk⟩ =>
      let fallback := fun () =>
        match k with
        | 0 => pure ⟨0, Nat.zero_lt_succ _⟩
        | k + 1 =>
            have hindex : k < table.size := Nat.lt_of_succ_lt_succ hk
            let next := table.toArray[k].2
            have hnext : next < k + 1 := Nat.lt_succ_of_le (table.valid hindex)
            timedStep table x ⟨next, Nat.lt_trans hnext hk⟩
      if hsize : k < table.size then do
        ✓
        if x == table.toArray[k].1 then
          return ⟨k + 1, Nat.succ_lt_succ hsize⟩
        else
          fallback ()
      else
        fallback ()
termination_by state => state.val
private def extendWith (table : Array.PrefixTable α) (x : α)
    (failure : Fin (table.size + 1)) : Array.PrefixTable α where
  toArray := table.toArray.push (x, failure.val)
  valid _ := by
    rw [Array.getElem_push]
    split
    · exact table.valid ..
    · next h =>
      exact Nat.le_trans (Nat.lt_succ_iff.1 failure.isLt) (Nat.not_lt.1 h)
private def timedBuildFrom [BEq α] (table : Array.PrefixTable α) :
    List α → TimeM Nat (Array.PrefixTable α)
  | [] => pure table
  | x :: xs =>
      let step := timedStep table x ⟨table.size, Nat.lt_succ_self _⟩
      let rest := timedBuildFrom (extendWith table x step.ret) xs
      ⟨rest.ret, step.time + rest.time⟩
private def timedScan [BEq α] (table : Array.PrefixTable α) (offset : Nat)
    (state : Fin (table.size + 1)) : List α → TimeM Nat (Option Nat)
  | [] => pure none
  | x :: xs => do
      let next ← timedStep table x state
      if next = table.size then
        return some (offset + 1 - table.size)
      else
        timedScan table (offset + 1) next xs

/-- **Knuth–Morris–Pratt search.** For lists $p$ (the pattern) and $t$ (the text) over a type
with a boolean equality, KMP search for $p$ in $t$ returns either a zero-based offset or no
offset, together with a cost: the number of symbol comparisons it makes. If $p$ is empty, it
returns the offset $0$ at cost $0$. Otherwise it first builds the prefix table of $p$, a list of
entries each pairing a symbol with a failure value. The transition of a table from a state $s$
on a symbol $x$ is defined as follows. If $s$ is less than the number of entries and $x$ equals the
symbol of entry $s$ (counting from $0$), the result is $s + 1$. Otherwise the result is $0$ when
$s = 0$, and when $s > 0$ it is the transition from the failure value of entry $s - 1$ on $x$.
Starting from the empty table, each symbol $x$ of $p$ in turn is appended as a new entry, with
failure value the transition of the current table on $x$ from the state equal to its number of
entries. The search then reads $t$ from the left, starting in state $0$ and moving to the
transition of the table on each symbol read. The first time the state equals $|p|$, after $j$
symbols have been read, it returns the offset $j - |p|$. If this never happens, it returns no
offset. The cost counts every equality test between two symbols, both while the table is built
and while $t$ is scanned. List operations, array access and arithmetic cost nothing.

When the boolean equality is lawful, the returned offset is the least offset at which $p$ occurs
in $t$, and no offset is returned exactly when $p$ does not occur in $t$. -/
public def kmpSearch [BEq α] (pattern text : List α) : TimeM Nat (Option Nat) :=
  match pattern with
  | [] => pure (some 0)
  | _ :: _ =>
      let table := timedBuildFrom default pattern
      let result := timedScan table.ret 0 0 text
      ⟨result.ret, table.time + result.time⟩
end Cslib.Algorithms.Lean.TimeM
@[expose] public section
namespace Cslib.Algorithms.Lean.TimeM
universe u
variable {α : Type u}

/-- The failure length in the last entry of a prefix table, or zero if the table is empty. -/
private def failurePotential (table : Array.PrefixTable α) : Nat :=
  (table.toArray.back?.map Prod.snd).getD 0

-- The scan charges against the current state. Building the table starts at its full size,
-- where the first fallback is free, so it can charge against the last failure length instead.
private theorem timedStep_spec [BEq α] (table : Array.PrefixTable α) (x : α) :
    ∀ (k : Nat) (hk : k < table.size + 1),
      (timedStep table x ⟨k, hk⟩).ret = table.step x ⟨k, hk⟩ ∧
        (timedStep table x ⟨k, hk⟩).time + (table.step x ⟨k, hk⟩).val ≤ k + 2 ∧
        (k = table.size →
          (timedStep table x ⟨k, hk⟩).time + (table.step x ⟨k, hk⟩).val ≤
            failurePotential table + 2)
  | 0, hk => by
      rw [timedStep, Array.PrefixTable.step]
      split
      · simp only [ret_bind, time_bind, time_tick]
        split <;> simp
      · simp
  | k + 1, hk => by
      have hk' : k < table.size := by omega
      have hle := table.valid hk'
      obtain ⟨hret, htime, -⟩ := timedStep_spec table x (table.toArray[k]).2 (by omega)
      rw [timedStep, Array.PrefixTable.step]
      split
      · simp only [ret_bind, time_bind, time_tick]
        split <;> simp [hret] <;> omega
      · refine ⟨hret, htime.trans (by omega), fun he => htime.trans ?_⟩
        simp [failurePotential, Array.back?_eq_getElem?, ← he]
termination_by k => k

private theorem ret_timedBuildFrom [BEq α] (table : Array.PrefixTable α) (xs : List α) :
    (timedBuildFrom table xs).ret = xs.foldl (·.extend) table := by
  induction xs generalizing table with
  | nil => rfl
  | cons x xs ih =>
      simpa [timedBuildFrom, extendWith, Array.PrefixTable.extend, (timedStep_spec table x _ _).1]
        using ih (table.extend x)

private theorem ret_timedBuild [BEq α] (pattern : List α) :
    (timedBuildFrom default pattern).ret = Array.mkPrefixTable pattern.toArray := by
  simp only [ret_timedBuildFrom, Array.mkPrefixTable, List.foldl_toArray]

private theorem prefixTable_extend_symbols [BEq α] (table : Array.PrefixTable α) (x : α) :
    (table.extend x).toArray.toList.map Prod.fst =
      table.toArray.toList.map Prod.fst ++ [x] := by
  simp [Array.PrefixTable.extend]

private theorem prefixTable_fold_symbols [BEq α] (table : Array.PrefixTable α)
    (xs : List α) :
    (xs.foldl (·.extend) table).toArray.toList.map Prod.fst =
      table.toArray.toList.map Prod.fst ++ xs := by
  induction xs generalizing table with
  | nil => simp
  | cons x xs ih => simp [ih, prefixTable_extend_symbols]

end Cslib.Algorithms.Lean.TimeM

namespace Array

universe u

/-- **Size of the KMP prefix table.** For every pattern $p$, the KMP prefix table of $p$ has
exactly as many entries as $p$ has symbols, one for each symbol of $p$. -/
@[simp]
theorem mkPrefixTable_size {α : Type u} [BEq α] (pattern : List α) :
    (mkPrefixTable pattern.toArray).size = pattern.length := by
  rw [mkPrefixTable, List.foldl_toArray]
  simpa [show (default : PrefixTable α).toArray = #[] from rfl] using congrArg List.length
    (Cslib.Algorithms.Lean.TimeM.prefixTable_fold_symbols (default : PrefixTable α) pattern)

/-- **The KMP prefix table stores the pattern.** Each entry of the Knuth–Morris–Pratt prefix
table is a pair consisting of a symbol and a failure length. For every type with a Boolean
equality test and every list $p$ over it, the list of first components of the entries of the
prefix table built from $p$, read in order, equals $p$. -/
theorem mkPrefixTable_symbols {α : Type u} [BEq α] (pattern : List α) :
    (mkPrefixTable pattern.toArray).toArray.toList.map Prod.fst = pattern := by
  rw [mkPrefixTable, List.foldl_toArray, Cslib.Algorithms.Lean.TimeM.prefixTable_fold_symbols]
  rfl

end Array

namespace Cslib.Algorithms.Lean.TimeM

universe u

variable {α : Type u}

/-- For lists `pattern` and `consumed`, the natural number `k` is the length of the longest
prefix of `pattern` that is a suffix of `consumed`. -/
private def IsState (pattern consumed : List α) (k : Nat) : Prop :=
  k ≤ pattern.length ∧ (pattern.take k).IsSuffix consumed ∧
    ∀ j, j ≤ pattern.length → (pattern.take j).IsSuffix consumed → j ≤ k

private def IsPrefixTable (pattern : List α) (table : Array.PrefixTable α) : Prop :=
  table.toArray.toList.map Prod.fst = pattern ∧
    ∀ q (hq : q < table.size),
      let failure := table.toArray[q].2
      failure ≤ q ∧
        (pattern.take failure).IsSuffix (pattern.take (q + 1)) ∧
        ∀ k, k ≤ q →
          (pattern.take k).IsSuffix (pattern.take (q + 1)) → k ≤ failure

private lemma IsPrefixTable.size_eq {pattern : List α} {table : Array.PrefixTable α}
    (h : IsPrefixTable pattern table) : table.size = pattern.length := by
  simp [← h.1]

private lemma suffix_take_add_one_iff {pattern consumed : List α} {x : α} {k : Nat}
    (hk : k < pattern.length) :
    (pattern.take (k + 1)).IsSuffix (consumed ++ [x]) ↔
      (pattern.take k).IsSuffix consumed ∧ pattern[k] = x := by
  rw [List.take_succ_eq_append_getElem hk, List.suffix_iff_exists_append_eq]
  constructor
  · rintro ⟨head, h⟩
    rw [← List.append_assoc, List.append_singleton_inj] at h
    exact ⟨⟨head, h.1⟩, h.2⟩
  · rintro ⟨⟨head, rfl⟩, rfl⟩
    exact ⟨head, by simp⟩

private lemma step_spec_aux [BEq α] [LawfulBEq α]
    {pattern consumed : List α} {table : Array.PrefixTable α} (x : α)
    (htable : IsPrefixTable pattern table) (k : Nat) (hk : k < table.size + 1)
    (hsuffix : (pattern.take k).IsSuffix consumed)
    (hupper : ∀ j, j ≤ pattern.length →
      (pattern.take j).IsSuffix (consumed ++ [x]) → j ≤ k + 1) :
    IsState pattern (consumed ++ [x]) (table.step x ⟨k, hk⟩).val := by
  have hsize := htable.size_eq
  have hentry (hk : k < table.size) :
      ((x == table.toArray[k].1) = true ↔ pattern[k]'(by omega) = x) := by
    have he : pattern[k]'(by omega) = table.toArray[k].1 :=
      (List.getElem_of_eq htable.1.symm _).trans (by simp)
    rw [beq_iff_eq, he, eq_comm]
  by_cases hmatch : ∃ hk : k < table.size, (x == table.toArray[k].1) = true
  · obtain ⟨hk, heq⟩ := hmatch
    rw [Array.PrefixTable.step.eq_def]
    simp only [hk, heq, ↓reduceDIte, ite_true]
    exact ⟨by omega, (suffix_take_add_one_iff (by omega)).2 ⟨hsuffix, (hentry hk).1 heq⟩, hupper⟩
  have hle (j : Nat) (hj : j ≤ pattern.length)
      (h : (pattern.take j).IsSuffix (consumed ++ [x])) : j ≤ k := by
    by_contra hnot
    obtain rfl : j = k + 1 := by have := hupper j hj h; omega
    exact hmatch ⟨by omega, (hentry (by omega)).2 ((suffix_take_add_one_iff (by omega)).1 h).2⟩
  rw [Array.PrefixTable.step.eq_def]
  simp +contextual only [not_exists.mp hmatch, Bool.false_eq_true, ↓reduceIte,
    dite_eq_ite, ite_self]
  cases k with
  | zero => exact ⟨by omega, by simp, hle⟩
  | succ q =>
      -- After a mismatch, any remaining nonempty candidate loses its last symbol
      -- to give a proper border of the current prefix. The failure entry bounds that border.
      obtain ⟨hf, hfs, hfu⟩ := htable.2 q (by omega)
      refine step_spec_aux x htable _ (by omega) (hfs.trans hsuffix) fun j hj h => ?_
      rcases j with _ | r
      · omega
      have hr := Nat.le_of_succ_le_succ (hle _ hj h)
      have hborder := List.suffix_of_suffix_length_le ((suffix_take_add_one_iff (by omega)).1 h).1
        hsuffix (by simp; omega)
      exact Nat.succ_le_succ (hfu r hr hborder)
termination_by k

private lemma step_spec [BEq α] [LawfulBEq α]
    {pattern consumed : List α} {table : Array.PrefixTable α}
    (htable : IsPrefixTable pattern table) (x : α)
    (state : Fin (table.size + 1)) (hstate : IsState pattern consumed state.val) :
    IsState pattern (consumed ++ [x]) (table.step x state).val := by
  refine step_spec_aux x htable state.val state.isLt hstate.2.1 fun j hj h => ?_
  rcases j with _ | r
  · omega
  · exact Nat.succ_le_succ (hstate.2.2 r (by omega) ((suffix_take_add_one_iff (by omega)).1 h).1)

private lemma isPrefixTable_extend [BEq α] [LawfulBEq α]
    {pattern : List α} {table : Array.PrefixTable α} (x : α)
    (htable : IsPrefixTable pattern table) :
    IsPrefixTable (pattern ++ [x]) (table.extend x) := by
  have hsize := htable.size_eq
  refine ⟨by rw [prefixTable_extend_symbols, htable.1], fun q hq => ?_⟩
  have hq' : q < table.size + 1 := hq.trans_eq (Array.size_push _)
  by_cases hold : q < table.size
  · have hentry : (table.extend x).toArray[q].2 = table.toArray[q].2 := by
      simp [Array.PrefixTable.extend, Array.getElem_push, hold]
    obtain ⟨h1, h2, h3⟩ := htable.2 q hold
    simp only [hentry]
    refine ⟨h1, ?_, fun k hk => ?_⟩ <;>
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    exacts [h2, h3 k hk]
  · obtain rfl : q = table.size := by omega
    obtain ⟨h1, h2, h3⟩ := step_spec (consumed := pattern) htable x ⟨table.size, by omega⟩
      ⟨by simp [hsize], by simp [hsize], fun k hk _ => by simpa [hsize] using hk⟩
    have hentry : (table.extend x).toArray[table.size].2 =
        (table.step x ⟨table.size, by omega⟩).val := by
      simp [Array.PrefixTable.extend]
    have hfull : (pattern ++ [x]).take (table.size + 1) = pattern ++ [x] :=
      List.take_of_length_le (by simp [hsize])
    simp only [hentry, hfull]
    refine ⟨by omega, ?_, fun k hk => ?_⟩ <;> rw [List.take_append_of_le_length (by omega)]
    exacts [h2, h3 k (by omega)]

private theorem isPrefixTable_mkPrefixTable [BEq α] [LawfulBEq α]
    (pattern : List α) : IsPrefixTable pattern (Array.mkPrefixTable pattern.toArray) := by
  have h (xs built : List α) (table : Array.PrefixTable α) (htable : IsPrefixTable built table) :
      IsPrefixTable (built ++ xs) (xs.foldl (·.extend) table) := by
    induction xs generalizing built table with
    | nil => simpa using htable
    | cons x xs ih => simpa using ih _ _ (isPrefixTable_extend x htable)
  rw [Array.mkPrefixTable, List.foldl_toArray]
  exact h pattern [] default ⟨rfl, fun q hq => absurd hq (Nat.not_lt_zero q)⟩

open Cslib.Algorithms.Lean.StringMatching

private theorem timedScan_correct [BEq α] [LawfulBEq α]
    {pattern consumed : List α} {table : Array.PrefixTable α}
    (htable : IsPrefixTable pattern table) (state : Fin (table.size + 1))
    (hstate : IsState pattern consumed state.val)
    (hno : ∀ o, ¬MatchAt pattern consumed o) (remaining : List α) :
    match (timedScan table consumed.length state remaining).ret with
    | some start => MatchAt pattern (consumed ++ remaining) start ∧
        ∀ earlier < start, ¬MatchAt pattern (consumed ++ remaining) earlier
    | none => ∀ o, ¬MatchAt pattern (consumed ++ remaining) o := by
  induction remaining generalizing consumed state with
  | nil => simpa [timedScan] using hno
  | cons x xs ih =>
      obtain ⟨state, hlt⟩ := state
      have hsize := htable.size_eq
      have hnext := step_spec htable x ⟨state, hlt⟩ hstate
      -- Every match in an extension must end strictly beyond the part already scanned.
      have hnew (rest : List α) (o : Nat) (h : MatchAt pattern (consumed ++ rest) o) :
          consumed.length < o + pattern.length := by
        by_contra! ho
        rw [matchAt_iff_suffix_take, List.take_append_of_le_length ho] at h
        exact hno o ((matchAt_iff_suffix_take ..).2 ⟨ho, h.2⟩)
      rw [timedScan, ret_bind, (timedStep_spec table x _ _).1,
        show consumed ++ x :: xs = consumed ++ [x] ++ xs by simp]
      split_ifs with hfound
      · have hs : pattern.IsSuffix (consumed ++ [x]) := by
          simpa [hfound, hsize] using hnext.2.1
        have hlen := hs.length_le
        simp only [List.length_append, List.length_singleton] at hlen
        have hend : consumed.length + 1 - table.size + pattern.length =
            (consumed ++ [x]).length := by simp; omega
        constructor
        · rw [matchAt_iff_suffix_take, hend, List.take_append_of_le_length le_rfl, List.take_length]
          exact ⟨by simp, hs⟩
        · intro earlier he h
          rw [List.append_assoc] at h
          have := hnew _ earlier h
          omega
      · have hnoNext (o : Nat) (h : MatchAt pattern (consumed ++ [x]) o) : False := by
          have hlo := hnew _ o h
          obtain ⟨hhi, hs⟩ := (matchAt_iff_suffix_take ..).1 h
          have hend : o + pattern.length = (consumed ++ [x]).length := by
            simp only [List.length_append, List.length_singleton] at hhi ⊢
            omega
          rw [hend, List.take_length] at hs
          have hmax := hnext.2.2 pattern.length le_rfl (by simpa using hs)
          have hbound := hnext.1
          omega
        simpa using ih _ hnext hnoNext

private theorem kmpSearch_spec [BEq α] [LawfulBEq α] (pattern text : List α) :
    match (kmpSearch pattern text).ret with
    | some start => MatchAt pattern text start ∧ ∀ earlier < start, ¬MatchAt pattern text earlier
    | none => ∀ o, ¬MatchAt pattern text o := by
  cases pattern with
  | nil => simp [kmpSearch, MatchAt]
  | cons head tail =>
      have htable := isPrefixTable_mkPrefixTable (head :: tail)
      rw [← ret_timedBuild] at htable
      refine timedScan_correct (consumed := []) htable 0 ⟨by simp, by simp, fun k hk h => ?_⟩
        (by simp [MatchAt]) text
      have := h.length_le
      simp only [List.length_take, List.length_nil] at this
      simp only [Fin.val_zero]
      omega

/-- **KMP returns the first match.** Let $p$ and $t$ be lists over a type with a lawful boolean
equality, and write $|t|$ for the length of $t$. For every natural number $i$, KMP search for
$p$ in $t$ returns the offset $i$ if and only if $p$ matches $t$ at $i$ and at no $j < i$, where
$p$ matches $t$ at $i$ when $i \le |t|$ and $p$ is a prefix of the list obtained from $t$ by
dropping its first $i$ elements. -/
theorem kmpSearch_eq_some_iff [BEq α] [LawfulBEq α]
    (pattern text : List α) (offset : Nat) :
    (kmpSearch pattern text).ret = some offset ↔
      Cslib.Algorithms.Lean.StringMatching.MatchAt pattern text offset ∧
        ∀ earlier < offset,
          ¬Cslib.Algorithms.Lean.StringMatching.MatchAt pattern text earlier := by
  have h := kmpSearch_spec pattern text
  split at h <;> rename_i hr
  · rw [hr, Option.some.injEq]
    exact ⟨fun he => he ▸ h, fun h' => le_antisymm (not_lt.1 fun hlt => h.2 _ hlt h'.1)
      (not_lt.1 fun hlt => h'.2 _ hlt h.1)⟩
  · simp [hr, h]

/-- **KMP finds no match exactly when no offset matches.** For lists $p$ and $t$ over a type
with a lawful boolean equality, write $|t|$ for the length of $t$. KMP search for $p$ in $t$
returns no offset if and only if there is no natural number $i$ at which $p$ matches $t$, where
$p$ matches $t$ at $i$ when $i \le |t|$ and $p$ is a prefix of the list obtained from $t$ by
dropping its first $i$ elements. -/
theorem kmpSearch_eq_none_iff [BEq α] [LawfulBEq α]
    (pattern text : List α) :
    (kmpSearch pattern text).ret = none ↔
      ∀ offset, ¬Cslib.Algorithms.Lean.StringMatching.MatchAt pattern text offset := by
  have h := kmpSearch_spec pattern text
  split at h <;> rename_i hr
  · simpa [hr] using ⟨_, h.1⟩
  · simp [hr, h]

/-- **KMP finds no match exactly when the pattern does not occur.** For lists $p$ (the pattern)
and $t$ (the text) over a type with a lawful boolean equality, KMP search for $p$ in $t$ returns
no offset if and only if $p$ is not a contiguous sublist of $t$, that is, there are no lists
$u$, $v$ with $t = u \, p \, v$ (concatenation). -/
theorem kmpSearch_eq_none_iff_not_isInfix [BEq α] [LawfulBEq α]
    (pattern text : List α) :
    (kmpSearch pattern text).ret = none ↔ ¬pattern.IsInfix text := by
  rw [kmpSearch_eq_none_iff, ← exists_matchAt_iff_isInfix, not_exists]

private theorem dropInfix?_map_length_eq_some_iff [BEq α] [LawfulBEq α]
    (pattern text : List α) (offset : Nat) :
    (List.dropInfix? text pattern).map (fun result => result.1.length) = some offset ↔
      MatchAt pattern text offset ∧
        ∀ earlier < offset, ¬MatchAt pattern text earlier := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨pre, suffix⟩, hdrop, hlength⟩
    obtain ⟨⟨matched, htext, hmatched⟩, hleast⟩ :=
      List.dropInfix?_eq_some_iff.mp hdrop
    rw [beq_iff_eq] at hmatched
    subst matched
    have hmatch : MatchAt pattern text pre.length := by simp [MatchAt, htext]
    subst offset
    refine ⟨hmatch, ?_⟩
    intro earlier hearlier hearlierMatch
    change earlier < pre.length at hearlier
    obtain ⟨rest, hrest⟩ :=
      List.prefix_iff_exists_eq_append.mp hearlierMatch.2
    have hdecomp := (List.take_append_drop earlier text).symm
    rw [hrest, ← List.append_assoc] at hdecomp
    have hprefixLength := hleast (text.take earlier) pattern rest hdecomp
      (beq_iff_eq.mpr rfl)
    have htakeLength : (text.take earlier).length = earlier := by
      simp [List.length_take, Nat.min_eq_left hearlierMatch.1]
    omega
  · rintro ⟨hmatch, hleast⟩
    obtain ⟨suffix, hsuffix⟩ := List.prefix_iff_exists_eq_append.mp hmatch.2
    have hdecomp := (List.take_append_drop offset text).symm
    rw [hsuffix, ← List.append_assoc] at hdecomp
    have hdrop : List.dropInfix? text pattern = some (text.take offset, suffix) := by
      rw [List.dropInfix?_eq_some_iff]
      constructor
      · exact ⟨pattern, hdecomp, beq_iff_eq.mpr rfl⟩
      · intro pre matched rest htext hmatched
        rw [beq_iff_eq] at hmatched
        subst matched
        have hpreMatch : MatchAt pattern text pre.length := by simp [MatchAt, htext]
        have htakeLength : (text.take offset).length = offset := by
          simp [List.length_take, Nat.min_eq_left hmatch.1]
        rw [htakeLength]
        by_contra hnot
        exact hleast pre.length (by omega) hpreMatch
    exact ⟨(text.take offset, suffix), hdrop, by
      simp [List.length_take, Nat.min_eq_left hmatch.1]⟩

/-- **KMP search agrees with the first-infix split.** Let $p$ and $t$ be lists over a type
with a lawful boolean equality, with $p$ nonempty. Let the first-infix split of $t$ by $p$ be
the pair $(u, v)$ with $t = u \, p \, v$ (concatenation) and $u$ as short as possible, or
nothing if $p$ does not occur in $t$. Then the value returned by KMP search for $p$ in $t$ is
the length of $u$ if the split exists, and no offset otherwise. -/
theorem kmpSearch_eq_dropInfix?_map_length [BEq α] [LawfulBEq α]
    (pattern text : List α) (hpattern : pattern ≠ []) :
    (kmpSearch pattern text).ret =
      (List.dropInfix? text pattern).map fun result => result.1.length := by
  cases pattern with
  | nil => contradiction
  | cons _ _ =>
      apply Option.ext
      intro offset
      rw [kmpSearch_eq_some_iff, dropInfix?_map_length_eq_some_iff]

private theorem timedScan_time_le [BEq α] (table : Array.PrefixTable α)
    (offset : Nat) (state : Fin (table.size + 1)) (text : List α) :
    (timedScan table offset state text).time ≤ 2 * text.length + state.val := by
  induction text generalizing offset state with
  | nil => simp [timedScan]
  | cons x xs ih =>
      obtain ⟨state, hlt⟩ := state
      obtain ⟨hret, htime, -⟩ := timedStep_spec table x state hlt
      rw [timedScan, time_bind, hret]
      have hrest := ih (offset + 1) (table.step x ⟨state, hlt⟩)
      split <;> simp only [time_pure, List.length_cons] <;> omega

private theorem timedBuild_time_add_potential_le [BEq α]
    (table : Array.PrefixTable α) (xs : List α) :
    (timedBuildFrom table xs).time + failurePotential (timedBuildFrom table xs).ret ≤
      failurePotential table + 2 * xs.length := by
  induction xs generalizing table with
  | nil => simp [timedBuildFrom]
  | cons x xs ih =>
      obtain ⟨hret, -, hfull⟩ := timedStep_spec table x table.size (Nat.lt_succ_self _)
      have hrest := ih (extendWith table x (table.step x ⟨table.size, Nat.lt_succ_self _⟩))
      have hstep := hfull rfl
      simp only [timedBuildFrom, hret, List.length_cons]
      simp only [failurePotential, extendWith, Array.back?_push, Option.map_some,
        Option.getD_some] at hrest hstep ⊢
      omega

/-- **KMP search makes linearly many comparisons.** For any pattern $p$ and text $t$, lists over
a type with a boolean equality, KMP search for $p$ in $t$ makes at most $2|p| + 2|t|$ symbol
comparisons in total, those made while building the prefix table included, where $|p|$ and
$|t|$ are the lengths of $p$ and $t$. -/
theorem kmpSearch_time_le [BEq α] (pattern text : List α) :
    (kmpSearch pattern text).time ≤ 2 * pattern.length + 2 * text.length := by
  cases pattern with
  | nil => simp [kmpSearch]
  | cons head tail =>
      have hbuild := timedBuild_time_add_potential_le (default : Array.PrefixTable α) (head :: tail)
      have hscan := timedScan_time_le (timedBuildFrom default (head :: tail)).ret 0 0 text
      have hdefault : failurePotential (default : Array.PrefixTable α) = 0 := rfl
      simp only [kmpSearch, Fin.val_zero] at hscan ⊢
      omega

end Cslib.Algorithms.Lean.TimeM

namespace Array

universe u

/-- **The KMP failure function.** Let $p$ be a pattern of length $n$ over a type with a lawful
boolean equality, and write $p_{<k}$ for its prefix of length $k$. Each entry of the KMP prefix
table of $p$ pairs a symbol of $p$ with a failure value. For every $q < n$, the failure value
$f$ of entry $q$ (counting from $0$) is the length of the longest proper prefix of $p_{<q+1}$
that is also a suffix of $p_{<q+1}$: $f \le q$, $p_{<f}$ is a suffix of $p_{<q+1}$, and every
$k \le q$ such that $p_{<k}$ is a suffix of $p_{<q+1}$ satisfies $k \le f$. -/
theorem mkPrefixTable_failure_spec {α : Type u} [BEq α] [LawfulBEq α]
    (pattern : List α) (q : Nat) (hq : q < pattern.length) :
    let table := mkPrefixTable pattern.toArray
    let failure := (table.toArray[q]'(by
      change q < (mkPrefixTable pattern.toArray).size
      rw [mkPrefixTable_size]
      exact hq)).2
    failure ≤ q ∧
      (pattern.take failure).IsSuffix (pattern.take (q + 1)) ∧
      ∀ k, k ≤ q → (pattern.take k).IsSuffix (pattern.take (q + 1)) → k ≤ failure :=
  (Cslib.Algorithms.Lean.TimeM.isPrefixTable_mkPrefixTable pattern).2 q (by simpa using hq)

/-- **Correctness of the KMP transition.** Let $p$ be a pattern of length $n$ over a type with
a lawful boolean equality, and write $p_{<k}$ for its prefix of length $k$. Let $c$ be a list,
$x$ a symbol, and $cx$ the list $c$ followed by $x$. Suppose the state $s \le n$ is the length
of the longest prefix of $p$ that is a suffix of $c$: $p_{<s}$ is a suffix of $c$, and every
$k \le n$ such that $p_{<k}$ is a suffix of $c$ satisfies $k \le s$. Then the state $s'$ that
the transition of the KMP prefix table of $p$ produces from $s$ on reading $x$ is the length of
the longest prefix of $p$ that is a suffix of $cx$: $s' \le n$, $p_{<s'}$ is a suffix of $cx$,
and every $k \le n$ such that $p_{<k}$ is a suffix of $cx$ satisfies $k \le s'$. -/
theorem mkPrefixTable_step_spec {α : Type u} [BEq α] [LawfulBEq α]
    (pattern consumed : List α) (x : α)
    (state : Fin ((mkPrefixTable pattern.toArray).size + 1))
    (hstate : state.val ≤ pattern.length ∧
      (pattern.take state.val).IsSuffix consumed ∧
      ∀ k, k ≤ pattern.length → (pattern.take k).IsSuffix consumed → k ≤ state.val) :
    let table := mkPrefixTable pattern.toArray
    let next := table.step x state
    next.val ≤ pattern.length ∧
      (pattern.take next.val).IsSuffix (consumed ++ [x]) ∧
      ∀ k, k ≤ pattern.length →
        (pattern.take k).IsSuffix (consumed ++ [x]) → k ≤ next.val :=
  Cslib.Algorithms.Lean.TimeM.step_spec
    (Cslib.Algorithms.Lean.TimeM.isPrefixTable_mkPrefixTable pattern) x state hstate

end Array

namespace Cslib.Algorithms.Lean.TimeM

universe u

variable {α : Type u}

/-- **KMP search on the empty pattern.** For every text $t$, KMP search for the empty pattern in
$t$ returns offset $0$ at cost $0$, that is, without any symbol comparisons. -/
@[simp]
theorem kmpSearch_nil_pattern [BEq α] (text : List α) :
    kmpSearch [] text = pure (some 0) := by
  simp [kmpSearch]

end Cslib.Algorithms.Lean.TimeM
