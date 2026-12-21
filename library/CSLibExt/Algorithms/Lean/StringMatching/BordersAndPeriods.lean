/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.KnuthMorrisPratt
public import Mathlib.Data.List.PeriodicityLemma

/-!
# Borders and periods of words

A proper border of length `k` of a word `w` has `k < w.length` and is both a prefix and a
suffix. Its complementary length `w.length - k` is a period, and conversely. For a word over
an alphabet with lawful boolean equality, the KMP failure table enumerates the proper borders
of every prefix by iteration. Its next entry stores one plus the length of the longest border
that extends by the next symbol, or zero if none extends. The empty prefix has no proper
border, and a nonempty prefix always has the border of length zero.

## References

- Donald E. Knuth, James H. Morris, Jr., and Vaughan R. Pratt, “Fast Pattern Matching in Strings,”
  *SIAM Journal on Computing* 6(2), 323–350 (1977), §2, pp. 327–328 (the function `f` and its
  update), DOI 10.1137/0206024.
- M. Lothaire, *Combinatorics on Words*, Cambridge University Press (1997), Exercise 1.1.3(a)
  (iterating and extending the longest proper prefix that is also a suffix).
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StringMatching

variable {α : Type*}

/-- **KMP border chain.** For a positive prefix length `n` within the table, emit the failure
value at index `n - 1` and continue from that smaller length. Stop at prefix length zero or
outside the table, emitting no further entries. Thus zero is the final entry of every chain
started at a valid positive length, not an entry of the chain started at zero. -/
public def borderChain (table : Array.PrefixTable α) (n : Nat) : List Nat :=
  match n with
  | 0 => []
  | q + 1 =>
    if hq : q < table.toArray.size then
      let k := table.toArray[q].2
      k :: borderChain table k
    else []
termination_by n
decreasing_by exact Nat.lt_succ_of_le (table.valid hq)

private theorem border_iff_period (w : List α) (k : Nat) (hk : k < w.length) :
    (w.take k).IsSuffix w ↔ w.HasPeriod (w.length - k) := by
  let d := w.length - k
  calc
    (w.take k).IsSuffix w ↔ w.take k = w.drop d := by
      rw [List.suffix_iff_eq_drop, List.length_take, Nat.min_eq_left hk.le]
    _ ↔ (w.drop d).IsPrefix w := by
      rw [List.prefix_iff_eq_take, List.length_drop, show w.length - d = k by dsimp [d]; omega]
      exact eq_comm
    _ ↔ w.HasPeriod d := by
      rw [List.HasPeriod, ← List.prefix_append_right_inj (w.take d), List.take_append_drop]

private theorem mem_borderChain_iff [BEq α] [LawfulBEq α] (w : List α) (n : Nat)
    (hn : n ≤ w.length) (k : Nat) :
    k ∈ borderChain (Array.mkPrefixTable w.toArray) n ↔
      k < n ∧ (w.take k).IsSuffix (w.take n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [borderChain]
    | succ q =>
      have hq : q < w.length := by omega
      have htable : q < (Array.mkPrefixTable w.toArray).toArray.size := by
        change q < (Array.mkPrefixTable w.toArray).size
        rwa [Array.mkPrefixTable_size]
      let p := (Array.mkPrefixTable w.toArray).toArray[q].2
      have hs : p ≤ q ∧ (w.take p).IsSuffix (w.take (q + 1)) ∧
          ∀ j ≤ q, (w.take j).IsSuffix (w.take (q + 1)) → j ≤ p :=
        Array.mkPrefixTable_failure_spec w q hq
      have hp : p < q + 1 := Nat.lt_succ_of_le hs.1
      rw [borderChain, dite_eq_left htable]
      change (k ∈ p :: borderChain (Array.mkPrefixTable w.toArray) p) ↔ _
      rw [List.mem_cons, ih p hp (by omega)]
      constructor
      · rintro (rfl | ⟨hlt, hsmall⟩)
        · exact ⟨hp, hs.2.1⟩
        · exact ⟨hlt.trans hp, hsmall.trans hs.2.1⟩
      · rintro ⟨hlt, hborder⟩
        rcases (hs.2.2 k (Nat.lt_succ_iff.mp hlt) hborder).eq_or_lt with heq | hsmall
        · exact Or.inl heq
        · refine Or.inr ⟨hsmall, List.suffix_of_suffix_length_le hborder hs.2.1 ?_⟩
          simp only [List.length_take]
          exact min_le_min_right _ hsmall.le

/-- **Borders and periods of words.** For a list `w` of length `n` over an alphabet with lawful
boolean equality, the prefix of length `k < n` is a suffix if and only if `n - k` is a period:
`w[i] = w[i + (n - k)]` whenever `i + (n - k) < n`. In particular, the empty prefix is a proper
border of every nonempty word and `n` is its complementary period.

Write `π(m)` for the failure value at index `m - 1` of the KMP table of `w`, for `0 < m ≤ n`.
For every `m ≤ n`, the chain of the length-`m` prefix contains exactly its proper border lengths
`k < m`; for `m > 0` it is `π(m), π(π(m)), …, 0`, while for `m = 0` it is empty. For each `q < n`,
`π(q + 1)` is one plus the largest `k` on the chain of the length-`q` prefix with `w[k] = w[q]`,
or zero if there is no such `k`. In particular `π(1) = 0` when `n > 0`.

See Knuth, Morris, and Pratt, “Fast Pattern Matching in Strings,” §2, pp. 327–328 (their
one-based `f[m + 1]` equals `π(m) + 1` for positive `m` where `f[m + 1]` is defined), and
Lothaire, *Combinatorics on Words*, Exercise 1.1.3(a). -/
public theorem borders_and_periods [BEq α] [LawfulBEq α] (w : List α) :
    let table := Array.mkPrefixTable w.toArray
    (∀ k < w.length, (w.take k).IsSuffix w ↔ w.HasPeriod (w.length - k)) ∧
    (∀ n ≤ w.length, ∀ k, k ∈ borderChain table n ↔ k < n ∧ (w.take k).IsSuffix (w.take n)) ∧
    ∀ q (hq : q < w.length),
      let failure := (table.toArray[q]'(by
        change q < (Array.mkPrefixTable w.toArray).size
        rwa [Array.mkPrefixTable_size])).2
      let candidates := (borderChain table q).filter (fun k ↦ w[k]? == some w[q])
      (0 :: candidates.map Nat.succ).max? = some failure := by
  refine ⟨border_iff_period w, mem_borderChain_iff w, ?_⟩
  intro q hq
  dsimp only
  let candidates := (borderChain (Array.mkPrefixTable w.toArray) q).filter
    (fun k ↦ w[k]? == some w[q])
  have hcandidate (k : Nat) : k ∈ candidates ↔
      k < q ∧ (w.take (k + 1)).IsSuffix (w.take (q + 1)) := by
    rw [List.mem_filter, mem_borderChain_iff w q hq.le]
    constructor
    · rintro ⟨⟨hk, hs⟩, he⟩
      have hkw := hk.trans hq
      have hx : w[k] = w[q] := by simpa [List.getElem?_eq_getElem hkw] using he
      refine ⟨hk, ?_⟩
      rwa [List.take_succ_eq_append_getElem hkw, List.take_succ_eq_append_getElem hq,
        hx, List.suffix_append_self_iff]
    · rintro ⟨hk, hs⟩
      have hkw := hk.trans hq
      rw [List.take_succ_eq_append_getElem hkw, List.take_succ_eq_append_getElem hq] at hs
      have hlast : ([w[k]] : List α).IsSuffix (w.take q ++ [w[q]]) :=
        (List.suffix_append (w.take k) _).trans hs
      have hx : w[k] = w[q] := (List.singleton_suffix_append_singleton_iff.mp hlast)
      rw [hx, List.suffix_append_self_iff] at hs
      exact ⟨⟨hk, hs⟩, by simp [List.getElem?_eq_getElem hkw, hx]⟩
  have htable : q < (Array.mkPrefixTable w.toArray).toArray.size := by
    change q < (Array.mkPrefixTable w.toArray).size
    rwa [Array.mkPrefixTable_size]
  let failure := (Array.mkPrefixTable w.toArray).toArray[q].2
  change (0 :: candidates.map Nat.succ).max? = some failure
  have hs : failure ≤ q ∧ (w.take failure).IsSuffix (w.take (q + 1)) ∧
      ∀ k ≤ q, (w.take k).IsSuffix (w.take (q + 1)) → k ≤ failure :=
    Array.mkPrefixTable_failure_spec w q hq
  apply List.max?_eq_some_iff.mpr
  constructor
  · by_cases hzero : failure = 0
    · rw [hzero]
      exact List.mem_cons_self
    · obtain ⟨k, hsucc⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      have hk : k < q := by have := hs.1; omega
      have hborder : (w.take (k + 1)).IsSuffix (w.take (q + 1)) := by
        simpa only [hsucc] using hs.2.1
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨k, (hcandidate k).mpr ⟨hk, hborder⟩, hsucc.symm⟩)
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Nat.zero_le _
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
      have ⟨hlt, hborder⟩ := (hcandidate k).mp hk
      exact hs.2.2 _ (Nat.succ_le_of_lt hlt) hborder

end Cslib.Algorithms.Lean.StringMatching
