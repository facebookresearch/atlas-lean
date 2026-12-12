/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.Radix
import Mathlib.Data.List.SplitBy
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Run-length multiplicity encoding of a multiset

Radix sort orders a finite list of natural numbers using binary keys padded to a common width.
Grouping consecutive equal values then gives one pair of key and positive run length per distinct
value, in increasing key order. Expanding the pairs recovers the sorted list and characterizes
this encoding uniquely among lists of pairs with strictly increasing keys and positive counts.

## References

* Donald E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*, 2nd ed.,
  Addison-Wesley, 1998, §5.2.5, Algorithm R, pp. 171–173 (radix-sort step only).

The run-packing construction and its correctness proofs are separate from Knuth's algorithm.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM

-- Reducing modulo the width's range makes the key function total. No input key is truncated.
private def binaryKey (width n : Nat) : Vector (Fin 2) width :=
  let ds := (Nat.digitsAppend 2 width (n % 2 ^ width)).map (Fin.ofNat 2)
  ⟨ds.reverse.toArray, by
    simpa [ds] using Nat.length_digitsAppend (by decide : 1 < 2) width
      (Nat.mod_lt n (Nat.two_pow_pos width))⟩

private theorem binaryKey_value {width n : Nat} (hn : n < 2 ^ width) :
    Nat.ofDigits 2 ((binaryKey width n).toList.reverse.map Fin.val) = n := by
  change Nat.ofDigits 2
    (((Nat.digitsAppend 2 width (n % 2 ^ width)).map (Fin.ofNat 2)).reverse.reverse.map
      Fin.val) = n
  rw [List.reverse_reverse, Nat.mod_eq_of_lt hn, List.map_map]
  have hmap : (Nat.digitsAppend 2 width n).map (Fin.val ∘ Fin.ofNat 2) =
      Nat.digitsAppend 2 width n := by
    conv_rhs => rw [← List.map_id (Nat.digitsAppend 2 width n)]
    apply List.map_congr_left
    intro digit hdigit
    exact Nat.mod_eq_of_lt (Nat.lt_of_mem_digitsAppend (by decide : 1 < 2) width digit hdigit)
  rw [hmap]
  exact (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 2) width).2 hn

private def radixSorted (xs : List Nat) : List Nat :=
  let width := (Nat.digits 2 (xs.max?.getD 0)).length
  (radixSort (binaryKey width) xs.toArray (by decide)).ret.toList

private theorem radixSorted_correct (xs : List Nat) :
    (radixSorted xs).Pairwise (· ≤ ·) ∧ (radixSorted xs).Perm xs := by
  let width := (Nat.digits 2 (xs.max?.getD 0)).length
  have hbound (n : Nat) (hn : n ∈ xs) : n < 2 ^ width := by
    have hmax : n ≤ xs.max?.getD 0 := by
      cases h : xs.max? with
      | none => simp [List.max?_eq_none_iff.mp h] at hn
      | some m => exact (List.max?_eq_some_iff.mp h).2 _ hn
    exact hmax.trans_lt (Nat.lt_base_pow_length_digits (by decide : 1 < 2))
  have hradix := radixSort_correct (binaryKey width) xs.toArray (by decide)
  have hperm : (radixSorted xs).Perm xs := by
    simpa only [radixSorted, List.toList_toArray] using hradix.2.1
  refine ⟨?_, hperm⟩
  apply hradix.2.2.2.imp_of_mem
  intro a b ha hb hab
  rwa [binaryKey_value (hbound a (hperm.mem_iff.mp ha)),
    binaryKey_value (hbound b (hperm.mem_iff.mp hb))] at hab

private def packedRun (run : List Nat) : Nat × Nat :=
  (run.headD 0, run.length)

/-- **Run-length multiplicity encoding of a multiset.** Given a finite list $x$ of natural
numbers, radix-sort $x$ using binary keys padded to a common width, then replace each maximal
run of equal values by its key and length. The empty list encodes as the empty list.

`runLengthMultiplicityEncoding_eq_iff` proves that strictly increasing keys, positive counts,
and expansion to the sorted rearrangement of $x$ characterize the output uniquely.
`mem_runLengthMultiplicityEncoding_iff` identifies its keys and their multiplicities in $x$.

Source for the radix-sort step only: Donald E. Knuth, *The Art of Computer Programming,
Volume 3: Sorting and Searching*, 2nd ed., Addison-Wesley, 1998, §5.2.5, Algorithm R,
pp. 171–173. The run-packing construction and proofs are separate. -/
def runLengthMultiplicityEncoding (xs : List Nat) : List (Nat × Nat) :=
  ((radixSorted xs).splitBy (· == ·)).map packedRun

private theorem unpack_packedRun {ys run : List Nat} (hrun : run ∈ ys.splitBy (· == ·)) :
    run = List.replicate (packedRun run).2 (packedRun run).1 := by
  cases run with
  | nil => rfl
  | cons k tail =>
    have hchain : (k :: tail).IsChain (· = ·) := by
      simpa using List.isChain_of_mem_splitBy hrun
    have htail := List.isChain_cons_eq_iff_eq_replicate.mp hchain
    simpa [packedRun, List.replicate_succ] using congrArg (List.cons k) htail

private theorem packedRuns_correct {ys : List Nat} (hsorted : ys.Pairwise (· ≤ ·)) :
    let pairs := (ys.splitBy (· == ·)).map packedRun
    pairs.Pairwise (fun p q => p.1 < q.1) ∧
      (∀ p ∈ pairs, 0 < p.2) ∧ pairs.flatMap (fun p => List.replicate p.2 p.1) = ys := by
  dsimp only
  have horder := (List.pairwise_flatten.mp (by
    simpa only [List.flatten_splitBy] using hsorted :
      (ys.splitBy (· == ·)).flatten.Pairwise (· ≤ ·))).2
  refine ⟨?_, ?_, ?_⟩
  · apply List.IsChain.pairwise
    rw [List.isChain_map]
    have hboundary := List.isChain_getLast_head_splitBy (· == ·) ys
    rw [List.isChain_iff_getElem] at hboundary ⊢
    rw [List.pairwise_iff_getElem] at horder
    intro i hi
    obtain ⟨ha, hb, hne⟩ := hboundary i hi
    have hi' : i < (ys.splitBy (· == ·)).length := by omega
    have ha' := List.getElem_mem (l := ys.splitBy (· == ·)) (n := i) hi'
    have hb' := List.getElem_mem (l := ys.splitBy (· == ·)) (n := i + 1) hi
    have hle := horder i (i + 1) hi' hi (Nat.lt_succ_self i) _ (List.getLast_mem ha) _
      (List.head_mem hb)
    have key_of_mem {run : List Nat} (hrun : run ∈ ys.splitBy (· == ·))
        {k : Nat} (hk : k ∈ run) : k = (packedRun run).1 := by
      have hrep : k ∈ List.replicate (packedRun run).2 (packedRun run).1 :=
        (unpack_packedRun hrun) ▸ hk
      exact (List.mem_replicate.mp hrep).2
    rw [key_of_mem ha' (List.getLast_mem ha), key_of_mem hb' (List.head_mem hb)] at hle hne
    exact Nat.lt_of_le_of_ne hle (by simpa using hne)
  · rintro p hp
    obtain ⟨run, hrun, rfl⟩ := List.mem_map.mp hp
    exact List.length_pos_of_ne_nil (List.ne_nil_of_mem_splitBy hrun)
  · rw [List.flatMap_def, List.map_map]
    conv_rhs => rw [← List.flatten_splitBy (· == ·) ys]
    apply congrArg List.flatten
    conv_rhs => rw [← List.map_id (ys.splitBy (· == ·))]
    exact List.map_congr_left fun run hrun => (unpack_packedRun hrun).symm

private theorem pack_replications (pairs : List (Nat × Nat))
    (hkeys : pairs.Pairwise (fun p q => p.1 < q.1)) (hpos : ∀ p ∈ pairs, 0 < p.2) :
    ((pairs.flatMap fun p => List.replicate p.2 p.1).splitBy (· == ·)).map packedRun = pairs := by
  rw [List.flatMap_def, List.splitBy_flatten, List.map_map]
  · conv_rhs => rw [← List.map_id pairs]
    apply List.map_congr_left
    rintro ⟨k, c⟩ hp
    have hc : c ≠ 0 := Nat.ne_of_gt (hpos _ hp)
    simp [packedRun, List.headD_eq_head?_getD, List.head?_replicate, hc]
  · intro hnil
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp hnil
    have heqlen := congrArg List.length heq
    simp only [List.length_replicate, List.length_nil] at heqlen
    exact Nat.ne_of_gt (hpos p hp) heqlen
  · intro run hrun
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hrun
    simpa only [beq_iff_eq] using
      (List.pairwise_replicate_of_refl (R := (· = ·)) (a := p.1) (n := p.2)).isChain
  · rw [List.isChain_map]
    apply List.IsChain.imp_of_mem_imp (p := hkeys.isChain)
    intro p q hp hq hpq
    have hnonempty (r : Nat × Nat) (hr : r ∈ pairs) : List.replicate r.2 r.1 ≠ [] := by
      simpa using Nat.ne_of_gt (hpos r hr)
    refine ⟨hnonempty p hp, hnonempty q hq, ?_⟩
    simpa using Nat.ne_of_lt hpq

/-- **Characterization of run-length multiplicity encoding.** A list of natural-number pairs
is the encoding of a finite list $x$ of natural numbers if and only if its keys strictly increase,
its counts are positive, and expanding each pair into the given number of copies of its key gives
$x$ in nondecreasing order. In particular, the encoding exists and is unique, including for empty
input. -/
theorem runLengthMultiplicityEncoding_eq_iff (xs : List Nat) (pairs : List (Nat × Nat)) :
    runLengthMultiplicityEncoding xs = pairs ↔
      pairs.Pairwise (fun p q => p.1 < q.1) ∧ (∀ p ∈ pairs, 0 < p.2) ∧
        (let expanded := pairs.flatMap (fun p => List.replicate p.2 p.1)
         expanded.Pairwise (· ≤ ·) ∧ expanded.Perm xs) := by
  obtain ⟨hsorted, hperm⟩ := radixSorted_correct xs
  rw [runLengthMultiplicityEncoding]
  constructor
  · rintro rfl
    obtain ⟨hkeys, hpos, hexpand⟩ := packedRuns_correct hsorted
    refine ⟨hkeys, hpos, ?_⟩
    dsimp only
    rw [hexpand]
    exact ⟨hsorted, hperm⟩
  · rintro ⟨hkeys, hpos, hexpandSorted, hexpandPerm⟩
    have hsame := List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
      hsorted hexpandSorted (hperm.trans hexpandPerm.symm)
    rw [hsame]
    exact pack_replications pairs hkeys hpos

private theorem count_expansion_of_mem {pairs : List (Nat × Nat)} {p : Nat × Nat}
    (hkeys : pairs.Pairwise (fun p q => p.1 < q.1)) (hp : p ∈ pairs) :
    (pairs.flatMap (fun q => List.replicate q.2 q.1)).count p.1 = p.2 := by
  induction pairs with
  | nil => simp at hp
  | cons q qs ih =>
    rw [List.pairwise_cons] at hkeys
    rw [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [List.count_replicate_self, List.count_eq_zero_of_not_mem, Nat.add_zero]
      intro hm
      obtain ⟨r, hr, hrep⟩ := List.mem_flatMap.mp hm
      exact (Nat.ne_of_lt (hkeys.1 r hr)) (List.mem_replicate.mp hrep).2
    · simp [List.count_replicate, Nat.ne_of_lt (hkeys.1 p hp), ih hkeys.2 hp]

/-- **Keys and counts in a multiplicity encoding.** For a finite list $x$ of natural numbers,
$(k,c)$ occurs in its run-length multiplicity encoding exactly when $k$ occurs in $x$ and $c$
is the number of occurrences of $k$ in $x$. -/
theorem mem_runLengthMultiplicityEncoding_iff (xs : List Nat) (k c : Nat) :
    (k, c) ∈ runLengthMultiplicityEncoding xs ↔ k ∈ xs ∧ c = xs.count k := by
  let pairs := runLengthMultiplicityEncoding xs
  have ⟨hkeys, hpos, _, hperm⟩ := (runLengthMultiplicityEncoding_eq_iff xs pairs).mp rfl
  constructor
  · intro hp
    have hcount := (count_expansion_of_mem hkeys hp).symm.trans (hperm.count_eq k)
    exact ⟨hperm.mem_iff.mp (List.mem_flatMap.mpr
      ⟨(k, c), hp, List.mem_replicate.mpr ⟨Nat.ne_of_gt (hpos _ hp), rfl⟩⟩), hcount⟩
  · rintro ⟨hk, rfl⟩
    obtain ⟨⟨key, count⟩, hp, hrep⟩ := List.mem_flatMap.mp (hperm.mem_iff.mpr hk)
    have heq : k = key := (List.mem_replicate.mp hrep).2
    subst key
    have hcount := (count_expansion_of_mem hkeys hp).symm.trans (hperm.count_eq k)
    simpa only [← hcount] using hp

end Cslib.Algorithms.Lean.TimeM
