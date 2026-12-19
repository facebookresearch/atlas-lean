/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Family
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Fintype.Powerset

/-!
# Counting consecutive-ones orders by subsets of remaining columns

The row indexed by `T` stores just the number of legal completions. It reads previously
materialized counts indexed by `T.erase x` for each admissible next column. No factorial
list of permutations is allocated to compute the count or decide recognition.
-/

public section
namespace Cslib.Algorithms.Lean.ConsecutiveOnes
open Finset
variable {n : ℕ}

/-- **Column subsets of a fixed cardinality.** `keys n k` lists the sets of entries of the
length-`k` sublists of `List.finRange n`, in the order that `List.sublistsLen` gives.

Source: `List.sublistsLen` on `List.finRange`. -/
@[expose] def keys (n k : ℕ) := ((List.finRange n).sublistsLen k).map List.toFinset

-- This counts states, not the time spent on row checks or association-list lookups.
/-- **A cardinality layer has a binomial number of records.** The list `keys n k` has length
$\binom{n}{k}$.

Source: Mathlib `List.length_sublistsLen`. -/
theorem keys_length (n k : ℕ) : (keys n k).length = n.choose k := by
  simp [keys,List.length_sublistsLen]

private theorem has_key (T : Finset (Fin n)) : T ∈ keys n T.card := by
  let l := (List.finRange n).filter (fun i => i ∈ T)
  have same : l.toFinset = T := by ext i; simp [l]
  have nd : l.Nodup := (List.nodup_finRange n).filter _
  have len : l.length = T.card := by rw [← same,List.toFinset_card_of_nodup nd]
  exact List.mem_map.mpr ⟨l,List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩,same⟩

/-- **All stored cardinality layers.** A `Table n` is a list of layers, each a list of pairs of a
column subset and a count.

Source: defined here (subset table representation). -/
abbrev Table (n : ℕ) := List (List (Finset (Fin n) × ℕ))

/-- **Lookup the completion count.** `count B T` is the count in the first pair with `T` in layer
`T.card` (counting from `0`) of `B`, or `0` if there is none.

Source: lookup for the materialized subset layers here. -/
@[expose] def count (B : Table n) (T : Finset (Fin n)) := ((B[T.card]?.getD []).lookup T).getD 0

/-- **Build all layers through a chosen cardinality.** `build rows 0 = [[(∅, 1)]]`, and
`build rows (k + 1)` appends to `build rows k` the layer pairing each `T` in `keys n (k + 1)` with
`addBranches rows T (count (build rows k))`.

Source: disjoint recurrence `addBranches_card` implemented bottom-up. -/
def build (rows : List (Finset (Fin n))) : ℕ → Table n
  | 0 => [[(∅,1)]]
  | k+1 => let prev := build rows k
           prev ++ [(keys n (k+1)).map (fun T => (T,addBranches rows T (count prev)))]

private theorem len_table (rows : List (Finset (Fin n))) (k) : (build rows k).length = k+1 := by
  induction k <;> simp [build, *]

private theorem lookup_key (ks : List (Finset (Fin n))) (f : Finset (Fin n) → ℕ) {T} (m : T ∈ ks) :
    ((ks.map (fun S => (S,f S))).lookup T).getD 0 = f T := by
  induction ks with
  | nil => cases m
  | cons S ss ih =>
    by_cases eq : S = T
    · subst S; simp
    · have e := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      simpa [List.lookup_cons,e] using ih ((List.mem_cons.mp m).resolve_left (Ne.symm eq))

/-- **Every computed count is the exact number of distinct legal column completions.** For `T` with
at most `k` elements, `count (build rows k) T` is the number of elements of `family rows T`, that
is, of valid labeled orders of `T`.

Source: induction over actual table lookups using the disjoint first-choice count. -/
theorem count_correct (rows : List (Finset (Fin n))) (k T) (sz : T.card ≤ k) :
    count (build rows k) T = (family rows T).card := by
  induction k generalizing T with
  | zero =>
    obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero sz); simp [count,build,family_empty]
  | succ k ih =>
    by_cases eq : T.card = k+1
    · have m := has_key T; rw [eq] at m
      rw [build,count,List.getElem?_append_right (by simp [len_table,eq]),len_table,eq]
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]; rw [lookup_key _ _ m]
      apply addBranches_card _ _ (card_pos.mp (by omega)); intro x hx
      apply ih; rw [card_erase_of_mem hx]; omega
    · rw [build,count,List.getElem?_append_left (by rw [len_table]; omega)]
      exact ih T (by omega)

end Cslib.Algorithms.Lean.ConsecutiveOnes
