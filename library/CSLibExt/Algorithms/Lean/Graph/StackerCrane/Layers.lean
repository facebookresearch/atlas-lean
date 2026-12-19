/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Services
public import Mathlib.Data.List.Sublists

/-!
# Tabulating required-arc subsets

Build the next layer after its predecessor is complete. Keys are sets of remaining
service IDs; each row stores an expanded route per last move. Thus different service
orders which reach the same state reuse the same subproblem. The connector matrix is
supplied once and reused across all layers.
-/

public section
namespace Cslib.Algorithms.Lean.StackerCrane
open Finset

/-- **The subsets of a service universe at one cardinality.** Generate only sublists of
the requested length from the sorted distinct IDs, then forget their enumeration order.

Source: Mathlib `List.sublistsLen` on the finite service set. -/
@[expose] def keys {M : Catalog} (U : Finset (Id M)) (k : ℕ) :=
  (U.sort.sublistsLen k).map List.toFinset

-- This is a count of keys, not a bound on list lookup time or total route-copying cost.
/-- **Exact row count per layer.** The list `keys U k` has length $\binom{|U|}{k}$.

Source: Mathlib's `List.length_sublistsLen`. -/
theorem keys_length {M : Catalog} (U : Finset (Id M)) (k) :
    (keys U k).length = U.card.choose k := by
  simp [keys,List.length_sublistsLen]

private theorem has_key {M : Catalog} {K U : Finset (Id M)} (sub : K ⊆ U) : K ∈ keys U K.card := by
  let l := U.sort.filter (fun i => i ∈ K)
  have same : l.toFinset = K := by
    ext i; simp only [l,List.mem_toFinset,List.mem_filter,Finset.mem_sort,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨sub m,m⟩⟩
  have nd : l.Nodup := (U.sort_nodup (· ≤ ·)).filter _
  have len : l.length = K.card := by rw [← same,List.toFinset_card_of_nodup nd]
  exact List.mem_map.mpr ⟨l,List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩,same⟩

/-- **One cardinality layer with one move-indexed vector per subset key.** Unreachable
cells contain `none`; a present empty list is a genuine zero-length route.

Source: storage representation used here. -/
abbrev Table (M : Catalog) := List (Finset (Id M) × Vector (Option (List (Id M))) M.length)

private def buildRows {M : Catalog} (ks : List (Finset (Id M)))
    (f : Finset (Id M) → Id M → Option (List (Id M))) : Table M :=
  ks.map (fun K => (K,Vector.ofFn (f K)))

private def readRow {M : Catalog} (rows : Table M) (K : Finset (Id M)) (last : Id M) :=
  (rows.lookup K).bind (fun row => row[last.val])

private theorem read_built {M : Catalog} (ks : List (Finset (Id M))) (f) (K) (e : Id M)
    (m : K ∈ ks) : readRow (buildRows ks f) K e = f K e := by
  suffices eq : (buildRows ks f).lookup K = some (Vector.ofFn (f K)) by
    simp [readRow,eq]
  unfold buildRows; induction ks with
  | nil => cases m
  | cons a l ih =>
    by_cases same : a = K
    · subst a; simp
    · have no : (K == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simpa [List.lookup_cons,no] using ih ((List.mem_cons.mp m).resolve_left (Ne.symm same))

/-- **Tabulate service sets in increasing cardinality.** `layer M conn a U 0` has the single key
`∅`, whose row maps each move `j` to `conn j a`. For `k ≥ 1`, `layer M conn a U k` has one row for
each `K` in `keys U k` (the sets of entries of the length-`k` sublists of the sorted list of `U`),
in that order, mapping each move `last` to `advance M conn prior K last`, where `prior L i` is the
entry for `L` and `i` in `layer M conn a U (k - 1)`, or `none` if `L` is not a key there.

Source: subset service-order dynamic program developed here. -/
def layer (M : Catalog) (conn : Id M → Id M → Option (List (Id M))) (a : Id M)
    (U : Finset (Id M)) : ℕ → Table M
  | 0 => buildRows [∅] (fun _ j => conn j a)
  | k+1 => let prev := layer M conn a U k
           buildRows (keys U (k+1)) (advance M conn (readRow prev))

-- The returned list resumes at the head of `last`; it does not charge that previously executed move
-- again.
/-- **Read the continuation from a completed layer.** `continuation M conn a K last` is the entry
for `K` and `last` in the size-`|K|` layer `layer M conn a K K.card`; optimality for cheapest
connectors is `continuation_spec`.

Source: original-move reconstruction from the tabulated states here. -/
def continuation (M : Catalog) (conn : Id M → Id M → Option (List (Id M))) (a : Id M)
    (K : Finset (Id M)) (last : Id M) := readRow (layer M conn a K K.card) K last

private theorem layer_ok {M : Catalog} {conn : Id M → Id M → Option (List (Id M))}
    (correct : ∀ a b, Best (Walk M (dst M a) (src M b)) (conn a b))
    (a : Id M) (U : Finset (Id M)) (k) (K : Finset (Id M)) (j : Id M) (sub : K ⊆ U)
    (size : K.card = k) : Best (Residual M a j K) (readRow (layer M conn a U k) K j) := by
  induction k generalizing K j with
  | zero =>
    obtain rfl := card_eq_zero.mp size; rw [layer,read_built _ _ _ _ (List.mem_singleton_self _)]
    simpa [Best,Residual,Covers] using correct j a
  | succ k ih =>
    have m := has_key sub; rw [size] at m
    rw [layer,read_built _ _ _ _ m]; apply advance_spec (card_pos.mp (by omega)) correct
    intro i mi; exact ih _ _ ((erase_subset ..).trans sub) (by rw [card_erase_of_mem mi]; omega)

-- Even a competitor which repeats services, uses them in deadheading, or revisits vertices is
-- covered; it is not restricted to a Hamiltonian path on the physical vertices.
/-- **Continuations attain least traversal charge against all residual walks.** If each `conn x y`
is a cheapest walk from the head of `x` to the tail of `y` (or `none` when there is none), then
`continuation M conn a K last` is a cheapest walk from the head of `last` to the tail of `a`
traversing every move of `K`, or `none` when there is none.

Source: induction over the actual subset table and first-mark recurrence proved here. -/
theorem continuation_spec {M : Catalog} {conn : Id M → Id M → Option (List (Id M))}
    (correct : ∀ a b, Best (Walk M (dst M a) (src M b)) (conn a b)) (a K last) :
    Best (Residual M a last K) (continuation M conn a K last) :=
  layer_ok correct a K _ K last (by rfl) rfl

end Cslib.Algorithms.Lean.StackerCrane
