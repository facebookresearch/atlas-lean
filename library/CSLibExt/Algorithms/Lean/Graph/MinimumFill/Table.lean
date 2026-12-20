/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Completion
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.FinRange

/-!
# Subset dynamic programming for least fill

The state consists of the surviving vertices. The initial graph and this set determine
which pairs of survivors are connected via eliminated vertices. Charge each originally
missing edge when its earlier endpoint is removed. With that convention the future
charges depend on the survivor set alone. We store a minimum count and one attaining
suffix order in every row, without enumerating vertex permutations or supergraphs.
-/

public section
namespace Cslib.Algorithms.Lean.MinimumFill
open Finset
variable {n : ℕ}

/-- **A permutation of the surviving original vertices.**

Source: nodup list with precisely the requested vertex set. -/
@[expose] def Lists (T : Finset (Fin n)) (l : List (Fin n)) := l.Nodup ∧ l.toFinset = T

/-- **An optimal suffix row attains its score and bounds every competitor order.**
`Best E T (k, l)` holds when `Lists T l`, `forced E l` has `k` elements, and `k` is at most the
number of elements of `forced E q` for every `q` with `Lists T q`.

Source: subset Bellman invariant proved here. -/
@[expose] def Best (E : Edges n) (T : Finset (Fin n)) (r : ℕ × List (Fin n)) :=
  Lists T r.2 ∧ (forced E r.2).card = r.1 ∧ ∀ q, Lists T q → r.1 ≤ (forced E q).card

/-- **Try every possible next pivot and keep an attaining minimum.** Let `D` be `matrix E`
over the vertices outside `T`. For each `v` in `T`, in increasing order, the candidate is
`((incident E D T v).card + (prev (T.erase v)).1, v :: (prev (T.erase v)).2)`. `update`
returns a candidate of least score, chosen by `List.minOn?`, or `(0, [])` when `T` is empty.

Source: disjoint incident-edge costs (`count_cons`) and minimization over next vertices. -/
def update (E : Edges n) (T : Finset (Fin n)) (prev : Finset (Fin n) → ℕ × List (Fin n)) :=
  let D := matrix E (univ \ T).sort
  let opts := T.sort.map fun v =>
    let r := prev (T.erase v)
    ((incident E D T v).card + r.1, v::r.2)
  (opts.minOn? Prod.fst).getD (0,[])

private theorem extend {E : Edges n} (sym : ∀ a b, (a, b) ∈ E → (b, a) ∈ E) {T v r}
    (m : v ∈ T) (ok : Best E (T.erase v) r) : Lists T (v::r.2) ∧
    (forced E (v::r.2)).card = (star E T v).card + r.1 := by
  obtain ⟨⟨nd,set⟩,size,_⟩ := ok
  have fresh : v ∉ r.2 := fun h => notMem_erase v T (set ▸ List.mem_toFinset.mpr h)
  have eq : (v::r.2).toFinset = T := by simp [set,insert_erase m]
  exact ⟨⟨List.nodup_cons.mpr ⟨fresh,nd⟩,eq⟩,by rw [count_cons sym fresh,eq,size]⟩

-- Any competitor has a first vertex and pays that vertex's charge however it orders the rest.
/-- **One nonempty subset update is globally optimal given exact smaller rows.** Let `E` be
symmetric and `T` nonempty. If `prev (T.erase v)` is `Best` for `T.erase v` for every `v` in
`T`, then `update E T prev` is `Best` for `T`.

Source: fixed-order edge accounting and the subset recurrence here. -/
theorem update_best (E : Edges n) (sym : ∀ a b, (a, b) ∈ E → (b, a) ∈ E) {T : Finset (Fin n)}
    (ne : T.Nonempty) (prev) (ih : ∀ v ∈ T, Best E (T.erase v) (prev (T.erase v))) :
    Best E T (update E T prev) := by
  let f := fun v => ((star E T v).card + (prev (T.erase v)).1, v::(prev (T.erase v)).2)
  let opts := T.sort.map f
  have mem {v} (m : v ∈ T) : f v ∈ opts := List.mem_map_of_mem ((T.mem_sort (· ≤ ·)).mpr m)
  obtain ⟨x,mx⟩ := ne; have ht := List.ne_nil_of_mem (mem mx); let win := opts.minOn Prod.fst ht
  have pick : update E T prev = win := by
    change (opts.minOn? _).getD _ = _; rw [List.minOn?_eq_some_minOn ht]; rfl
  rw [pick]; obtain ⟨v,m,chosen⟩ := List.mem_map.mp (show win ∈ opts from List.minOn_mem)
  have mv := (T.mem_sort (· ≤ ·)).mp m; have cert := extend sym mv (ih _ mv)
  change f v = win at chosen
  refine ⟨chosen ▸ cert.1,chosen ▸ cert.2,?_⟩
  intro l legal; cases l with
  | nil => have e := legal.2; simp only [List.toFinset_nil] at e; simp [← e] at mx
  | cons a q =>
    have ⟨fresh,nd⟩ := List.nodup_cons.mp legal.1; have e := legal.2
    have ins : insert a q.toFinset = T := by simpa using e
    have ma : a ∈ T := ins ▸ mem_insert_self ..
    have tail : Lists (T.erase a) q := ⟨nd,by rw [← ins,erase_insert (by simpa using fresh)]⟩
    have least : win.1 ≤ (f a).1 := List.apply_minOn_le_of_mem (f := Prod.fst) (mem ma)
    rw [count_cons sym fresh,e]; exact least.trans (Nat.add_le_add_left ((ih _ ma).2.2 q tail) _)

/-- **Exactly the size-`k` candidate subsets as keys for one layer.** `keys n k` lists the sets of
entries of the length-`k` sublists of `List.finRange n`, in the order that `List.sublistsLen k`
gives.

Source: `List.sublistsLen` over the increasing original IDs. -/
@[expose] def keys (n k : ℕ) := ((List.finRange n).sublistsLen k).map List.toFinset

-- This is a state count, not a unit-cost bound on matrix saturation, lookup or reconstruction.
/-- **Each layer has a binomial number of records.** `keys n k` has `n.choose k` entries.

Source: `List.length_sublistsLen`. -/
theorem keys_length (n k : ℕ) : (keys n k).length = n.choose k := by
  simp [keys,List.length_sublistsLen]

private theorem has_key (T : Finset (Fin n)) : T ∈ keys n T.card := by
  let l := (List.finRange n).filter (fun i => i ∈ T)
  have same : l.toFinset = T := by ext i; simp [l]
  have nd : l.Nodup := (List.nodup_finRange n).filter _
  have len : l.length = T.card := by rw [← same,List.toFinset_card_of_nodup nd]
  exact List.mem_map.mpr ⟨l,List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩,same⟩

/-- **Materialize one layer of subset scores and elimination orders.** `layer E 0` is
`[(∅, (0, []))]`, and `layer E (k + 1)` pairs each `T` in `keys n (k + 1)` with
`update E T prev`, where `prev S` is the row stored for `S` in `layer E k` (or `(0, [])`).

Source: cardinality tabulation of minimum fill here. -/
def layer (E : Edges n) : ℕ → List (Finset (Fin n) × (ℕ × List (Fin n)))
  | 0 => [(∅,(0,[]))]
  | k+1 => let prev := layer E k
           (keys n (k+1)).map (fun T => (T,update E T (fun S => (prev.lookup S).getD (0,[]))))

private theorem lookup_key (ks : List (Finset (Fin n))) (f : Finset (Fin n) → ℕ × List (Fin n))
    {T} (m : T ∈ ks) : ((ks.map (fun S => (S,f S))).lookup T).getD (0,[]) = f T := by
  induction ks with
  | nil => cases m
  | cons S ss ih => by_cases e : S = T
                    · subst S; simp
                    · simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm e)] using
                        ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))

/-- **Every relevant lookup attains the least number of forced fill edges.** If `E` is
symmetric and `T` has `k` elements, the row stored for `T` in `layer E k` (or `(0, [])` if
there is none) is `Best` for `T`.

Source: induction on the materialized subset layers. -/
theorem layer_best (E : Edges n) (sym : ∀ a b, (a, b) ∈ E → (b, a) ∈ E) (k T) (sz : T.card = k) :
    Best E T (((layer E k).lookup T).getD (0,[])) := by
  induction k generalizing T with
  | zero => obtain rfl := card_eq_zero.mp sz
            exact ⟨⟨.nil,rfl⟩,rfl,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    have m := has_key T; rw [sz] at m; rw [layer,lookup_key _ _ m]
    apply update_best _ sym (card_pos.mp (by omega)); intro v mv
    apply ih; rw [card_erase_of_mem mv]; omega

end Cslib.Algorithms.Lean.MinimumFill
