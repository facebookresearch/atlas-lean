/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RelationalAlgebra

/-!
# Physical join operators

The join algorithms that query engines execute, proved to compute the natural join (`join`):
**nested-loop join** (`nestedLoopJoin`), **block nested-loop join** (`blockNestedLoopJoin`),
**merge join** (`mergeJoin`) over inputs sorted by a join key, **sort-merge join**
(`sortMergeJoin`), and **hash join** (`hashJoin`). Each operator takes lists of tuples, which
may contain duplicates; except for `mergeJoin`, whose inputs are sorted by the join key, the
inputs may come in any order (`blockNestedLoopJoin` takes lists of blocks), and its
correctness theorem says the set of output tuples is the natural join of the sets of input
tuples. This file covers set semantics only, and output order is not specified; the output
multiplicities (bag semantics) are in `CSLibExt.Databases.PhysicalJoinMultiplicities`.

`Tuple.restrict_inter_eq_of_compatible` says compatible tuples over schemas `S` and `S'` agree
on `S ∩ S'`; it justifies using the restriction to the common attributes as the join key in
`sortMergeJoin_toFinset_of_isOver` and `hashJoin_toFinset_of_isOver`.

## References

* A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition,
  McGraw-Hill, 2019, Chapter 15 (Query Processing): nested-loop join, block nested-loop join,
  merge join and hash join. The Lean definitions and proofs here are original.
-/

@[expose] public section

namespace Cslib.Databases

open Tuple

/-! ### Nested-loop and block nested-loop join -/

/-- **Nested-loop join.** For lists `r` and `s` of tuples, the outer loop runs over `r` and the
inner loop over `s`; each compatible pair `(t, u)` contributes the merge `merge t u`. Input
lists may contain duplicates and come in any order. Deciding compatibility needs
`[Fintype A]` and `[DecidableEq D]`. -/
def nestedLoopJoin {A D : Type*} [Fintype A] [DecidableEq D] (r s : List (Tuple A D)) :
    List (Tuple A D) :=
  r.flatMap fun t => (s.filter fun u => decide (Compatible t u)).map fun u => merge t u

/-- Membership in the nested-loop join: a tuple is in the output iff it is the merge of a
compatible pair of a tuple of `r` and a tuple of `s`. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
theorem mem_nestedLoopJoin {A D : Type*} [Fintype A] [DecidableEq D] {r s : List (Tuple A D)}
    {x : Tuple A D} :
    x ∈ nestedLoopJoin r s ↔ ∃ t ∈ r, ∃ u ∈ s, Compatible t u ∧ merge t u = x := by
  simp [nestedLoopJoin, List.mem_flatMap, List.mem_map, List.mem_filter, and_assoc]

/-- **Nested-loop join refines the natural join (set semantics).** For all lists `r` and `s`
of tuples, the set of output tuples of `nestedLoopJoin r s` is the natural join of the sets of
input tuples. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem nestedLoopJoin_toFinset {A D : Type*} [Fintype A] [DecidableEq D]
    (r s : List (Tuple A D)) :
    (nestedLoopJoin r s).toFinset = join r.toFinset s.toFinset := by
  ext x
  simp [List.mem_toFinset, mem_nestedLoopJoin, mem_join]

/-- **Block nested-loop join.** The outer input is given as a list `rs` of blocks and the inner
input as a list `ss` of blocks (for example, the pages of each relation). For each outer block
the inner input is scanned once, block by block, and each pair of blocks is joined by nested
loops. Needs `[Fintype A]` and `[DecidableEq D]`. -/
def blockNestedLoopJoin {A D : Type*} [Fintype A] [DecidableEq D]
    (rs ss : List (List (Tuple A D))) : List (Tuple A D) :=
  rs.flatMap fun rb => ss.flatMap fun sb => nestedLoopJoin rb sb

/-- **Block nested-loop join refines the natural join (set semantics), for every partition of
the inputs into blocks.** For all lists of blocks `rs` and `ss`, the set of output tuples is the
natural join of the sets of tuples of the concatenated inputs `rs.flatten` and `ss.flatten`.
No hypothesis on block sizes is needed. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem blockNestedLoopJoin_toFinset {A D : Type*} [Fintype A] [DecidableEq D]
    (rs ss : List (List (Tuple A D))) :
    (blockNestedLoopJoin rs ss).toFinset = join rs.flatten.toFinset ss.flatten.toFinset := by
  ext x
  simp only [List.mem_toFinset, blockNestedLoopJoin, List.mem_flatMap, mem_nestedLoopJoin,
    mem_join, List.mem_flatten]
  constructor
  · rintro ⟨rb, hrb, sb, hsb, t, htrb, u, husb, hcomp, rfl⟩
    exact ⟨t, ⟨rb, hrb, htrb⟩, u, ⟨sb, hsb, husb⟩, hcomp, rfl⟩
  · rintro ⟨t, ⟨rb, hrb, htrb⟩, u, ⟨sb, hsb, husb⟩, hcomp, rfl⟩
    exact ⟨rb, hrb, sb, hsb, t, htrb, u, husb, hcomp, rfl⟩

/-! ### Join keys -/

/-- **Compatible tuples agree on the common attributes.** If `t` is a tuple over the schema
`S`, `u` is a tuple over the schema `S'`, and `t` and `u` are compatible, then their
restrictions to the common attributes `S ∩ S'` are equal. Needs `[DecidableEq A]`. -/
theorem Tuple.restrict_inter_eq_of_compatible {A D : Type*} [DecidableEq A] {S S' : Finset A}
    {t u : Tuple A D} (ht : t.IsOver S) (hu : u.IsOver S') (h : Compatible t u) :
    t.restrict (S ∩ S') = u.restrict (S ∩ S') := by
  funext a
  by_cases ha : a ∈ S ∩ S'
  · obtain ⟨haS, haS'⟩ := Finset.mem_inter.mp ha
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((ht a).2 haS)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((hu a).2 haS')
    rcases h a with h' | h' | h'
    · rw [hx] at h'
      simp at h'
    · rw [hy] at h'
      simp at h'
    · simp only [restrict_apply, ite_eq_left ha]
      exact h'
  · simp only [restrict_apply, ite_eq_right ha]

/-! ### Merge join and sort-merge join -/

/-- The head of a list sorted by `key` has the least key. Needs a linear order on `κ`. -/
private theorem pairwise_head_le {A D κ : Type*} [LinearOrder κ] {key : Tuple A D → κ}
    {a x : Tuple A D} {l : List (Tuple A D)}
    (h : (a :: l).Pairwise fun t t' => key t ≤ key t') (hx : x ∈ a :: l) :
    key a ≤ key x := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact le_rfl
  · exact (List.pairwise_cons.mp h).1 x hx

/-- Every element of the `takeWhile (key · = k)` prefix has key `k`. Needs a linear order on
the key type `κ`. -/
private theorem key_eq_of_mem_takeWhile {A D κ : Type*} [LinearOrder κ]
    {key : Tuple A D → κ} {k : κ} {l : List (Tuple A D)} {x : Tuple A D}
    (hx : x ∈ l.takeWhile fun y => decide (key y = k)) : key x = k := by
  induction l with
  | nil => simp at hx
  | cons a l' ih =>
    by_cases hpa : key a = k
    · have htw : (a :: l').takeWhile (fun y => decide (key y = k)) =
          a :: l'.takeWhile (fun y => decide (key y = k)) := by simp [hpa]
      rw [htw] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpa
      · exact ih hx
    · have htw : (a :: l').takeWhile (fun y => decide (key y = k)) = [] := by simp [hpa]
      rw [htw] at hx
      simp at hx

/-- In a list sorted by `key` where every key is at least `k`, every element past the
`takeWhile (key · = k)` prefix has key different from `k`. Needs a linear order on `κ`. -/
private theorem key_ne_of_mem_dropWhile {A D κ : Type*} [LinearOrder κ]
    {key : Tuple A D → κ} {k : κ} {l : List (Tuple A D)} {x : Tuple A D}
    (hord : l.Pairwise fun t t' => key t ≤ key t') (hge : ∀ y ∈ l, k ≤ key y)
    (hx : x ∈ l.dropWhile fun y => decide (key y = k)) : key x ≠ k := by
  induction l with
  | nil => simp at hx
  | cons a l' ih =>
    by_cases hpa : key a = k
    · have htw : (a :: l').dropWhile (fun y => decide (key y = k)) =
          l'.dropWhile (fun y => decide (key y = k)) := by simp [hpa]
      rw [htw] at hx
      exact ih (List.pairwise_cons.mp hord).2
        (fun y hy => hge y (List.mem_cons_of_mem a hy)) hx
    · have htw : (a :: l').dropWhile (fun y => decide (key y = k)) = a :: l' := by
        simp [hpa]
      rw [htw] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpa
      · have hkle : k ≤ key a := hge a (List.mem_cons.mpr (Or.inl rfl))
        have hklt : k < key a := lt_of_le_of_ne hkle (Ne.symm hpa)
        have hle : key a ≤ key x := (List.pairwise_cons.mp hord).1 x hx
        have hlt : k < key x := lt_of_lt_of_le hklt hle
        exact ne_of_gt hlt

/-- The merge phase of merge join, with `fuel` bounding the number of steps. On inputs sorted
by `key`, it advances the side whose head has the smaller key; when the head keys are equal
it takes the maximal prefix of each side with that key (the groups of equal join values,
duplicates included), joins the two groups by nested loops, which also checks compatibility,
and continues after both groups. Needs `[Fintype A]`, `[DecidableEq D]` and a linear order
on the key type `κ`. -/
def mergeJoinAux {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    (key : Tuple A D → κ) : ℕ → List (Tuple A D) → List (Tuple A D) → List (Tuple A D)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, _ :: _, [] => []
  | n + 1, t :: r, u :: s =>
    if key t < key u then mergeJoinAux key n r (u :: s)
    else if key u < key t then mergeJoinAux key n (t :: r) s
    else
      nestedLoopJoin ((t :: r).takeWhile fun x => decide (key x = key t))
          ((u :: s).takeWhile fun y => decide (key y = key t)) ++
        mergeJoinAux key n ((t :: r).dropWhile fun x => decide (key x = key t))
          ((u :: s).dropWhile fun y => decide (key y = key t))

/-- **Merge join** of two inputs sorted by the join key `key`, with enough fuel for every
step (each step consumes at least one tuple). Needs `[Fintype A]`, `[DecidableEq D]` and a
linear order on the key type `κ`. -/
def mergeJoin {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    (key : Tuple A D → κ) (r s : List (Tuple A D)) : List (Tuple A D) :=
  mergeJoinAux key (r.length + s.length) r s

-- Splitting both inputs preserves output order if no compatible pair crosses the split.
private theorem nestedLoopJoin_append_of_incompatible {A D : Type*} [instA : Fintype A]
    [instD : DecidableEq D] {r₁ r₂ s₁ s₂ : List (Tuple A D)}
    (h₁₂ : ∀ t ∈ r₁, ∀ u ∈ s₂, ¬ Compatible t u)
    (h₂₁ : ∀ t ∈ r₂, ∀ u ∈ s₁, ¬ Compatible t u) :
    nestedLoopJoin r₁ s₁ ++ nestedLoopJoin r₂ s₂ = nestedLoopJoin (r₁ ++ r₂) (s₁ ++ s₂) := by
  have empty {t : Tuple A D} {s : List (Tuple A D)} (h : ∀ u ∈ s, ¬ Compatible t u) :
      (s.filter fun u => decide (Compatible t u)) = [] := by
    simpa only [List.filter_eq_nil_iff, decide_eq_true_eq] using h
  unfold nestedLoopJoin
  rw [List.flatMap_append]
  congr 1
  · refine List.flatMap_congr fun t ht => ?_
    rw [List.filter_append, empty (h₁₂ t ht), List.append_nil]
  · refine List.flatMap_congr fun t ht => ?_
    rw [List.filter_append, empty (h₂₁ t ht), List.nil_append]

-- If compatible tuples have equal keys, merge join on sorted inputs with enough fuel
-- emits exactly the nested-loop list. Both set and bag semantics follow by forgetting order.
theorem mergeJoinAux_eq_nestedLoopJoin {A D κ : Type*} [instA : Fintype A]
    [instD : DecidableEq D] [instκ : LinearOrder κ] {key : Tuple A D → κ}
    (n : ℕ) {r s : List (Tuple A D)} (hn : r.length + s.length ≤ n)
    (hr : r.Pairwise fun t t' => key t ≤ key t') (hs : s.Pairwise fun u u' => key u ≤ key u')
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    mergeJoinAux key n r s = nestedLoopJoin r s := by
  induction n generalizing r s with
  | zero =>
    have hr0 : r = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hr0, mergeJoinAux, nestedLoopJoin]
  | succ n ih =>
    obtain _ | ⟨t, r⟩ := r
    · simp [mergeJoinAux, nestedLoopJoin]
    obtain _ | ⟨u, s⟩ := s
    · simp [mergeJoinAux, nestedLoopJoin, List.flatMap_eq_nil_iff]
    -- Each step consumes two prefixes, one possibly empty, and recurses on the suffixes.
    have step {r₁ r₂ s₁ s₂ : List (Tuple A D)} (dr : r₁ ++ r₂ = t :: r)
        (ds : s₁ ++ s₂ = u :: s) (hne : r₁ ≠ [] ∨ s₁ ≠ [])
        (h₁₂ : ∀ x ∈ r₁, ∀ y ∈ s₂, key x ≠ key y)
        (h₂₁ : ∀ x ∈ r₂, ∀ y ∈ s₁, key x ≠ key y) :
        nestedLoopJoin r₁ s₁ ++ mergeJoinAux key n r₂ s₂ = nestedLoopJoin (t :: r) (u :: s) := by
      rw [← dr] at hn hr hkey ⊢
      rw [← ds] at hn hs hkey ⊢
      have hn' : r₂.length + s₂.length ≤ n := by
        simp only [List.length_append] at hn
        simp only [ne_eq, ← List.length_eq_zero_iff] at hne
        omega
      simp only [List.mem_append] at hkey
      rw [ih hn' (List.pairwise_append.mp hr).2.1 (List.pairwise_append.mp hs).2.1
        (fun x hx y hy => hkey x (.inr hx) y (.inr hy))]
      exact nestedLoopJoin_append_of_incompatible
        (fun x hx y hy h => h₁₂ x hx y hy (hkey x (.inl hx) y (.inr hy) h))
        (fun x hx y hy h => h₂₁ x hx y hy (hkey x (.inr hx) y (.inl hy) h))
    rw [mergeJoinAux]
    split
    · rename_i hlt
      refine step (r₁ := [t]) (r₂ := r) (s₁ := []) (s₂ := u :: s) rfl rfl (by simp) ?_ (by simp)
      intro x hx y hy
      rw [List.mem_singleton.mp hx]
      exact (hlt.trans_le (pairwise_head_le hs hy)).ne
    split
    · rename_i hgt
      refine step (r₁ := []) (r₂ := t :: r) (s₁ := [u]) (s₂ := s) rfl rfl (by simp) (by simp) ?_
      intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact (hgt.trans_le (pairwise_head_le hr hx)).ne'
    · rename_i hlt hgt
      have heq : key t = key u := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      refine step List.takeWhile_append_dropWhile List.takeWhile_append_dropWhile
        (Or.inl (by simp)) ?_ ?_
      · intro x hx y hy hxy
        have hge : ∀ z ∈ u :: s, key t ≤ key z := fun _ hz => heq.le.trans (pairwise_head_le hs hz)
        exact key_ne_of_mem_dropWhile hs hge hy (hxy.symm.trans (key_eq_of_mem_takeWhile hx))
      · intro x hx y hy hxy
        exact key_ne_of_mem_dropWhile hr (fun _ hz => pairwise_head_le hr hz) hx
          (hxy.trans (key_eq_of_mem_takeWhile hy))

/-- **Merge join refines the natural join (set semantics).** Hypotheses: a linear order on
the key type `κ`; both inputs sorted by `key` (`hr`, `hs`, as `List.Pairwise` of `≤` on keys,
so equal keys may repeat); and `key` is a join key for these inputs (`hkey`): compatible
tuples of `r` and `s` have equal keys. Groups of equal keys of any size are handled. Needs
`[Fintype A]` and `[DecidableEq D]`. -/
theorem mergeJoin_toFinset {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    {key : Tuple A D → κ} {r s : List (Tuple A D)}
    (hr : r.Pairwise fun t t' => key t ≤ key t') (hs : s.Pairwise fun u u' => key u ≤ key u')
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (mergeJoin key r s).toFinset = join r.toFinset s.toFinset := by
  unfold mergeJoin
  rw [mergeJoinAux_eq_nestedLoopJoin _ le_rfl hr hs hkey, nestedLoopJoin_toFinset]

/-- **Sort-merge join:** sort both inputs by `key` with `List.mergeSort`, then merge join.
Needs `[Fintype A]`, `[DecidableEq D]` and a linear order on the key type `κ`. -/
def sortMergeJoin {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    (key : Tuple A D → κ) (r s : List (Tuple A D)) : List (Tuple A D) :=
  mergeJoin key (r.mergeSort fun t t' => decide (key t ≤ key t'))
    (s.mergeSort fun u u' => decide (key u ≤ key u'))

/-- Sorting by `key` with `List.mergeSort` produces a list sorted by `key`. Needs a linear
order on the key type `κ`. -/
private theorem pairwise_mergeSort_key {A D κ : Type*} [LinearOrder κ]
    {key : Tuple A D → κ} (r : List (Tuple A D)) :
    (r.mergeSort fun t t' => decide (key t ≤ key t')).Pairwise fun t t' => key t ≤ key t' := by
  have htrans : ∀ a b c : Tuple A D, key a ≤ key b → key b ≤ key c → key a ≤ key c :=
    fun _ _ _ hab hbc => le_trans hab hbc
  have h := List.pairwise_mergeSort (le := fun t t' => decide (key t ≤ key t'))
    (fun a b c hab hbc => by
      have hab' : key a ≤ key b := by simpa using hab
      have hbc' : key b ≤ key c := by simpa using hbc
      simpa using htrans a b c hab' hbc')
    (fun a b => by simpa using le_total (key a) (key b))
    r
  exact h.imp fun hab => by simpa using hab

/-- **Sort-merge join refines the natural join (set semantics).** Hypotheses: a linear order
on the key type `κ`, and `key` is a join key for the inputs (`hkey`): compatible tuples of `r`
and `s` have equal keys. The inputs need not be sorted. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
theorem sortMergeJoin_toFinset {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    {key : Tuple A D → κ} {r s : List (Tuple A D)}
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (sortMergeJoin key r s).toFinset = join r.toFinset s.toFinset := by
  unfold sortMergeJoin
  have hperm1 : List.Perm (r.mergeSort fun t t' => decide (key t ≤ key t')) r :=
    List.mergeSort_perm _ _
  have hperm2 : List.Perm (s.mergeSort fun u u' => decide (key u ≤ key u')) s :=
    List.mergeSort_perm _ _
  have hkey' : ∀ t ∈ (r.mergeSort fun t t' => decide (key t ≤ key t')),
      ∀ u ∈ (s.mergeSort fun u u' => decide (key u ≤ key u')),
      Compatible t u → key t = key u :=
    fun t ht u hu h => hkey t (hperm1.mem_iff.mp ht) u (hperm2.mem_iff.mp hu) h
  rw [mergeJoin_toFinset (pairwise_mergeSort_key r) (pairwise_mergeSort_key s) hkey']
  congr 1
  · ext x
    simp only [List.mem_toFinset]
    exact hperm1.mem_iff
  · ext x
    simp only [List.mem_toFinset]
    exact hperm2.mem_iff

/-- **Sort-merge join of relations on their common attributes.** If `r` lists a relation over
the schema `S` and `s` a relation over the schema `S'`, then sort-merge join with the key
`enc (t.restrict (S ∩ S'))`, for any map `enc` into a linear order `κ`, computes the natural
join (set semantics: the output as a `Finset`, via `toFinset`). Needs `[Fintype A]`,
`[DecidableEq A]` and `[DecidableEq D]`. -/
theorem sortMergeJoin_toFinset_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] [LinearOrder κ] {S S' : Finset A} (enc : Tuple A D → κ)
    {r s : List (Tuple A D)} (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset) :
    (sortMergeJoin (fun t => enc (t.restrict (S ∩ S'))) r s).toFinset =
      join r.toFinset s.toFinset := by
  apply sortMergeJoin_toFinset
  intro t ht u hu hcomp
  have h := Tuple.restrict_inter_eq_of_compatible (hr t (List.mem_toFinset.mpr ht))
    (hs u (List.mem_toFinset.mpr hu)) hcomp
  simp only [h]

/-! ### Hash join -/

/-- **Hash join** with `m` partitions: the partitioning function `h` maps the join key
`key t` of each tuple to a partition index; partition `i` of `r` and partition `i` of `s` are
joined by nested loops, and the results are concatenated over `i`. Within each partition, the
operator emits the merge of every compatible pair. If compatible input tuples have equal keys,
pairs with different keys are rejected even when their hashes coincide. Needs
`[Fintype A]` and `[DecidableEq D]`. -/
def hashJoin {A D κ : Type*} [Fintype A] [DecidableEq D] {m : ℕ} (key : Tuple A D → κ)
    (h : κ → Fin m) (r s : List (Tuple A D)) : List (Tuple A D) :=
  (List.finRange m).flatMap fun i =>
    nestedLoopJoin (r.filter fun t => decide (h (key t) = i))
      (s.filter fun u => decide (h (key u) = i))

/-- **Hash join refines the natural join (set semantics), for every partitioning function.**
Hypothesis: `key` is a join key for the inputs (`hkey`): compatible tuples of `r` and `s` have
equal keys. The number of partitions `m` and the function `h` are arbitrary (collisions
allowed). Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem hashJoin_toFinset {A D κ : Type*} [Fintype A] [DecidableEq D] {m : ℕ}
    {key : Tuple A D → κ} (h : κ → Fin m) {r s : List (Tuple A D)}
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (hashJoin key h r s).toFinset = join r.toFinset s.toFinset := by
  ext x
  simp only [List.mem_toFinset, hashJoin, List.mem_flatMap, List.mem_finRange,
    mem_nestedLoopJoin, mem_join, true_and]
  simp only [List.mem_filter]
  constructor
  · rintro ⟨i, t, htrt, u, husu, hcomp, rfl⟩
    exact ⟨t, htrt.1, u, husu.1, hcomp, rfl⟩
  · rintro ⟨t, htr, u, hus, hcomp, rfl⟩
    have hkk : key t = key u := hkey t htr u hus hcomp
    refine ⟨h (key t), t, ⟨htr, ?_⟩, u, ⟨hus, ?_⟩, hcomp, rfl⟩
    · simp
    · simp [hkk]

/-- **Hash join of relations on their common attributes.** If `r` lists a relation over the
schema `S` and `s` a relation over the schema `S'`, then hash join with the key
`enc (t.restrict (S ∩ S'))`, for any map `enc` and any partitioning function `h`, computes the
natural join (set semantics: the output as a `Finset`, via `toFinset`). Needs `[Fintype A]`,
`[DecidableEq A]` and `[DecidableEq D]`. -/
theorem hashJoin_toFinset_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]
    {m : ℕ} {S S' : Finset A} (enc : Tuple A D → κ) (h : κ → Fin m) {r s : List (Tuple A D)}
    (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset) :
    (hashJoin (fun t => enc (t.restrict (S ∩ S'))) h r s).toFinset =
      join r.toFinset s.toFinset := by
  apply hashJoin_toFinset
  intro t ht u hu hcomp
  have hrr := Tuple.restrict_inter_eq_of_compatible (hr t (List.mem_toFinset.mpr ht))
    (hs u (List.mem_toFinset.mpr hu)) hcomp
  simp only [hrr]

end Cslib.Databases
