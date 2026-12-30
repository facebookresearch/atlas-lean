/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Poset.JumpNumber
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Dedup

/-!
# Downward-closed prefix and endpoint table

Only extend a prefix by a fresh element all of whose strict predecessors in the input
have already appeared. For each completed set *and last element*, retain one cheapest
order. Two prefixes ending at different elements must not compete for a single entry.
-/

public section

namespace Cslib.Algorithms.Lean.PosetJumps

open Finset FinPoset.JumpNumber

variable {P : Type*} [PartialOrder P] [DecidableEq P] [DecidableLE P] [DecidableLT P]

/-- **Admissible prefix of a linear extension.** The list enumerates a subset of the
supplied elements without repetition and without reversing a precedence. All predecessors
in the input of any listed element are already present in the list.

Source: Cavalcante et al., [§1, p. 3](https://arxiv.org/pdf/2209.01270v1#page=3), for
linear extensions in the jump problem; the prefix invariant is proved here. -/
@[expose] def Prefix (xs l : List P) := l.Nodup ∧ l ⊆ xs ∧ l.Pairwise (fun a b => ¬ b < a) ∧
  ∀ b ∈ l, ∀ a ∈ xs, a < b → a ∈ l

omit [DecidableEq P] [DecidableLE P] [DecidableLT P] in
private theorem snoc {xs l : List P} {x} : Prefix xs (l ++ [x]) ↔ Prefix xs l ∧ x ∈ xs ∧ x ∉ l ∧
    ∀ a ∈ xs, a < x → a ∈ l := by
  constructor
  · rintro ⟨nd,sub,ord,closed⟩
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp (List.nodup_append_comm.mp nd)
    obtain ⟨pw,_,cross⟩ := List.pairwise_append.mp ord
    refine ⟨⟨distinct,fun a m => sub (List.mem_append_left _ m),pw,?_⟩,sub (by simp),fresh,?_⟩
    · intro b mb a ma lt; have mem := closed b (List.mem_append_left _ mb) a ma lt
      rcases List.mem_append.mp mem with m | m
      · exact m
      · obtain rfl := List.mem_singleton.mp m; exact (cross b mb a (by simp) lt).elim
    · intro a ma lt; rcases List.mem_append.mp (closed x (by simp) a ma lt) with m | m
      · exact m
      · obtain rfl := List.mem_singleton.mp m; exact (lt_irrefl _ lt).elim
  · rintro ⟨⟨nd,sub,pw,closed⟩,mx,new,ready⟩
    refine ⟨List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨new,nd⟩),?_,List.pairwise_append.mpr
      ⟨pw,by simp,?_⟩,?_⟩
    · intro a m; rcases List.mem_append.mp m with old | m
      · exact sub old
      · obtain rfl := List.mem_singleton.mp m; exact mx
    · intro a ma b mb bad; obtain rfl := List.mem_singleton.mp mb; exact new (closed a ma _ mx bad)
    · intro b mb a ma lt; rcases List.mem_append.mp mb with old | m
      · exact List.mem_append_left _ (closed b old a ma lt)
      · obtain rfl := List.mem_singleton.mp m; exact List.mem_append_left _ (ready _ ma lt)

private abbrev Key (P : Type*) := Finset P × Option P
private abbrev Row (P : Type*) := Key P × ℕ × List P
private def extend (xs : List P) (r : Row P) :=
  ((xs.filter fun x => decide (x ∉ r.1.1 ∧ ∀ a ∈ xs, a < x → a ∈ r.1.1)).map fun x =>
    ((insert x r.1.1,some x),r.2.1 + (r.1.2.map (fun a => penalty a x)).getD 0,
      r.2.2 ++ [x]) : List (Row P))
private def bucket (rs : List (Row P)) (q : Key P) := rs.filter fun r => decide (r.1 = q)
private def winner (rs : List (Row P)) (q : Key P) :=
  ((bucket rs q).minOn? fun r => r.2.1).getD (q,0,[])
private def compact (rs : List (Row P)) := (rs.map Prod.fst).dedup.map (winner rs)

omit [PartialOrder P] [DecidableLE P] [DecidableLT P] in
private theorem wins (rs : List (Row P)) (q : Key P) (m : q ∈ rs.map Prod.fst) :
    winner rs q ∈ rs ∧ (winner rs q).1 = q ∧ ∀ r ∈ rs, r.1 = q → (winner rs q).2.1 ≤ r.2.1 := by
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp m
  have ne := List.ne_nil_of_mem
    (show a ∈ bucket rs q from List.mem_filter.mpr ⟨ha,decide_eq_true eq⟩)
  rw [winner,List.minOn?_eq_some_minOn ne]; simp only [Option.getD_some]
  have mem := List.mem_filter.mp
    (List.minOn_mem (xs := bucket rs q) (h := ne) (f := fun r => r.2.1))
  exact ⟨mem.1,of_decide_eq_true mem.2,fun r hr e =>
    List.apply_minOn_le_of_mem (f := fun r => r.2.1)
    (show r ∈ bucket rs q from List.mem_filter.mpr ⟨hr,decide_eq_true e⟩)⟩

/-- **Reachable prefix states by length.** A row stores a lower set in the order induced on
the supplied elements, its endpoint, the jump count and an attaining prefix. It need not
be a lower set of the ambient poset. Start with the empty ideal and
no endpoint. Generate only ready elements, merging equal keys before the next extension.

Source: proved here for the classical linear problem defined in Cavalcante et al.,
[§1](https://arxiv.org/pdf/2209.01270v1#page=3), not their arboreal extension problem. -/
def layer (xs : List P) : ℕ → List ((Finset P × Option P) × ℕ × List P)
  | 0 => [((∅,none),0,[])]
  | k+1 => compact ((layer xs k).flatMap (extend xs))

private def Valid (xs : List P) (k : ℕ) (r : Row P) := Prefix xs r.2.2 ∧ r.2.2.length = k ∧
  r.1 = (r.2.2.toFinset,r.2.2.getLast?) ∧ r.2.1 = jumps r.2.2

private theorem valid (xs : List P) (k) : ∀ r ∈ layer xs k, Valid xs k r := by
  induction k with
  | zero => intro r m; obtain rfl := List.mem_singleton.mp m; exact ⟨by simp [Prefix],rfl,rfl,rfl⟩
  | succ k ih =>
    intro r m; have old : r ∈ (layer xs k).flatMap (extend xs) := by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m; exact (wins _ q (List.mem_dedup.mp hq)).1
    obtain ⟨z,hz,step⟩ := List.mem_flatMap.mp old; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp step
    obtain ⟨inside,allowed⟩ := List.mem_filter.mp hx
    obtain ⟨new,ready⟩ := of_decide_eq_true allowed
    obtain ⟨ok,len,key,cost⟩ := ih z hz; rw [key] at new ready
    refine ⟨snoc.mpr ⟨ok,inside,fun h => new (List.mem_toFinset.mpr h),fun a m lt =>
      List.mem_toFinset.mp (ready a m lt)⟩,by simp [len],?_,?_⟩
    · simp [key]
    · simp [jumps_snoc,key,cost]

private theorem covers (xs l : List P) (ok : Prefix xs l) : ∃ r ∈ layer xs l.length,
    r.1 = (l.toFinset,l.getLast?) ∧ r.2.1 ≤ jumps l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨_,.head _,rfl,le_rfl⟩
  | append_singleton l x ih =>
    obtain ⟨pre,mx,fresh,ready⟩ := snoc.mp ok; obtain ⟨z,mem,key,cheap⟩ := ih pre
    let a : Row P := ((insert x z.1.1,some x),z.2.1 + (z.1.2.map (fun t => penalty t x)).getD 0,
      z.2.2 ++ [x])
    let rs := (layer xs l.length).flatMap (extend xs)
    have inRows : a ∈ rs := List.mem_flatMap.mpr ⟨z,mem,List.mem_map.mpr ⟨x,List.mem_filter.mpr
      ⟨mx,decide_eq_true (by simpa [key,fresh] using ready)⟩,rfl⟩⟩
    have present := List.mem_map_of_mem (f := Prod.fst) inRows
    obtain ⟨_,same,better⟩ := wins rs a.1 present
    have out : winner rs a.1 ∈ compact rs := List.mem_map.mpr ⟨_,List.mem_dedup.mpr present,rfl⟩
    refine ⟨_,by simpa [layer,rs] using out,?_,?_⟩
    · rw [same]; simp [a,key]
    · apply (better _ inRows rfl).trans; simpa [a,key,jumps_snoc] using
        Nat.add_le_add_right cheap ((l.getLast?.map (fun t => penalty t x)).getD 0)

/-- **One best witness for each feasible ideal and last element.** Every retained
row has the stated length, key and actual jump count. Every admissible prefix of that
length has a row ending at the same element on the same ideal with no more jumps.
There is at most one row per key.

Source: the endpoint-indexed table is proved here for the linear objective in
Cavalcante et al., [§1, p. 3](https://arxiv.org/pdf/2209.01270v1#page=3). -/
theorem layer_spec (xs : List P) (k) : ((layer xs k).map Prod.fst).Nodup ∧
    (∀ r ∈ layer xs k, Prefix xs r.2.2 ∧ r.2.2.length = k ∧
      r.1 = (r.2.2.toFinset,r.2.2.getLast?) ∧ r.2.1 = jumps r.2.2) ∧
    ∀ l, Prefix xs l → l.length = k → ∃ r ∈ layer xs k,
      r.1 = (l.toFinset,l.getLast?) ∧ r.2.1 ≤ jumps l := by
  refine ⟨?_,valid xs k,fun l h len => len ▸ covers xs l h⟩; cases k with
  | zero => simp [layer]
  | succ k =>
    let rs := (layer xs k).flatMap (extend xs)
    change ((compact rs).map Prod.fst).Nodup
    have eq : (compact rs).map Prod.fst = (rs.map Prod.fst).dedup := by
      rw [compact,List.map_map,List.map_congr_left (g := id) (by
        intro q m; exact (wins rs q (List.mem_dedup.mp m)).2.1),List.map_id]
    rw [eq]; exact List.nodup_dedup _

end Cslib.Algorithms.Lean.PosetJumps
