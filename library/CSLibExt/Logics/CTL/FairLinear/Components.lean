/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.CTL.FairLinear.Views
public import CSLibExt.Logics.CTL.FairModelChecking
import Mathlib.Tactic.Ring

/-!
# Fair paths by backward search

For until we restrict only the source of an edge: the endpoint need not satisfy the side
condition. For globally we restrict both ends, keeping the other vertices isolated. A
component must contain an edge even for an empty family of fairness sets. Each accepted
block contributes its vertices to a single multi-source search in the stored transpose.
-/

@[expose] public section

namespace Cslib.CTL.Fair.Linear

open Algorithms.Lean Algorithms.Lean.StronglyConnectedComponents BuchiKosarajuEmptiness

variable {V : Type} {k : ℕ} [DecidableEq V] [Hashable V]
variable (g : DirectedAdjacency V) (F : Fin k → V → Bool)

/-- Fair until given a table of fair states. Build forward and reverse rows and search
from the intersection of the target and fair tables. The extra two operations per vertex
pay for the second lookup and conjunction in the seed test. -/
def untilC (fair p q : V → Bool) : (V → Bool) × ℕ :=
  let h := masked g p (fun _ => true)
  let r := reverseC h
  let d := searchC r.1 (fun v => q v && fair v)
  (d.1, 8 + 8 * g.vertices.length + 4 * g.adjacencyEntryCount + r.2 +
    2 * g.vertices.length + d.2)

/-- With a correct fair-state table, `untilC` computes fair existential until from `p`
to `q` on a finite graph, with work at most 48 times the input volume. -/
theorem until_spec (fair p q : V → Bool)
    (hf : ∀ s, fair s = true ↔ HasFairRun g.toLTS (fun i => {v | F i v}) s) :
    (∀ s, (untilC g fair p q).1 s = true ↔
      ExistsUntil g.toLTS (fun i => {v | F i v}) {v | p v} {v | q v} s) ∧
    (untilC g fair p q).2 ≤ 48 * volume g := by
  let h := masked g p (fun _ => true)
  obtain ⟨hr, _, hv, hc⟩ := views_spec g p (fun _ => true)
  obtain ⟨hs, hd⟩ := search_spec h (fun v => q v && fair v)
  simp only [untilC, hr]
  constructor
  · intro s
    rw [hs, existsUntil_iff]
    constructor
    · rintro ⟨t, ht, reach⟩
      obtain ⟨ss, n, h0, rfl, run⟩ :=
        LTS.exists_finiteRun_of_canReach (DirectedAdjacency.reachable_iff_lts.mp reach)
      have step (i : ℕ) (hi : i < n) :=
        (edge_masked g p (fun _ => true)).mp (run i hi).choose_spec
      obtain ⟨hq, hf'⟩ := (Bool.and_eq_true _ _).mp ht
      exact ⟨ss, n, h0, fun i hi => ⟨(), (step i hi).1⟩, hq, (hf _).mp hf',
        fun i hi => (step i hi).2.1⟩
    · rintro ⟨ss, n, rfl, run, hq, hfair, side⟩
      have path : h.toLTS.FiniteRun ss n := fun i hi =>
        ⟨(), (edge_masked g p _).mpr ⟨(run i hi).choose_spec, side i hi, rfl⟩⟩
      exact ⟨ss n, (Bool.and_eq_true _ _).mpr ⟨hq, (hf _).mpr hfair⟩,
        DirectedAdjacency.reachable_iff_lts.mpr (LTS.finiteRun_canReach path)⟩
  · have hn : g.vertices.length ≤ volume g := by unfold volume; omega
    dsimp only [h] at hd
    omega

omit [Hashable V] in
private theorem cyclic_iff {bs : List (List V)} (part : IsSCCPartition g bs)
    {b : List V} (hb : b ∈ bs) :
    (blockCyclicBC g b).1 = true ↔ ∃ x ∈ b, ∃ y ∈ b, g.Edge x y := by
  rw [blockCyclicBC_fst, blockCyclicB_eq_true _ _ (part.blocksNodup b hb)]
  constructor
  · rintro (⟨x, hx, y, hy, hne⟩ | ⟨x, hx, loop⟩)
    · obtain ⟨hxy, hyx⟩ := (part.maximal b hb x hx y).mpr hy
      obtain ⟨z, e, hzy⟩ := (Relation.ReflTransGen.cases_head hxy).resolve_left hne
      exact ⟨x, hx, z, (part.maximal b hb x hx z).mp ⟨.single e, hzy.trans hyx⟩, e⟩
    · exact ⟨x, hx, x, hx, loop⟩
  · rintro ⟨x, hx, y, hy, e⟩
    by_cases h : x = y
    · subst y
      exact .inr ⟨x, hx, e⟩
    · exact .inl ⟨x, hx, y, hy, h⟩

private theorem induced_reach (p : V → Bool) {s t : V} (ht : p t = true) :
    (masked g p p).Reachable s t ↔
      ∃ hs : p s = true, (induced g.toLTS {v | p v}).CanReach ⟨s, hs⟩ ⟨t, ht⟩ := by
  rw [DirectedAdjacency.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨ht, ?_⟩
      rw [← LTS.reflTransGen_unlabelledTr_iff]
    | head e _ ih =>
      obtain ⟨hc, hct⟩ := ih
      obtain ⟨he, ha, _⟩ := (edge_masked g p p).mp e
      refine ⟨ha, ?_⟩
      rw [← LTS.reflTransGen_unlabelledTr_iff] at hct ⊢
      refine .head ?_ hct
      exact ⟨(), he⟩
  · rintro ⟨hs, h⟩
    rw [← LTS.reflTransGen_unlabelledTr_iff] at h
    exact Relation.ReflTransGen.lift (r := (induced g.toLTS {v | p v}).UnlabelledTr)
      (p := (masked g p p).Edge) Subtype.val
      (fun x y ⟨_, e⟩ => (edge_masked g p p).mpr ⟨e, x.property, y.property⟩) _ _ h

private theorem component_mem (p : V → Bool) {bs : List (List V)}
    (part : IsSCCPartition (masked g p p) bs) {b : List V} (hb : b ∈ bs)
    (c v : {v | p v = true}) (hc : c.val ∈ b) :
    v ∈ component (induced g.toLTS {v | p v}) c ↔ v.val ∈ b := by
  rw [← part.maximal b hb c.val hc v.val]
  constructor
  · rintro ⟨hcv, hvc⟩
    exact ⟨(induced_reach g p v.property).mpr ⟨c.property, hcv⟩,
      (induced_reach g p c.property).mpr ⟨v.property, hvc⟩⟩
  · rintro ⟨hcv, hvc⟩
    exact ⟨((induced_reach g p v.property).mp hcv).choose_spec,
      ((induced_reach g p c.property).mp hvc).choose_spec⟩

/-- Concatenate the blocks passing `blockCyclicBC` and meeting all `k` sets. The cost pays
for traversal and concatenation, insertion into the subsequent seed set, block length and
loop tests, and a full scan per index, even when a test stops early. -/
def selectC : List (List V) → List V × ℕ
  | [] => ([], 1)
  | b :: bs =>
    let rest := selectC bs
    let cyclic := blockCyclicBC g b
    let ok := cyclic.1 && (List.finRange k).all (fun i => b.any (F i))
    (if ok then b ++ rest.1 else rest.1,
      rest.2 + 8 + 8 * b.length + 4 * cyclic.2 + k * (4 + 4 * b.length))

omit [Hashable V] in
private theorem mem_select {bs : List (List V)} (part : IsSCCPartition g bs) (c : V) :
    c ∈ (selectC g F bs).1 ↔ ∃ b ∈ bs, c ∈ b ∧
      (∃ x ∈ b, ∃ y ∈ b, g.Edge x y) ∧ ∀ i, ∃ v ∈ b, F i v = true := by
  suffices ∀ xs ⊆ bs, c ∈ (selectC g F xs).1 ↔ ∃ b ∈ xs, c ∈ b ∧
      (∃ x ∈ b, ∃ y ∈ b, g.Edge x y) ∧ ∀ i, ∃ v ∈ b, F i v = true from
    this bs (List.Subset.refl _)
  intro xs
  induction xs with
  | nil => simp [selectC]
  | cons b xs ih =>
    intro sub
    have hb := sub List.mem_cons_self
    have ht := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    simp only [selectC, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    split <;> rename_i test <;>
      simp only [Bool.and_eq_true, cyclic_iff g part hb, List.all_eq_true, List.mem_finRange,
        forall_const, List.any_eq_true] at test <;>
      simp [ht, test]

private theorem reaches_select (p : V → Bool) {bs : List (List V)}
    (part : IsSCCPartition (masked g p p) bs) (s : V) :
    (∃ c, c ∈ (selectC (masked g p p) F bs).1 ∧ (masked g p p).Reachable s c) ↔
      ReachesAcceptingComponent g.toLTS (fun i => {v | F i v}) {v | p v} s := by
  simp only [mem_select _ F part]
  constructor
  · rintro ⟨c, ⟨b, hb, hc, ⟨x, hx, y, hy, e⟩, meets⟩, reach⟩
    obtain ⟨he, px, py⟩ := (edge_masked g p p).mp e
    have good (v : V) (hv : v ∈ b) : p v = true :=
      ((induced_reach g p px).mp ((part.maximal b hb x hx v).mpr hv).2).choose
    obtain ⟨ps, hsc⟩ := (induced_reach g p (good c hc)).mp reach
    have mem := component_mem g p part hb ⟨c, good c hc⟩
    refine ⟨ps, ⟨c, good c hc⟩, hsc, ⟨⟨x, px⟩, ⟨y, py⟩, (),
      (mem ⟨x, px⟩ hc).mpr hx, (mem ⟨y, py⟩ hc).mpr hy, he⟩, ?_⟩
    intro i
    obtain ⟨v, hv, hi⟩ := meets i
    exact ⟨⟨v, good v hv⟩, (mem ⟨v, good v hv⟩ hc).mpr hv, hi⟩
  · rintro ⟨ps, c, hsc, ⟨x, y, _, hx, hy, e⟩, meets⟩
    obtain ⟨b, hb, hc⟩ := List.mem_flatten.mp
      ((part.covers c.val).mpr ((masked g p p).vertices_complete _))
    have mem := component_mem g p part hb c
    refine ⟨c.val, ⟨b, hb, hc, ⟨x.val, (mem x hc).mp hx, y.val, (mem y hc).mp hy,
      (edge_masked g p p).mpr ⟨e, x.property, y.property⟩⟩, ?_⟩,
      (induced_reach g p c.property).mpr ⟨ps, hsc⟩⟩
    intro i
    obtain ⟨v, hv, hi⟩ := meets i
    exact ⟨v.val, (mem v hc).mp hv, hi⟩

omit [Hashable V] in
private theorem select_cost (bs : List (List V)) :
    (selectC g F bs).2 ≤ 1 + (12 + 4 * k) * bs.length + (8 + 4 * k) * bs.flatten.length +
      4 * (bs.flatten.map fun v => (g.adjacency v).length).sum := by
  induction bs with
  | nil => simp [selectC]
  | cons b bs ih =>
    simp only [selectC, List.length_cons, List.flatten_cons, List.length_append,
      List.map_append, List.sum_append]
    have hc := blockCyclicBC_cost_le g b
    ring_nf at ih ⊢
    omega

omit [Hashable V] in
private theorem select_bound {bs : List (List V)} (part : IsSCCPartition g bs) :
    (selectC g F bs).2 ≤ 32 * volume g * max 1 k := by
  have perm := (List.perm_ext_iff_of_nodup
    (List.nodup_flatten.mpr ⟨part.blocksNodup, part.pairwiseDisjoint⟩)
    g.vertices_nodup).mpr part.covers
  have hn : bs.length ≤ g.vertices.length := by
    rw [← perm.length_eq, List.length_flatten]
    have := List.length_le_sum_of_one_le (bs.map List.length) (by
      intro n h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      exact List.length_pos_iff.mpr (part.nonempty b hb))
    simpa only [List.length_map] using this
  have hc := select_cost g F bs
  rw [perm.length_eq, (perm.map fun v => (g.adjacency v).length).sum_eq] at hc
  have hb := Nat.mul_le_mul_left (12 + 4 * k) hn
  have h₁ := Nat.mul_le_mul_left (volume g) (Nat.le_max_left 1 k)
  have h₂ := Nat.mul_le_mul_left (volume g) (Nat.le_max_right 1 k)
  unfold volume DirectedAdjacency.adjacencyEntryCount at h₁ h₂ ⊢
  ring_nf at h₁ h₂ hb hc ⊢
  omega

/-- Materialize the graph restricted at both endpoints by `p` and its transpose. Split the
second DFS preorder into components and search the same transpose from the vertices of
cyclic components meeting every `F i`. The work includes both scans, all three DFS passes,
the split, the acceptance tests and seed and result table construction. -/
def globallyC (p : V → Bool) : (V → Bool) × ℕ :=
  let h := masked g p p
  let r := reverseC h
  let bs := blocksC h r.1
  let marked := selectC h F bs.1
  let seeds := Std.HashSet.ofList marked.1
  let d := searchC r.1 seeds.contains
  (d.1, 8 + 8 * g.vertices.length + 4 * g.adjacencyEntryCount + r.2 + bs.2 + marked.2 + d.2)

/-- On a finite graph with `k` fairness sets, `globallyC` computes fair existential globally
for the table `p` in at most `144 * volume g * max 1 k` units of work. -/
theorem globally_spec (p : V → Bool) :
    (∀ s, (globallyC g F p).1 s = true ↔
      ExistsGlobally g.toLTS (fun i => {v | F i v}) {v | p v} s) ∧
    (globallyC g F p).2 ≤ 144 * volume g * max 1 k := by
  let _ := Fintype.ofList g.vertices g.vertices_complete
  let h := masked g p p
  obtain ⟨hr, hv, ht, hc⟩ := views_spec g p p
  obtain ⟨he, hb⟩ := blocks_spec h
  have part := (kosarajuSCCs_correct h).1
  let marked := selectC h F (kosarajuSCCs h)
  have hm := select_bound h F part
  obtain ⟨hs, hd⟩ := search_spec h (Std.HashSet.ofList marked.1).contains
  dsimp only [h] at he
  simp only [globallyC, hr, he]
  constructor
  · intro s
    rw [hs, existsGlobally_iff_reachesAcceptingComponent]
    simp only [Std.HashSet.contains_ofList, List.contains_iff_mem]
    exact reaches_select g F p part s
  · have hm' := hm.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hv))
    have hk := Nat.mul_le_mul_left (volume g) (Nat.le_max_left 1 k)
    dsimp only [marked, h] at hd hb hm'
    rw [Nat.mul_assoc] at hm' ⊢
    omega

end Cslib.CTL.Fair.Linear
