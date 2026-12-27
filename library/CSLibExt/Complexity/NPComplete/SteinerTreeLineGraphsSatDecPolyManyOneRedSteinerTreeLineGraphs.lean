/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Combinatorics.SimpleGraph.LineGraph
public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.Perm.Subperm
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to Steiner tree on line graphs

The theorem `satDec_polyManyOneRed_steinerTreeLineGraphs` gives a polynomial-time reduction
from SAT through vertex cover to Steiner tree with unit weights on line graphs. The
construction uses indexed root edges and preserves feasibility in both directions. The
constructed instances have positive budgets and nonempty vertex sets, as required by
`WellFormed` and `steinerTreeLineGraphsDec`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeLineGraphs

open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- Well-formedness of an instance: the parent's (simple weighted edge list, terminals listed
once and below `n`), every edge weight is 1, the graph is a line graph, `K` is positive, and the
graph has a vertex. -/
def WellFormed (i : SteinerTreeInstance) : Prop :=
  SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    MetaMathlibExt.SimpleGraph.IsLineGraph (SteinerTree.Graph i i.2.1) ∧ 0 < i.2.2.2 ∧
      0 < i.1

open Classical in
/-- STEINER TREE IN GRAPHS (unit weights) for line graphs as a decision problem over bitstrings. -/
noncomputable def steinerTreeLineGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ SteinerTreeFeasible i)
  | none => false

private abbrev RootEdge := ℕ × ℕ

private def meets (e f : RootEdge) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

private instance instDecidableMeets (e f : RootEdge) : Decidable (meets e f) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private def lineEdges (es : List RootEdge) : List (ℕ × ℕ × ℕ) :=
  (List.range es.length).flatMap fun a =>
    ((List.range es.length).filter fun b =>
      decide (a < b ∧ meets (es.getD a (0, 0)) (es.getD b (0, 0)))).map fun b => (a, b, 1)

private theorem mem_lineEdges (es : List RootEdge) (a b w : ℕ) :
    (a, b, w) ∈ lineEdges es ↔
      a < b ∧ b < es.length ∧ w = 1 ∧ meets (es.getD a (0, 0)) (es.getD b (0, 0)) := by
  simp only [lineEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij, hm⟩, rfl, rfl, rfl⟩
    exact ⟨hij, hj, rfl, hm⟩
  · rintro ⟨hab, hb, rfl, hm⟩
    exact ⟨a, hab.trans hb, b, ⟨hb, hab, hm⟩, rfl, rfl, rfl⟩

private theorem nodup_lineEdges (es : List RootEdge) : (lineEdges es).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    exact (List.nodup_range.filter _).map (fun _ _ h => (Prod.mk.inj h).2 |> Prod.mk.inj |>.1)
  · apply List.nodup_range.imp
    intro a b hab e ha hf
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, -, hef⟩ := List.mem_map.mp hf
    exact hab (congrArg Prod.fst hef).symm

private abbrev lineInstance (es : List RootEdge) (rs : List ℕ) (k : ℕ) : SteinerTreeInstance :=
  (es.length, lineEdges es, rs, k)

private theorem lineInstance_adj (es : List RootEdge) (rs : List ℕ) (k : ℕ)
    (a b : Fin es.length) :
    (SteinerTree.Graph (lineInstance es rs k) (lineEdges es)).Adj a b ↔
      a ≠ b ∧ meets es[a] es[b] := by
  simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, List.mem_map]
  have hd (i : Fin es.length) : es.getD i (0, 0) = es[i] := by
    simp [List.getD]
  constructor
  · rintro ⟨hne, h | h⟩
    · obtain ⟨⟨u, v, w⟩, he, hp⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨hne, by simpa only [hd] using (mem_lineEdges es a b w).mp he |>.2.2.2⟩
    · obtain ⟨⟨u, v, w⟩, he, hp⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have hm := (mem_lineEdges es b a w).mp he |>.2.2.2
      simp only [hd, meets] at hm ⊢
      exact ⟨hne, by tauto⟩
  · rintro ⟨hne, hm⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact Or.inl ⟨(a, b, 1), (mem_lineEdges es a b 1).mpr
        ⟨hlt, b.isLt, rfl, by simpa only [hd] using hm⟩, rfl⟩
    · apply Or.inr
      refine ⟨(b, a, 1), (mem_lineEdges es b a 1).mpr ⟨hlt, a.isLt, rfl, ?_⟩, rfl⟩
      simp only [hd, meets] at hm ⊢
      tauto

private theorem lineInstance_isLineGraph (es : List RootEdge) (rs : List ℕ) (k N : ℕ)
    (hn : es.Nodup) (hv : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < N) :
    MetaMathlibExt.SimpleGraph.IsLineGraph
      (SteinerTree.Graph (lineInstance es rs k) (lineEdges es)) := by
  let a (i : Fin es.length) : Fin N :=
    ⟨es[i].1, (hv _ (List.getElem_mem i.isLt)).1.trans (hv _ (List.getElem_mem i.isLt)).2⟩
  let b (i : Fin es.length) : Fin N := ⟨es[i].2, (hv _ (List.getElem_mem i.isLt)).2⟩
  have hab (i : Fin es.length) : a i ≠ b i := by
    intro h
    have := congrArg Fin.val h
    exact (hv _ (List.getElem_mem i.isLt)).1.ne this
  let d (i : Fin es.length) := s(a i, b i)
  let H : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (Set.range d)
  have hd (i : Fin es.length) : d i ∈ H.edgeSet :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨i, rfl⟩, hab i⟩
  let f (i : Fin es.length) : H.edgeSet := ⟨d i, hd i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have he : d i = d j := congrArg Subtype.val hij
      rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Fin.ext (hn.getElem_inj_iff.mp
          (Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)))
      · have h₁ := hv _ (List.getElem_mem i.isLt)
        have h₂ := hv _ (List.getElem_mem j.isLt)
        have h₃ := congrArg Fin.val ha
        have h₄ := congrArg Fin.val hb
        dsimp [a, b] at h₃ h₄
        omega
    · rintro ⟨e, he⟩
      change e ∈ (SimpleGraph.fromEdgeSet (Set.range d)).edgeSet at he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he
      obtain ⟨i, hi⟩ := he.1
      exact ⟨i, Subtype.ext hi⟩
  refine ⟨N, H, ⟨{ toEquiv := Equiv.ofBijective f hf, map_rel_iff' := ?_ }⟩⟩
  intro i j
  change H.lineGraph.Adj (f i) (f j) ↔ _
  rw [SimpleGraph.lineGraph_adj_iff_exists, lineInstance_adj, hf.1.ne_iff]
  apply and_congr Iff.rfl
  change (∃ v, v ∈ s(a i, b i) ∧ v ∈ s(a j, b j)) ↔ _
  simp only [Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]
  simp only [meets, Fin.ext_iff, a, b]
  tauto

private theorem lineInstance_wellFormed (es : List RootEdge) (rs : List ℕ) (k N : ℕ)
    (hn : es.Nodup) (hv : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < N)
    (hr : rs.Nodup) (hb : ∀ r ∈ rs, r < es.length) (hk : 0 < k) (he : 0 < es.length) :
    WellFormed (lineInstance es rs k) := by
  refine ⟨⟨nodup_lineEdges es, ?_, ?_, hr, hb⟩, ?_,
    lineInstance_isLineGraph es rs k N hn hv, hk, he⟩
  · rintro ⟨a, b, w⟩ h
    obtain ⟨hab, hb, rfl, -⟩ := (mem_lineEdges es a b w).mp h
    exact ⟨hab.trans hb, hb, hab.ne, Nat.zero_lt_succ 0⟩
  · rintro ⟨a, b, w⟩ h₁ ⟨c, d, z⟩ h₂ h
    obtain ⟨hab, -, rfl, -⟩ := (mem_lineEdges es a b w).mp h₁
    obtain ⟨hcd, -, rfl, -⟩ := (mem_lineEdges es c d z).mp h₂
    simp only at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · omega
  · rintro ⟨a, b, w⟩ h
    exact (mem_lineEdges es a b w).mp h |>.2.2.1

private theorem endpoint_card_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (p : V → RootEdge) (hne : ∀ i, (p i).1 ≠ (p i).2)
    (hshare : ∀ i j, G.Adj i j → meets (p i) (p j)) :
    (Finset.univ.biUnion fun i => {(p i).1, (p i).2}).card ≤ Fintype.card V + 1 := by
  classical
  let A := Finset.univ.biUnion fun i => {(p i).1, (p i).2}
  let l (i : V) : A := ⟨(p i).1, by simp only [A, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; exact ⟨i, Or.inl rfl⟩⟩
  let r (i : V) : A := ⟨(p i).2, by simp only [A, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; exact ⟨i, Or.inr rfl⟩⟩
  let d (i : V) := s(l i, r i)
  let H : SimpleGraph A := SimpleGraph.fromEdgeSet (Set.range d)
  have edge (i : V) : H.Adj (l i) (r i) :=
    (SimpleGraph.fromEdgeSet_adj _).mpr
      ⟨⟨i, rfl⟩, fun h => hne i (congrArg Subtype.val h)⟩
  have step (i j : V) (h : G.Adj i j) : H.Reachable (l i) (l j) := by
    rcases hshare i j h with h | h | h | h
    · exact (Subtype.ext h : l i = l j) ▸ SimpleGraph.Reachable.rfl
    · exact (Subtype.ext h : l i = r j) ▸ (edge j).symm.reachable
    · exact (Subtype.ext h : r i = l j) ▸ (edge i).reachable
    · exact (edge i).reachable.trans
        ((Subtype.ext h : r i = r j) ▸ (edge j).symm.reachable)
  have path (i j : V) : H.Reachable (l i) (l j) := by
    obtain ⟨w⟩ := hG.preconnected i j
    induction w with
    | nil => exact .rfl
    | @cons u v w h q ih => exact (step u v h).trans ih
  have near (x : A) : ∃ i, H.Reachable x (l i) := by
    have hx := x.property
    simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    obtain ⟨i, hi | hi⟩ := hx
    · exact ⟨i, (Subtype.ext hi : x = l i) ▸ SimpleGraph.Reachable.rfl⟩
    · exact ⟨i, (Subtype.ext hi : x = r i) ▸ (edge i).symm.reachable⟩
  have connected : H.Connected := by
    refine { preconnected := ?_, nonempty := ?_ }
    · intro x y
      obtain ⟨i, hi⟩ := near x
      obtain ⟨j, hj⟩ := near y
      exact hi.trans ((path i j).trans hj.symm)
    · obtain ⟨i⟩ := hG.nonempty
      exact ⟨l i⟩
  let f (i : V) : H.edgeSet := ⟨d i, edge i⟩
  have surj : Function.Surjective f := by
    rintro ⟨e, he⟩
    rw [show H = SimpleGraph.fromEdgeSet (Set.range d) from rfl,
      SimpleGraph.edgeSet_fromEdgeSet] at he
    obtain ⟨i, hi⟩ := he.1
    exact ⟨i, Subtype.ext hi⟩
  have hs := Nat.card_le_card_of_surjective f surj
  have hc := connected.card_vert_le_card_edgeSet_add_one
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    hc.trans (Nat.add_le_add_right hs 1)

private theorem component_card_le (i : SteinerTreeInstance) (T : List (ℕ × ℕ × ℕ))
    (C : (SteinerTree.Graph i T).ConnectedComponent) : Nat.card C ≤ T.length + 1 := by
  classical
  let E := (T.map fun e => s(e.1, e.2.1)).toFinset
  let label (x : C) : ℕ := x.val.val
  have hl : Function.Injective label := fun _ _ h => Subtype.ext (Fin.ext h)
  have he (e : C.toSimpleGraph.edgeSet) : e.val.map label ∈ E := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with
    | _ a b =>
      change (SteinerTree.Graph i T).Adj a.val b.val at he
      rcases he.2 with hab | hba
      · obtain ⟨q, hq, heq⟩ := List.mem_map.mp hab
        apply List.mem_toFinset.mpr
        refine List.mem_map.mpr ⟨q, hq, ?_⟩
        obtain ⟨ha, hb⟩ := Prod.mk.inj heq
        change s(q.1, q.2.1) = s(a.val.val, b.val.val)
        rw [ha, hb]
      · obtain ⟨q, hq, heq⟩ := List.mem_map.mp hba
        apply List.mem_toFinset.mpr
        refine List.mem_map.mpr ⟨q, hq, ?_⟩
        obtain ⟨ha, hb⟩ := Prod.mk.inj heq
        change s(q.1, q.2.1) = s(a.val.val, b.val.val)
        rw [ha, hb, Sym2.eq_swap]
  let f (e : C.toSimpleGraph.edgeSet) : E := ⟨e.val.map label, he e⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (Sym2.map.injective hl (congrArg Subtype.val h))
  have hs := Nat.card_le_card_of_injective f hf
  have hE : Nat.card E ≤ T.length := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, List.length_map] using
      (T.map fun e => s(e.1, e.2.1)).toFinset_card_le
  exact C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one.trans
    (Nat.add_le_add_right (hs.trans hE) 1)

private def rootEdges (n : ℕ) (es : List RootEdge) : List RootEdge :=
  (List.range (n + 2)).map (fun u => (0, u + 1)) ++
    (List.range es.length).map (fun j => (n + 3 + j, n + 3 + es.length + j)) ++
    es.zipIdx.map (fun e => (e.1.1 + 3, n + 3 + e.2)) ++
    es.zipIdx.map (fun e => (e.1.2 + 3, n + 3 + e.2))

private def terminals (n : ℕ) (es : List RootEdge) : List ℕ :=
  [0, 1] ++ (List.range es.length).map (n + 2 + ·)

private abbrev gadget (n k : ℕ) (es : List RootEdge) : SteinerTreeInstance :=
  lineInstance (rootEdges n es) (terminals n es) (2 * es.length + k + 1)

private theorem length_rootEdges (n : ℕ) (es : List RootEdge) :
    (rootEdges n es).length = n + 2 + 3 * es.length := by
  simp [rootEdges]
  omega

private theorem rootEdges_valid {n : ℕ} {es : List RootEdge}
    (hv : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    ∀ e ∈ rootEdges n es, e.1 < e.2 ∧ e.2 < n + 3 + 2 * es.length := by
  intro e he
  simp only [rootEdges, List.mem_append, List.mem_map, List.mem_range] at he
  rcases he with ((⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨⟨q, j⟩, hq, rfl⟩) |
      ⟨⟨q, j⟩, hq, rfl⟩
  · dsimp only
    omega
  · dsimp only
    omega
  · obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hq)
    dsimp only at he
    have h := hv q (he ▸ (List.getElem_mem hj : es[j] ∈ es))
    dsimp only at h ⊢
    omega
  · obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hq)
    dsimp only at he
    have h := hv q (he ▸ (List.getElem_mem hj : es[j] ∈ es))
    dsimp only at h ⊢
    omega

private theorem rootEdges_nodup {n : ℕ} {es : List RootEdge}
    (hv : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : (rootEdges n es).Nodup := by
  let R := (List.range (n + 2)).map fun u => (0, u + 1)
  let D := (List.range es.length).map fun j => (n + 3 + j, n + 3 + es.length + j)
  let L := es.zipIdx.map fun e => (e.1.1 + 3, n + 3 + e.2)
  let U := es.zipIdx.map fun e => (e.1.2 + 3, n + 3 + e.2)
  have nr : R.Nodup := List.nodup_range.map (fun _ _ h => by
    have := congrArg Prod.snd h
    omega)
  have nd : D.Nodup := List.nodup_range.map (fun _ _ h => by
    have := congrArg Prod.fst h
    omega)
  have ni (f : RootEdge → ℕ) :
      (es.zipIdx.map fun e => (f e.1, n + 3 + e.2)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij he
    have h := congrArg Prod.snd he
    simp only [List.getElem_map, List.getElem_zipIdx] at h
    omega
  have rb {e : RootEdge} (h : e ∈ R) : e.1 = 0 ∧ e.2 < n + 3 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hu
    exact ⟨rfl, by dsimp; omega⟩
  have db {e : RootEdge} (h : e ∈ D) : n + 3 ≤ e.1 := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
    dsimp
    omega
  have ib (f : RootEdge → ℕ) (hf : ∀ e ∈ es, f e < n) {e : RootEdge}
      (h : e ∈ es.zipIdx.map fun q => (f q.1 + 3, n + 3 + q.2)) :
      3 ≤ e.1 ∧ e.1 < n + 3 ∧ n + 3 ≤ e.2 := by
    obtain ⟨⟨q, j⟩, hq, rfl⟩ := List.mem_map.mp h
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hq)
    dsimp only at he
    have h := hf q (he ▸ (List.getElem_mem hj : es[j] ∈ es))
    dsimp only
    omega
  have lb {e} (h : e ∈ L) := ib Prod.fst (fun e h => (hv e h).1.trans (hv e h).2) h
  have ub {e} (h : e ∈ U) := ib Prod.snd (fun e h => (hv e h).2) h
  have rd : List.Disjoint R D := by
    intro e hr hd
    have := rb hr
    have := db hd
    omega
  have rl : List.Disjoint R L := by
    intro e hr hl
    have := rb hr
    have := lb hl
    omega
  have ru : List.Disjoint R U := by
    intro e hr hu
    have := rb hr
    have := ub hu
    omega
  have dl : List.Disjoint D L := by
    intro e hd hl
    have := db hd
    have := lb hl
    omega
  have du : List.Disjoint D U := by
    intro e hd hu
    have := db hd
    have := ub hu
    omega
  have lu : List.Disjoint L U := by
    intro e hl hu
    obtain ⟨⟨q, j⟩, hq, rfl⟩ := List.mem_map.mp hl
    obtain ⟨⟨r, l⟩, hr, he⟩ := List.mem_map.mp hu
    have hjl : j = l := by have := congrArg Prod.snd he; dsimp at this; omega
    subst l
    have hqr : q = r := by
      have h₁ := List.mem_zipIdx_iff_getElem?.mp hq
      have h₂ := List.mem_zipIdx_iff_getElem?.mp hr
      exact Option.some.inj (h₁.symm.trans h₂)
    subst r
    have h := congrArg Prod.fst he
    obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hq)
    dsimp only at hget
    have := hv q (hget ▸ (List.getElem_mem hj : es[j] ∈ es))
    dsimp at h
    omega
  change ((R ++ D) ++ L ++ U).Nodup
  have cross {X Y : List RootEdge} (h : X.Disjoint Y) :
      ∀ a ∈ X, ∀ b ∈ Y, a ≠ b := by
    intro a ha b hb hab
    subst b
    exact h ha hb
  exact List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨nr, nd, cross rd⟩, ni (fun e => e.1 + 3),
      cross (List.disjoint_append_left.mpr ⟨rl, dl⟩)⟩,
    ni (fun e => e.2 + 3), cross (List.disjoint_append_left.mpr
      ⟨List.disjoint_append_left.mpr ⟨ru, du⟩, lu⟩)⟩

private theorem gadget_wellFormed {n : ℕ} {es : List RootEdge} (k : ℕ)
    (hv : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (gadget n k es) := by
  apply lineInstance_wellFormed _ _ _ (n + 3 + 2 * es.length)
    (rootEdges_nodup hv) (rootEdges_valid hv)
  · simp only [terminals, List.nodup_append]
    refine ⟨by decide, List.nodup_range.map (fun _ _ h => by omega), ?_⟩
    intro x hx y hy hxy
    subst y
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · intro r hr
    rw [length_rootEdges]
    simp only [terminals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hr
    rcases hr with (rfl | rfl) | ⟨j, hj, rfl⟩ <;> omega
  · omega
  · rw [length_rootEdges]
    omega

private theorem root_spoke (n : ℕ) (es : List RootEdge) (u : ℕ) (hu : u < n + 2) :
    (rootEdges n es)[u]'(by rw [length_rootEdges]; omega) = (0, u + 1) := by
  simp [rootEdges, hu]

private theorem root_terminal (n : ℕ) (es : List RootEdge) (j : ℕ) (hj : j < es.length) :
    (rootEdges n es)[n + 2 + j]'(by rw [length_rootEdges]; omega) =
      (n + 3 + j, n + 3 + es.length + j) := by
  simp [rootEdges, hj]

private theorem root_left (n : ℕ) (es : List RootEdge) (j : ℕ) (hj : j < es.length) :
    (rootEdges n es)[n + 2 + es.length + j]'(by rw [length_rootEdges]; omega) =
      (es[j].1 + 3, n + 3 + j) := by
  have h₀ : ¬ n + 2 + es.length + j < n + 2 := by omega
  have h₁ : n + 2 + es.length + j - (n + 2) = es.length + j := by omega
  simp [rootEdges, List.getElem_append, h₀, h₁, hj]

private theorem root_right (n : ℕ) (es : List RootEdge) (j : ℕ) (hj : j < es.length) :
    (rootEdges n es)[n + 2 + es.length + es.length + j]'(by rw [length_rootEdges]; omega) =
      (es[j].2 + 3, n + 3 + j) := by
  have h₀ : ¬ n + 2 + es.length + es.length + j < n + 2 := by omega
  have h₁ : n + 2 + es.length + es.length + j - (n + 2) =
      es.length + es.length + j := by omega
  have h₂ : es.length + es.length + j - es.length = es.length + j := by omega
  have h₃ : ¬ es.length + es.length + j < es.length := by omega
  simp [rootEdges, List.getElem_append, h₀, h₁, h₂, h₃]

private theorem feasible_of_edgeList (es : List RootEdge) (rs : List ℕ) (k : ℕ)
    (X : List (ℕ × ℕ × ℕ)) (hx : X ⊆ lineEdges es) (hk : X.length ≤ k)
    (hr : ∀ r ∈ rs, r < es.length)
    (hc : ∀ a ∈ rs, ∀ ha : a < es.length, ∀ b ∈ rs, ∀ hb : b < es.length,
      (SteinerTree.Graph (lineInstance es rs k) X).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    SteinerTreeFeasible (lineInstance es rs k) := by
  let T := (lineEdges es).filter fun e => decide (e ∈ X)
  have hT : T.Sublist (lineEdges es) := List.filter_sublist
  have hn : T.Nodup := (nodup_lineEdges es).filter _
  have hlen : T.length ≤ X.length := (hn.subperm (by
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2)).length_le
  have hw : (T.map fun e => e.2.2).sum = T.length := by
    have he : T.map (fun e => e.2.2) = T.map (fun _ => 1) := by
      apply List.map_congr_left
      rintro ⟨a, b, w⟩ he
      exact (mem_lineEdges es a b w).mp (hT.subset he) |>.2.2.1
    rw [he]
    simp
  have mono : SteinerTree.Graph (lineInstance es rs k) X ≤
      SteinerTree.Graph (lineInstance es rs k) T := by
    intro a b h
    refine ⟨h.1, ?_⟩
    rcases h.2 with h | h
    · obtain ⟨e, he, hpair⟩ := List.mem_map.mp h
      exact Or.inl (List.mem_map.mpr ⟨e, List.mem_filter.mpr
        ⟨hx he, decide_eq_true he⟩, hpair⟩)
    · obtain ⟨e, he, hpair⟩ := List.mem_map.mp h
      exact Or.inr (List.mem_map.mpr ⟨e, List.mem_filter.mpr
        ⟨hx he, decide_eq_true he⟩, hpair⟩)
  refine ⟨T, hT, hw ▸ hlen.trans hk, hr, ?_⟩
  intro a ha ha' b hb hb'
  exact (hc a ha ha' b hb hb').map (SimpleGraph.Hom.ofLE mono)

private theorem terminal_neighbor {n : ℕ} {es : List RootEdge}
    (hv : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (j : ℕ) (hj : j < es.length)
    (i : Fin (rootEdges n es).length) (hne : i.val ≠ n + 2 + j)
    (hm : meets (n + 3 + j, n + 3 + es.length + j) (rootEdges n es)[i]) :
    (rootEdges n es)[i].1 = es[j].1 + 3 ∨ (rootEdges n es)[i].1 = es[j].2 + 3 := by
  have hi := List.getElem_mem i.isLt
  change (rootEdges n es)[i] ∈ rootEdges n es at hi
  simp only [rootEdges, List.mem_append, List.mem_map, List.mem_range] at hi
  rcases hi with ((⟨u, hu, he⟩ | ⟨l, hl, he⟩) | ⟨⟨q, l⟩, hq, he⟩) |
      ⟨⟨q, l⟩, hq, he⟩
  · change _ = (rootEdges n es)[i] at he
    rw [← he] at hm
    simp only [meets] at hm
    omega
  · change _ = (rootEdges n es)[i] at he
    rw [← he] at hm
    simp only [meets] at hm
    have hlj : l = j := by omega
    subst l
    have eq : (rootEdges n es)[i] =
        (rootEdges n es)[n + 2 + j]'(by rw [length_rootEdges]; omega) :=
      he.symm.trans (root_terminal n es j hj).symm
    exact (hne ((rootEdges_nodup hv).getElem_inj_iff.mp eq)).elim
  · obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hq)
    dsimp only at hget
    have hb := hv q (hget ▸ (List.getElem_mem hl : es[l] ∈ es))
    change _ = (rootEdges n es)[i] at he
    rw [← he] at hm ⊢
    simp only [meets] at hm
    have hlj : l = j := by omega
    subst l
    exact Or.inl (congrArg (fun e : RootEdge => e.1 + 3) hget.symm)
  · obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hq)
    dsimp only at hget
    have hb := hv q (hget ▸ (List.getElem_mem hl : es[l] ∈ es))
    change _ = (rootEdges n es)[i] at he
    rw [← he] at hm ⊢
    simp only [meets] at hm
    have hlj : l = j := by omega
    subst l
    exact Or.inr (congrArg (fun e : RootEdge => e.2 + 3) hget.symm)

private theorem graph_mono {i : SteinerTreeInstance} {T U : List (ℕ × ℕ × ℕ)}
    (h : T ⊆ U) : SteinerTree.Graph i T ≤ SteinerTree.Graph i U := by
  have hm : T.map (fun e => (e.1, e.2.1)) ⊆ U.map (fun e => (e.1, e.2.1)) := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨e, h he, rfl⟩
  intro a b hab
  exact ⟨hab.1, hab.2.imp (fun ha => hm ha) (fun hb => hm hb)⟩

private theorem cover_of_feasible {n k : ℕ} {es : List RootEdge}
    (hv : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (h : SteinerTreeFeasible (gadget n k es)) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ (∀ u ∈ S, u < n) ∧
      ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S := by
  classical
  obtain ⟨T, hT, hk, -, hc⟩ := h
  let B := rootEdges n es
  let G := SteinerTree.Graph (gadget n k es) T
  let z : Fin B.length := ⟨0, by dsimp [B]; rw [length_rootEdges]; omega⟩
  let o : Fin B.length := ⟨1, by dsimp [B]; rw [length_rootEdges]; omega⟩
  let t (j : ℕ) (hj : j < es.length) : Fin B.length :=
    ⟨n + 2 + j, by dsimp [B]; rw [length_rootEdges]; omega⟩
  let C := G.connectedComponentMk z
  let instFintypeComponent : Fintype C := Fintype.ofFinite C
  let U : Finset ℕ := Finset.univ.biUnion fun i : C => {B[i.val].1, B[i.val].2}
  let S := (Finset.range n).filter fun u => u + 3 ∈ U
  have hz : z ∈ C := rfl
  have ho : o ∈ C := SimpleGraph.ConnectedComponent.sound
    (hc 1 (by simp [terminals]) o.isLt 0 (by simp [terminals]) z.isLt)
  have ht (j : ℕ) (hj : j < es.length) : t j hj ∈ C :=
    SimpleGraph.ConnectedComponent.sound (hc (n + 2 + j)
      (by simp [terminals, hj])
      (t j hj).isLt 0 (by simp [terminals]) z.isLt)
  have ends (i : Fin B.length) (hi : i ∈ C) : B[i].1 ∈ U ∧ B[i].2 ∈ U := by
    constructor
    · exact Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, by simp⟩
  have roots : 0 ∈ U ∧ 1 ∈ U ∧ 2 ∈ U := by
    have h₀ := ends z hz
    have h₁ := ends o ho
    rw [show B[z] = (0, 1) from root_spoke n es 0 (by omega)] at h₀
    rw [show B[o] = (0, 2) from root_spoke n es 1 (by omega)] at h₁
    exact ⟨h₀.1, h₀.2, h₁.2⟩
  have terminals_mem (j : ℕ) (hj : j < es.length) :
      n + 3 + j ∈ U ∧ n + 3 + es.length + j ∈ U := by
    have he := ends (t j hj) (ht j hj)
    rwa [show B[t j hj] = (n + 3 + j, n + 3 + es.length + j) from
      root_terminal n es j hj] at he
  have hsize : U.card ≤ T.length + 2 := by
    have he := endpoint_card_le C.toSimpleGraph C.connected_toSimpleGraph
      (fun i : C => B[i.val]) (fun i =>
        (rootEdges_valid hv _ (List.getElem_mem i.val.isLt)).1.ne) (by
          intro i j hij
          exact (lineInstance_adj B (terminals n es) (2 * es.length + k + 1) i.val j.val).mp
            (graph_mono hT.subset hij) |>.2)
    change U.card ≤ Fintype.card C + 1 at he
    have hn := component_card_le (gadget n k es) T C
    rw [Nat.card_eq_fintype_card] at hn
    omega
  have cost : T.length ≤ 2 * es.length + k + 1 := by
    have he : T.map (fun e => e.2.2) = T.map (fun _ => 1) := by
      apply List.map_congr_left
      rintro ⟨a, b, w⟩ he
      exact (mem_lineEdges B a b w).mp (hT.subset he) |>.2.2.1
    rw [he] at hk
    simpa using hk
  have bounded (u : ℕ) (hu : u ∈ S) : u < n :=
    Finset.mem_range.mp (Finset.mem_filter.mp hu).1
  let A := S.image (· + 3)
  let D := (Finset.range (2 * es.length)).image (n + 3 + ·)
  have rA : Disjoint (Finset.range 3) A := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hb
    have := Finset.mem_range.mp ha
    omega
  have rD : Disjoint (Finset.range 3) D := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hb
    have := Finset.mem_range.mp ha
    omega
  have aD : Disjoint A D := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, he⟩ := Finset.mem_image.mp hb
    have := bounded u hu
    omega
  have sub : Finset.range 3 ∪ A ∪ D ⊆ U := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · have : a = 0 ∨ a = 1 ∨ a = 2 := by have := Finset.mem_range.mp ha; omega
        rcases this with rfl | rfl | rfl
        · exact roots.1
        · exact roots.2.1
        · exact roots.2.2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp hu).2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      have hj' := Finset.mem_range.mp hj
      by_cases hm : j < es.length
      · exact (terminals_mem j hm).1
      · have he := (terminals_mem (j - es.length) (by omega)).2
        convert he using 1; omega
  have count : 3 + S.card + 2 * es.length ≤ U.card := by
    have he := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨rD, aD⟩),
      Finset.card_union_of_disjoint rA] at he
    simpa only [A, D, Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),
      Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),
      Finset.card_range] using he
  refine ⟨S, by omega, bounded, ?_⟩
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  have hjC := ht j hj
  have neighbor {a b : Fin B.length} (h : G.Reachable a b) (hne : a ≠ b) :
      ∃ v, G.Adj a v := by
    obtain ⟨w⟩ := h
    cases w with
    | nil => exact (hne rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨v, hadj⟩ := neighbor (C.reachable_of_mem_supp hjC hz) (by
    intro h
    have he := congrArg Fin.val h
    dsimp [t, z] at he
    omega)
  have hvC := C.mem_supp_of_adj_mem_supp hjC hadj
  have hfull := (lineInstance_adj B (terminals n es) (2 * es.length + k + 1)
    (t j hj) v).mp (graph_mono hT.subset hadj)
  have hne : v.val ≠ n + 2 + j := fun he => hfull.1 (Fin.ext he.symm)
  have hm : meets (n + 3 + j, n + 3 + es.length + j) B[v] := by
    simpa only [show B[t j hj] = (n + 3 + j, n + 3 + es.length + j) from
      root_terminal n es j hj] using hfull.2
  have hu := (ends v hvC).1
  have hb := hv _ (List.getElem_mem hj)
  rcases terminal_neighbor hv j hj v hne hm with he | he
  · rw [he] at hu
    exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hb.1.trans hb.2), hu⟩)
  · rw [he] at hu
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb.2, hu⟩)

private theorem feasible_of_cover {n k : ℕ} {es : List RootEdge}
    (hv : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (S : Finset ℕ) (hs : S.card ≤ k)
    (hb : ∀ u ∈ S, u < n) (hc : ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S) :
    SteinerTreeFeasible (gadget n k es) := by
  classical
  let B := rootEdges n es
  let z : Fin B.length := ⟨0, by dsimp [B]; rw [length_rootEdges]; omega⟩
  let o : Fin B.length := ⟨1, by dsimp [B]; rw [length_rootEdges]; omega⟩
  let pick (j : Fin es.length) := if es[j].1 ∈ S then es[j].1 else es[j].2
  have hp (j : Fin es.length) : pick j ∈ S := by
    dsimp [pick]
    split
    · assumption
    · exact (hc _ (List.getElem_mem j.isLt)).resolve_left (by assumption)
  let sp (u : ℕ) (hu : u ∈ S) : Fin B.length :=
    ⟨u + 2, by have := hb u hu; dsimp [B]; rw [length_rootEdges]; omega⟩
  let tm (j : Fin es.length) : Fin B.length :=
    ⟨n + 2 + j, by dsimp [B]; rw [length_rootEdges]; omega⟩
  let ix (j : Fin es.length) := if es[j].1 ∈ S then n + 2 + es.length + j
    else n + 2 + es.length + es.length + j
  have hix (j : Fin es.length) : n + 2 + j < ix j ∧ ix j < B.length := by
    dsimp [ix, B]
    rw [length_rootEdges]
    split <;> constructor <;> omega
  let ci (j : Fin es.length) : Fin B.length := ⟨ix j, (hix j).2⟩
  have rci (j : Fin es.length) : B[ci j] = (pick j + 3, n + 3 + j) := by
    dsimp [ci, ix, pick]
    split
    · exact root_left n es j j.isLt
    · exact root_right n es j j.isLt
  let X : List (ℕ × ℕ × ℕ) :=
    (0, 1, 1) :: S.toList.map (fun u => (0, u + 2, 1)) ++
      (List.finRange es.length).flatMap fun j =>
        [(pick j + 2, ix j, 1), (n + 2 + j, ix j, 1)]
  have edge (a b : Fin B.length) (hlt : a.val < b.val) (hm : meets B[a] B[b]) :
      (a.val, b.val, 1) ∈ lineEdges B := by
    apply (mem_lineEdges B a b 1).mpr
    exact ⟨hlt, b.isLt, rfl, by simpa [List.getD] using hm⟩
  have ez : (0, 1, 1) ∈ lineEdges B := by
    apply edge z o (by change 0 < 1; decide)
    rw [show B[z] = (0, 1) from root_spoke n es 0 (by omega),
      show B[o] = (0, 2) from root_spoke n es 1 (by omega)]
    exact Or.inl rfl
  have espo (u : ℕ) (hu : u ∈ S) : (0, u + 2, 1) ∈ lineEdges B := by
    apply edge z (sp u hu) (by dsimp [z, sp]; omega)
    rw [show B[z] = (0, 1) from root_spoke n es 0 (by omega),
      show B[sp u hu] = (0, u + 2 + 1) from root_spoke n es (u + 2) (by
        have := hb u hu; omega)]
    exact Or.inl rfl
  have ein (j : Fin es.length) : (pick j + 2, ix j, 1) ∈ lineEdges B ∧
      (n + 2 + j, ix j, 1) ∈ lineEdges B := by
    have hj := hix j
    have hpn := hb _ (hp j)
    constructor
    · apply edge (sp _ (hp j)) (ci j) (by dsimp [sp, ci]; omega)
      rw [rci, show B[sp _ (hp j)] = (0, pick j + 2 + 1) from
        root_spoke n es (pick j + 2) (by omega)]
      exact Or.inr (Or.inr (Or.inl (by omega)))
    · apply edge (tm j) (ci j) hj.1
      rw [rci, show B[tm j] = (n + 3 + j, n + 3 + es.length + j) from
        root_terminal n es j j.isLt]
      exact Or.inr (Or.inl rfl)
  have hx : X ⊆ lineEdges B := by
    intro e he
    simp only [X, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
      List.mem_finRange, true_and, List.not_mem_nil, or_false] at he
    rcases he with (rfl | ⟨u, hu, rfl⟩) | ⟨j, rfl | rfl⟩
    · exact ez
    · exact espo u (Finset.mem_toList.mp hu)
    · exact (ein j).1
    · exact (ein j).2
  have xlen : X.length ≤ 2 * es.length + k + 1 := by
    have hflat : ((List.finRange es.length).flatMap fun j =>
        [(pick j + 2, ix j, 1), (n + 2 + j, ix j, 1)]).length = 2 * es.length := by
      simp [List.length_flatMap, Nat.mul_comm]
    simp only [X, List.length_append, List.length_cons, List.length_map,
      Finset.length_toList, hflat]
    omega
  let G := SteinerTree.Graph (gadget n k es) X
  have adj (a b : Fin B.length) (hne : a ≠ b) (hm : (a.val, b.val, 1) ∈ X) : G.Adj a b :=
    ⟨hne, Or.inl (List.mem_map.mpr ⟨(a.val, b.val, 1), hm, rfl⟩)⟩
  have rz : G.Reachable o z :=
    (adj z o (by intro h; have := congrArg Fin.val h; contradiction)
      (by simp [X, z, o])).symm.reachable
  have rsp (u : ℕ) (hu : u ∈ S) : G.Reachable (sp u hu) z := by
    apply SimpleGraph.Adj.reachable
    apply SimpleGraph.Adj.symm
    apply adj
    · intro h
      have := congrArg Fin.val h
      dsimp [sp, z] at this
      omega
    · simp only [X, List.mem_append, List.mem_cons, List.mem_map]
      exact Or.inl (Or.inr ⟨u, Finset.mem_toList.mpr hu, rfl⟩)
  have rtm (j : Fin es.length) : G.Reachable (tm j) z := by
    have h₁ : G.Adj (tm j) (ci j) := by
      apply adj
      · intro h
        have := congrArg Fin.val h
        have := (hix j).1
        dsimp [tm, ci] at *
        omega
      · simp only [X, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
          true_and, List.not_mem_nil, or_false]
        exact Or.inr ⟨j, Or.inr rfl⟩
    have h₂ : G.Adj (sp _ (hp j)) (ci j) := by
      apply adj
      · intro h
        have he := congrArg Fin.val h
        have := (hix j).1
        have := hb _ (hp j)
        dsimp [sp, ci] at he
        omega
      · simp only [X, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
          true_and, List.not_mem_nil, or_false]
        exact Or.inr ⟨j, Or.inl rfl⟩
    exact h₁.reachable.trans (h₂.symm.reachable.trans (rsp _ (hp j)))
  have reach (a : ℕ) (ha : a ∈ terminals n es) (ha' : a < B.length) :
      G.Reachable ⟨a, ha'⟩ z := by
    simp only [terminals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at ha
    rcases ha with (rfl | rfl) | ⟨j, hj, rfl⟩
    · exact .rfl
    · exact rz
    · exact rtm ⟨j, hj⟩
  apply feasible_of_edgeList B (terminals n es) _ X hx xlen
  · exact (gadget_wellFormed k hv).1.2.2.2.2
  · intro a ha ha' b hb hb'
    exact (reach a ha ha').trans (reach b hb hb').symm

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private theorem polyGetEdge : PolyRaw (fun p : List RootEdge × ℕ => p.1.getD p.2 (0, 0)) := by
  let D (x : List Bool) := (bitDecode (α := RootEdge) x).elim (0, 0) id
  have hD : IsPolyTime D := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat) PolyRaw.id (0, 0)
  refine ⟨fun s => bitEncode (D (frameAt (afterFrame s) (firstFrame s))),
    ((polyFrameAt polyAfterFrame polyFirstFrame).comp hD).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, ?_⟩
  rintro ⟨es, j⟩
  simp only [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit,
    frameAt, PolyRaw.encode_list, undelimitBlocks_flatten_delimit, PolyRaw.encode_nat,
    Computability.decode_encodeNat]
  simp only [List.getD, List.getElem?_map]
  cases h : es[j]? with
  | none => rfl
  | some e => simp [D]

private theorem polyMeets {α : Type} [BitstringEncoding α] {e f : α → RootEdge}
    (he : PolyRaw e) (hf : PolyRaw f) : PolyRaw (fun a => decide (meets (e a) (f a))) := by
  have eq (a b : α → ℕ) (ha : PolyRaw a) (hb : PolyRaw b) :=
    (ha.pair hb).comp PolyRaw.natEq
  have h := PolyRaw.boolOp (· || ·)
    (eq _ _ (he.comp PolyRaw.fst) (hf.comp PolyRaw.fst))
    (PolyRaw.boolOp (· || ·) (eq _ _ (he.comp PolyRaw.fst) (hf.comp PolyRaw.snd))
      (PolyRaw.boolOp (· || ·) (eq _ _ (he.comp PolyRaw.snd) (hf.comp PolyRaw.fst))
        (eq _ _ (he.comp PolyRaw.snd) (hf.comp PolyRaw.snd))))
  exact h.congr fun _ => by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rfl

private theorem polyLineEdges : PolyRaw lineEdges := by
  have hinner : PolyRaw (fun p : (List RootEdge × ℕ) × ℕ =>
      if p.1.2 < p.2 ∧ meets (p.1.1.getD p.1.2 (0, 0)) (p.1.1.getD p.2 (0, 0))
      then [(p.1.2, p.2, 1)] else []) := by
    have hi := (PolyRaw.fst (β := ℕ)).comp
      (PolyRaw.snd (α := List RootEdge) (β := ℕ))
    have hj := PolyRaw.snd (α := List RootEdge × ℕ) (β := ℕ)
    have hes := (PolyRaw.fst (β := ℕ)).comp
      (PolyRaw.fst (α := List RootEdge) (β := ℕ))
    have hp := PolyRaw.boolOp (· && ·) ((hi.pair hj).comp PolyRaw.natLt)
      (polyMeets ((hes.pair hi).comp polyGetEdge) ((hes.pair hj).comp polyGetEdge))
    exact (PolyRaw.ite hp (PolyRaw.singleton (hi.pair (hj.pair (PolyRaw.const 1))))
      PolyRaw.nil).congr fun _ => by simp
  have hrow := PolyRaw.listFlatMap
    (f := fun p b => if p.2 < b ∧ meets (p.1.getD p.2 (0, 0)) (p.1.getD b (0, 0))
      then [(p.2, b, 1)] else [])
    ((PolyRaw.fst (β := ℕ)).comp (PolyRaw.rangeLength (α := RootEdge))) hinner
  have hall := PolyRaw.listFlatMap
    (f := fun es a => (List.range es.length).flatMap fun b =>
      if a < b ∧ meets (es.getD a (0, 0)) (es.getD b (0, 0)) then [(a, b, 1)] else [])
    (PolyRaw.rangeLength (α := RootEdge)) hrow
  apply hall.congr
  intro es
  apply List.flatMap_congr
  intro a _
  induction List.range es.length with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    split_ifs <;> simp_all

private theorem polyRootEdges {α : Type} [BitstringEncoding α]
    {n : α → ℕ} {es : α → List RootEdge} (hn : PolyRaw n) (he : PolyRaw es)
    (hr : PolyRaw (fun a => List.range (n a + 2))) :
    PolyRaw (fun a => rootEdges (n a) (es a)) := by
  have hn₃ := (hn.pair (PolyRaw.const 3)).comp BinaryNatArith.natAdd_raw
  have hm := he.comp PolyRaw.length
  have hnm := (hn₃.pair hm).comp BinaryNatArith.natAdd_raw
  have roots := PolyRaw.listMap (f := fun _ u => (0, u + 1)) hr
    ((PolyRaw.const 0).pair (PolyRaw.snd.comp PolyRaw.succ))
  have terms := PolyRaw.listMap
    (f := fun a j => (n a + 3 + j, n a + 3 + (es a).length + j))
    (he.comp PolyRaw.rangeLength)
    (((PolyRaw.fst.comp hn₃).pair PolyRaw.snd).comp BinaryNatArith.natAdd_raw |>.pair
      (((PolyRaw.fst.comp hnm).pair PolyRaw.snd).comp BinaryNatArith.natAdd_raw))
  have left := PolyRaw.listMapIdx
    (f := fun a e => (e.1.1 + 3, n a + 3 + e.2)) he
    ((((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.fst).pair (PolyRaw.const 3) |>.comp
      BinaryNatArith.natAdd_raw).pair
      (((PolyRaw.fst.comp hn₃).pair (PolyRaw.snd.comp PolyRaw.snd)).comp
        BinaryNatArith.natAdd_raw))
  have right := PolyRaw.listMapIdx
    (f := fun a e => (e.1.2 + 3, n a + 3 + e.2)) he
    ((((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.snd).pair (PolyRaw.const 3) |>.comp
      BinaryNatArith.natAdd_raw).pair
      (((PolyRaw.fst.comp hn₃).pair (PolyRaw.snd.comp PolyRaw.snd)).comp
        BinaryNatArith.natAdd_raw))
  exact ((roots.append terms).append left).append right

private abbrev Payload := List Bool × ℕ × List RootEdge × ℕ × ℕ

private def boundedN (p : Payload) := min p.2.1 p.1.length

private def emit (p : Payload) : List Bool :=
  if p.2.2.2.1 ≤ p.2.1 ∧ p.2.1 ≤ p.1.length then
    bitEncode (gadget (boundedN p) p.2.2.2.1 p.2.2.1) else []

private theorem polyEmit : PolyRaw emit := by
  have hn : PolyRaw (fun p : Payload => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have he : PolyRaw (fun p : Payload => p.2.2.1) :=
    (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have hk : PolyRaw (fun p : Payload => p.2.2.2.1) :=
    ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hl : PolyRaw (fun p : Payload => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hmin : PolyRaw boundedN :=
    (PolyRaw.ite ((hn.pair hl).comp BinaryNatArith.natLe_raw) hn hl).congr
      fun _ => by simp [boundedN, min_def]
  have hr : PolyRaw (fun p : Payload => List.range (boundedN p + 2)) := by
    apply PolyRaw.range ((hmin.pair (PolyRaw.const 2)).comp BinaryNatArith.natAdd_raw)
      (Polynomial.X + 2)
    intro p
    have h := PolyRaw.length_le_encode_list p.1
    have hmin := Nat.min_le_right p.2.1 p.1.length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
      PolyRaw.encode_prod, List.length_append, length_delimit]
    dsimp [boundedN]
    omega
  have hB := polyRootEdges hmin he hr
  have hn₂ := (hmin.pair (PolyRaw.const 2)).comp BinaryNatArith.natAdd_raw
  have hR := (PolyRaw.const [0, 1]).append
    (PolyRaw.listMap (f := fun p j => boundedN p + 2 + j) (he.comp PolyRaw.rangeLength)
      (((PolyRaw.fst.comp hn₂).pair PolyRaw.snd).comp BinaryNatArith.natAdd_raw))
  have hm := he.comp PolyRaw.length
  have hK := (((hm.pair hm).comp BinaryNatArith.natAdd_raw).pair hk).comp
    BinaryNatArith.natAdd_raw |>.comp PolyRaw.succ
  have hi : PolyRaw (fun p : Payload => gadget (boundedN p) p.2.2.2.1 p.2.2.1) := by
    apply ((hB.comp PolyRaw.length).pair ((hB.comp polyLineEdges).pair (hR.pair hK))).congr
    intro p
    simp only [gadget, lineInstance, terminals]
    congr 3
    omega
  have hc : PolyRaw (bitEncode : SteinerTreeInstance → List Bool) :=
    ⟨bitEncode, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  have hp := PolyRaw.boolOp (· && ·) ((hk.pair hn).comp BinaryNatArith.natLe_raw)
    ((hn.pair hl).comp BinaryNatArith.natLe_raw)
  exact (PolyRaw.ite hp (hi.comp hc) (PolyRaw.const [])).congr fun p => by simp [emit]

private def transform (x : List Bool) : List Bool :=
  (bitDecode (α := Payload) x).elim [] emit

private theorem polyTransform : IsPolyTime transform :=
  PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))) polyEmit []

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.Karp

private def reduceCover (x : List Bool) : List Bool :=
  transform (delimit (bitEncode x) ++ cliqueToDensest x)

private theorem polyReduceCover : IsPolyTime reduceCover :=
  (polyPack MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
    isPolyTime_cliqueToDensest).comp polyTransform

private theorem gadget_iff_cover {n k : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) (hk : k ≤ n) :
    SteinerTreeFeasible (gadget n k (edgesOfBits n bits)) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ (toGraph n bits).IsVertexCover ↑S := by
  classical
  constructor
  · intro h
    obtain ⟨S, hs, -, hit⟩ := cover_of_feasible (fun _ he => edge_increasing he) h
    let A := Finset.univ.filter fun u : Fin n => u.val ∈ S
    have small : A.card ≤ k := by
      apply le_trans _ hs
      apply Finset.card_le_card_of_injOn Fin.val
      · intro a ha
        exact (Finset.mem_filter.mp ha).2
      · intro a _ b _ hab
        exact Fin.ext hab
    obtain ⟨R, hAR, -, hR⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A)
      small (by simpa using hk)
    refine ⟨R, hR, ?_⟩
    intro a b hab
    have ha (u : Fin n) (hu : u.val ∈ S) : u ∈ R :=
      hAR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab.1) with hlt | hlt
    · exact (hit (a.val, b.val) ((mem_edges hlen hlt b.isLt).mpr hab.2)).imp (ha a) (ha b)
    · have he : adjBits n bits b a = true := by
        simpa only [adjBits_comm] using hab.2
      exact ((hit (b.val, a.val) ((mem_edges hlen hlt a.isLt).mpr he)).imp
        (ha b) (ha a)).symm
  · rintro ⟨S, hs, hit⟩
    apply feasible_of_cover (fun _ he => edge_increasing he) (S.image Fin.val)
    · exact Finset.card_image_le.trans hs.le
    · intro u hu
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu
      exact v.isLt
    · rintro ⟨a, b⟩ he
      obtain ⟨hab, hb⟩ := edge_increasing he
      have ha : a < n := hab.trans hb
      have hh := hit (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)
        ⟨fun h => hab.ne (congrArg Fin.val h), (mem_edges hlen hab hb).mp he⟩
      exact hh.imp (Finset.mem_image_of_mem Fin.val) (Finset.mem_image_of_mem Fin.val)

private theorem transform_empty_tail (x : List Bool) :
    transform (delimit (bitEncode x)) = [] := by
  have he : bitDecode (α := Payload) (delimit (bitEncode x)) = none := by
    have hf : afterFrame (delimit (bitEncode x)) = [] := by
      simpa only [List.append_nil] using afterFrame_delimit (bitEncode x) []
    have hb : bitDecode (α := ℕ × List RootEdge × ℕ × ℕ) [] = none := rfl
    have hi : (bitDecode (α := Payload) (delimit (bitEncode x))).isSome = false := by
      rw [decode_pair_isSome, hf, hb, Option.isSome_none, Bool.and_false]
    cases hd : bitDecode (α := Payload) (delimit (bitEncode x)) <;> simp_all
  simp [transform, he]

private theorem reduceCover_correct (x : List Bool) :
    vertexCoverDec x = steinerTreeLineGraphsDec (reduceCover x) := by
  classical
  have hno : steinerTreeLineGraphsDec [] = false := rfl
  unfold reduceCover cliqueToDensest
  cases hd : decodeKG x with
  | none =>
    dsimp only
    rw [List.append_nil, transform_empty_tail, hno]
    exact kgDec_of_decodeKG_eq_none hd
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    dsimp only
    have hx := decodeKG_eq_some_iff.mp hd
    by_cases hlen : bits.length = (pairs n).length
    · rw [ite_eq_left hlen]
      change vertexCoverDec x = steinerTreeLineGraphsDec
        (transform (bitEncode (x, n, edgesOfBits n bits, k, k.choose 2)))
      rw [transform, bitDecode_bitEncode]
      simp only [Option.elim_some]
      have hn : n ≤ x.length := by simp [hx, encodeKG]; omega
      by_cases hk : k ≤ n
      · simp only [emit, hk, hn, and_self, ite_true, boundedN, Nat.min_eq_left hn]
        rw [steinerTreeLineGraphsDec, bitDecode_bitEncode, Bool.eq_iff_iff, hx,
          vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hlen, decide_eq_true_eq,
          and_iff_right (gadget_wellFormed k (fun _ he => edge_increasing he))]
        exact (gadget_iff_cover hlen hk).symm
      · simp only [emit, hk, false_and, ite_false, hno]
        rw [hx, Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
        rintro ⟨-, S, hS, -⟩
        exact hk (hS ▸ by simpa using S.card_le_univ)
    · rw [ite_eq_right hlen, List.append_nil, transform_empty_tail, hno]
      rw [hx, Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      exact fun h => hlen h.1

/-- **SAT reduces to STEINER TREE IN GRAPHS with unit weights for line graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND12]; Johnson, NP-completeness
column (1985), Table 1; Bodlaender et al. (2021). -/
public theorem satDec_polyManyOneRed_steinerTreeLineGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerTreeLineGraphsDec := by
  exact satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans
      (indSetDec_polyManyOneRed_vertexCoverDec.trans
        ⟨reduceCover, polyReduceCover, reduceCover_correct⟩))

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeLineGraphs
