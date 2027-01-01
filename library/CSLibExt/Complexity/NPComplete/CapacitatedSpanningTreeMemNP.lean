/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CAPACITATED SPANNING TREE belongs to NP

For each selected edge the certificate lists the vertices separated from the root by that
edge. Checking that precisely this edge crosses the cut proves it is a bridge; the edge count
then proves the selected graph is a tree. A path to the root crosses the cut exactly when
it starts inside.

The check `Check` runs on the decoded instance and certificate and also tests that the instance is
well formed. It is raw polynomial-time, so `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`
gives membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open SimpleGraph
open Polynomial (X eval_mul eval_add eval_X eval_one eval_ofNat)

private abbrev Edge := ℕ × ℕ × ℕ × ℕ
private abbrev Row := Edge × List ℕ
private abbrev Inst := CapacitatedSpanningTreeInstance

variable {i : Inst}

private instance instDecidableWellFormed : Decidable (WellFormed i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The test of the row `r` against `rows` for the instance `i`. The row gives a listed edge and a
cut, a list without the root. The demands at the entries of the cut sum to at most the capacity of
the edge, and an edge in `rows` has exactly one end in the cut exactly when it is the edge of
`r`. -/
private abbrev RowOk (i : Inst) (rows : List Row) (r : Row) : Prop :=
  r.1 ∈ i.2.1 ∧ i.2.2.1 ∉ r.2 ∧ (r.2.map fun u => i.2.2.2.1.getD u 0).sum ≤ r.1.2.2.1 ∧
    ∀ s ∈ rows, (s.1.1 ∈ r.2 ↔ s.1.2.1 ∈ r.2) ↔ s.1 ≠ r.1

private instance instDecidableRowOk {rows : List Row} : DecidablePred (RowOk i rows) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- The test of the certificate `rows` for the instance `i`: the instance is well formed, the edges
in the rows are distinct, one fewer than the vertices and of total length at most the bound, and
every row passes `RowOk`. -/
private abbrev Check (i : Inst) (rows : List Row) : Prop :=
  WellFormed i ∧ (rows.map Prod.fst).Nodup ∧ rows.length + 1 = i.1 ∧
    (rows.map fun r => r.1.2.2.2).sum ≤ i.2.2.2.2 ∧ ∀ r ∈ rows, RowOk i rows r

/-! ### An edge is the only crossing of its cut -/

section

variable {V : Type} {G : SimpleGraph V} {e : Sym2 V} {S : V → Prop}

private def Cut (G : SimpleGraph V) (e : Sym2 V) (S : V → Prop) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → ((S u ↔ S v) ↔ s(u, v) ≠ e)

private theorem Cut.onTrail (h : Cut G e S) {u v : V} (p : G.Walk u v) (hp : p.IsTrail) :
    (S u ↔ S v) ↔ e ∉ p.edges := by
  induction p with
  | nil => simp
  | cons hab p ih =>
    obtain ⟨ht, hn⟩ := (Walk.isTrail_cons _ _).1 hp
    have h₁ := h hab
    have h₂ := ih ht
    rw [Walk.edges_cons, List.mem_cons]
    grind

private theorem Cut.bridge (h : Cut G e S) (he : e ∈ G.edgeSet) : G.IsBridge e := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    refine isBridge_iff_forall_walk_mem_edges.2 fun p => p.edges_bypass_subset_edges ?_
    by_contra hn
    exact (h he).1 ((h.onTrail _ p.bypass_isPath.isTrail).2 hn) rfl

private theorem Cut.path (h : Cut G e S) (ht : G.IsTree) {v : V} (hv : ¬S v) (u : V) :
    (∃ p : G.Walk u v, p.IsPath ∧ e ∈ p.edges) ↔ S u := by
  obtain ⟨p, hp, hu⟩ := ht.existsUnique_path u v
  have := h.onTrail p hp.isTrail
  grind

/-- In a tree, the vertices whose path to `v` contains a given edge of the tree form a cut that only
this edge crosses. -/
private theorem cut_path (ht : G.IsTree) (he : e ∈ G.edgeSet) (v : V) :
    Cut G e fun u => ∃ p : G.Walk u v, p.IsPath ∧ e ∈ p.edges := by
  -- Take the component of one end after deleting the edge, or its complement if it contains `v`.
  suffices h : ∃ S : V → Prop, ¬S v ∧ Cut G e S by
    obtain ⟨S, hv, hc⟩ := h
    simpa only [hc.path ht hv] using hc
  induction e using Sym2.ind with
  | _ x y =>
    let H := G.deleteEdges {s(x, y)}
    have hxy : ¬H.Reachable x y :=
      isBridge_iff.1 (isAcyclic_iff_forall_isBridge.1 ht.isAcyclic he)
    refine ⟨fun u => ¬(H.Reachable x u ↔ H.Reachable x v), by simp, fun a b hab => ?_⟩
    by_cases h : s(a, b) = s(x, y)
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hxy, Sym2.eq_swap]
    · have hr : H.Reachable a b := (deleteEdges_adj.2 ⟨hab, h⟩).reachable
      have hi : H.Reachable x a ↔ H.Reachable x b :=
        ⟨fun ha => ha.trans hr, fun hb => hb.trans hr.symm⟩
      simp [hi, h]

end

/-! ### Matching an undirected edge to its unique input record -/

private abbrev key (a : Edge) : Sym2 ℕ := s(a.1, a.2.1)

private theorem key_inj (hw : WellFormed i) {a b : Edge} (ha : a ∈ i.2.1) (hb : b ∈ i.2.1)
    (h : key a = key b) : a = b := by
  have ha' : (a.1, a.2.1) ∈ endpoints i := List.mem_map_of_mem ha
  have hb' : (b.1, b.2.1) ∈ endpoints i := List.mem_map_of_mem hb
  refine List.inj_on_of_nodup_map hw.1.1 ha hb ?_
  rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext h₁ h₂
  · exact ((hw.1.2 _ ha').2.2.2 (by rwa [h₁, h₂])).elim

private theorem lookup (hw : WellFormed i) {e : Sym2 (Fin i.1)} {a : Edge}
    (ha : a ∈ i.2.1) (he : e.map Fin.val = key a) : entry i e = some a := by
  obtain ⟨b, hb⟩ : ∃ b, entry i e = some b :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, ha, decide_eq_true he⟩)
  have hk : e.map Fin.val = key b := of_decide_eq_true (List.find?_some hb :)
  exact hb.trans (congrArg some (key_inj hw (List.mem_of_find?_eq_some hb) ha (hk.symm.trans he)))

private theorem mem_graph (hw : WellFormed i) {e : Sym2 (Fin i.1)} :
    e ∈ (Graph i).edgeSet ↔ ∃ a ∈ i.2.1, e.map Fin.val = key a := by
  induction e using Sym2.ind with
  | _ u v =>
    have h := hw.1.2
    simp only [endpoints, List.forall_mem_map] at h
    simp only [mem_edgeSet, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, endpoints,
      List.mem_map, Prod.mk.injEq, Sym2.map_mk, Sym2.eq_iff]
    grind

/-! ### Soundness -/

private theorem sound {rows : List Row} (h : Check i rows) : CapacitatedSpanningTreeFeasible i := by
  classical
  obtain ⟨hw, hnd, hn, hb, hr⟩ := h
  -- `f` sends a listed edge to the edge of the graph with the same ends.
  have hex (a : Edge) (ha : a ∈ i.2.1) : ∃ e : Sym2 (Fin i.1), e.map Fin.val = key a :=
    have h := hw.1.2 _ (List.mem_map_of_mem ha)
    ⟨s(⟨a.1, h.1⟩, ⟨a.2.1, h.2.1⟩), rfl⟩
  have : Nonempty (Sym2 (Fin i.1)) := ⟨s(⟨_, hw.2.1⟩, ⟨_, hw.2.1⟩)⟩
  choose! f hf using hex
  have hinj {r s : Row} (hr' : r ∈ rows) (hs : s ∈ rows) (h : f r.1 = f s.1) : r.1 = s.1 :=
    key_inj hw (hr r hr').1 (hr s hs).1
      ((hf _ (hr r hr').1).symm.trans ((congrArg _ h).trans (hf _ (hr s hs).1)))
  let l := rows.map fun r => f r.1
  have hl : l.Nodup := hnd.of_map.map_on fun r hr' s hs h =>
    List.inj_on_of_nodup_map hnd hr' hs (hinj hr' hs h)
  let T := fromEdgeSet {e | e ∈ l}
  have hg (e) (he : e ∈ l) : e ∈ (Graph i).edgeSet := by
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 he
    exact (mem_graph hw).2 ⟨_, (hr r hr').1, hf _ (hr r hr').1⟩
  have hT (e) : e ∈ T.edgeSet ↔ e ∈ l := by
    simp only [T, edgeSet_fromEdgeSet]
    exact ⟨And.left, fun he => ⟨he, (Graph i).not_isDiag_of_mem_edgeSet (hg e he)⟩⟩
  have hfin (F : Fintype T.edgeSet) : @edgeFinset _ T F = l.toFinset := by
    ext e
    rw [mem_edgeFinset, hT, List.mem_toFinset]
  have hcut (r : Row) (hr' : r ∈ rows) : Cut T (f r.1) fun u => u.val ∈ r.2 := by
    intro x y hxy
    obtain ⟨s, hs, he⟩ := List.mem_map.1 ((hT _).1 (T.mem_edgeSet.2 hxy))
    have hk := hf _ (hr s hs).1
    have := (hr r hr').2.2.2 s hs
    have := hinj hs hr'
    rw [he, Sym2.map_mk, Sym2.eq_iff] at hk
    grind
  have htree : T.IsTree := by
    refine isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.2 ⟨?_, ?_⟩
    · refine isAcyclic_iff_forall_isBridge.2 fun e he => ?_
      obtain ⟨r, hr', rfl⟩ := List.mem_map.1 ((hT e).1 he)
      exact (hcut r hr').bridge he
    · rw [show T.edgeSet = (l.toFinset : Set _) by ext e; simp [hT], Set.ncard_coe_finset,
        List.toFinset_card_of_nodup hl, List.length_map, Nat.card_fin, hn]
  refine ⟨hw.2.1, T, edgeSet_subset_edgeSet.1 fun e he => hg e ((hT e).1 he), htree, ?_,
    fun e he => ?_⟩
  · rw [hfin, List.sum_toFinset _ hl, List.map_map]
    refine (List.sum_le_sum fun r hr' => ?_).trans hb
    simp [edgeLength, lookup hw (hr r hr').1 (hf _ (hr r hr').1)]
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 ((hT e).1 he)
    obtain ⟨hm, hroot, hcap, -⟩ := hr r hr'
    rw [capacity, lookup hw hm (hf _ hm)]
    simp only [(hcut r hr').path htree (v := ⟨i.2.2.1, hw.2.1⟩) hroot]
    let D := Finset.univ.filter fun u : Fin i.1 => u.val ∈ r.2
    have hsub : D.toList.map Fin.val ⊆ r.2 := by
      intro u hu
      obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hu
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hw')).2
    obtain ⟨m, hp, hs⟩ := (D.nodup_toList.map Fin.val_injective).subperm hsub
    have hD := (hp.map fun u => i.2.2.2.1.getD u 0).sum_eq
    rw [List.map_map] at hD
    rw [← Finset.sum_map_toList]
    exact hD.ge.trans (((hs.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans hcap)

/-! ### Building a certificate from a tree -/

/-- A well-formed feasible instance has an accepted certificate whose cuts have at most as many
entries as the instance has vertices, all of them vertices. -/
private theorem complete (hw : WellFormed i) (hf : CapacitatedSpanningTreeFeasible i) :
    ∃ rows, Check i rows ∧ ∀ r ∈ rows, r.2.length ≤ i.1 ∧ ∀ u ∈ r.2, u < i.1 := by
  classical
  obtain ⟨hv, T, hle, ht, hb, hcap⟩ := hf
  have hex := fun e (he : e ∈ T.edgeSet) => (mem_graph hw).1 (edgeSet_mono hle he)
  choose! f hf hk using hex
  have hinj {e e'} (he : e ∈ T.edgeSet) (he' : e' ∈ T.edgeSet) (h : f e = f e') : e = e' :=
    Sym2.map.injective Fin.val_injective ((hk e he).trans ((congrArg key h).trans (hk e' he').symm))
  let U (e : Sym2 (Fin i.1)) := Finset.univ.filter fun u =>
    ∃ p : T.Walk u ⟨i.2.2.1, hv⟩, p.IsPath ∧ e ∈ p.edges
  have hU (e) (u : Fin i.1) : u.val ∈ (U e).toList.map Fin.val ↔
      ∃ p : T.Walk u ⟨i.2.2.1, hv⟩, p.IsPath ∧ e ∈ p.edges := by simp [U, Fin.val_inj]
  let E := T.edgeFinset.toList
  have hE {e} (he : e ∈ E) : e ∈ T.edgeSet := by simpa [E] using he
  refine ⟨E.map fun e => (f e, (U e).toList.map Fin.val), ⟨hw, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.map_map]
    exact (Finset.nodup_toList _).map_on fun e he e' he' => hinj (hE he) (hE he')
  · simpa [E] using ht.card_edgeFinset
  · refine le_trans (le_of_eq ?_) hb
    rw [← Finset.sum_map_toList, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => by
      simp [edgeLength, lookup hw (hf e (hE he)) (hk e (hE he))])
  · simp only [List.forall_mem_map]
    refine fun e he => ⟨hf e (hE he), fun h => ?_, ?_, fun s hs => ?_⟩
    · obtain ⟨p, hp, hm⟩ := (hU e ⟨_, hv⟩).1 h
      simp [Walk.eq_nil_iff_nil.2 (Walk.isPath_iff_nil.1 hp)] at hm
    · have := hcap e (hE he)
      rw [capacity, lookup hw (hf e (hE he)) (hk e (hE he)), ← Finset.sum_map_toList] at this
      simpa [List.map_map] using this
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 hs
      have hc := cut_path ht (hE he) ⟨_, hv⟩
      simp only [← hU] at hc
      have hk' := hk e' (hE he')
      have := hinj (hE he') (hE he)
      induction e' using Sym2.ind with
      | _ x y =>
        have := hc (hE he')
        rw [Sym2.map_mk, Sym2.eq_iff] at hk'
        grind
  · simp only [List.forall_mem_map]
    refine fun e he => ⟨?_, by simp⟩
    simpa using (U e).card_le_univ

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyRaw_check : PolyRaw fun z : Inst × List Row => decide (Check z.1 z.2) := by
  unfold Check WellFormed endpoints
  simp only [← List.dedup_eq_self, ne_eq, Bool.decide_and, decide_not, Bool.decide_iff_dist,
    Bool.beq_eq_decide_eq, List.decide_forall_mem]
  fun_prop

/-- **CAPACITATED SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem capacitatedSpanningTree_mem_NP :
    capacitatedSpanningTreeDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CapacitatedSpanningTreeFeasible i)
    ?canI ?decI ?canC ?decC (fun x => ?_) polyRaw_check
    (fun i C h => ⟨(of_decide_eq_true h).1, sound (of_decide_eq_true h)⟩)
    (X * (2 * (2 * X + 1 + X * (2 * X + 1)) + 1)) fun i ⟨hw, hf⟩ => ?_
  case canI | canC =>
    repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  case decI | decC =>
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := Inst) x <;> simp [capacitatedSpanningTreeDec, h]
  · obtain ⟨rows, h, hs⟩ := complete hw hf
    refine ⟨rows, decide_eq_true h, ?_⟩
    have h₁ := PolyRaw.length_encode_prod i
    have h₂ := PolyRaw.length_encode_prod i.2
    have h₃ := PolyRaw.length_encode_prod i.2.2
    have h₄ := PolyRaw.length_encode_prod i.2.2.2
    have h₅ := PolyRaw.length_le_encode_list i.2.2.2.1
    have hn : i.1 ≤ (bitEncode i).length := by have := hw.2.2; omega
    simp only [eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
    refine (PolyRaw.length_encode_list_le rows _ fun r hr => ?_).trans
      (Nat.mul_le_mul_right _ (by have := h.2.2.1; omega))
    have he := PolyRaw.length_encode_mem_le (h.2.2.2.2 r hr).1
    have hc := PolyRaw.length_encode_list_le r.2 (bitEncode i.1).length fun u hu =>
      PolyRaw.length_encode_nat_mono ((hs r hr).2 u hu).le
    have := hc.trans (Nat.mul_le_mul ((hs r hr).1.trans hn) (show _ ≤ 2 * (bitEncode i).length + 1
      by omega))
    rw [PolyRaw.length_encode_prod]
    omega

end MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree
