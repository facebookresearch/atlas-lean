/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.SSVerifierSum
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# Verifying a capacitated spanning tree with unit requirements and capacities three

Orient the edges towards the root. Strictly decreasing ranks certify connectivity, and
on each branch the vertices carry the same list of at most three names, including their
own. (ℕ × ℕ) costs are checked against the input and added by the SUBSET SUM machine with
all entries selected. Only this last part of the certificate needs canonical encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory SimpleGraph
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open CapacitatedSpanningTree (CapacitatedSpanningTreeInstance CapacitatedSpanningTreeFeasible
  Graph endpoints entry capacity edgeLength)

private abbrev Inst := CapacitatedSpanningTreeInstance

/-! ### The local checks -/

open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

/-- Use the identity coloring to check an edge list, with the very same payload serving
both as the graph's edge list and as the color certificate. -/
private theorem simple_iff {N E : Bits} {n : ℕ} {es : List (ℕ × ℕ)}
    (hn : bitDecode N = some n) (he : bitDecode E = some es) :
    gcCheck (delimit N ++ (delimit E ++ N)) E = true ↔ GraphColoring.WellFormed (n, es, n) := by
  have hi : bitDecode (delimit N ++ (delimit E ++ N)) = some (n, es, n) := by
    simp [bitDecode_prod_eq, hn, he]
  simp only [gcCheck, hi, he]
  refine ⟨fun hok => (GraphColoring.Verification.sound hok).1, fun hw => ?_⟩
  have hr := GraphColoring.Verification.recs_map es id
  rw [List.map_id] at hr
  simp only [GraphColoring.Verification.ok, hr, beq_self_eq_true, bne_iff_ne,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, true_and, List.all_eq_true,
    List.forall_mem_map, GraphColoring.Verification.single_iff,
    GraphColoring.Verification.allPairs_iff, List.pairwise_map, id_eq]
  refine ⟨⟨em _, fun e he => ?_⟩, hw.1.pairwise_of_forall_ne fun e he f hf hne => ?_⟩
  · obtain ⟨hu, hv, hd, -⟩ := hw.2 e he
    exact ⟨hu, hv, hu, hv, hd, hd⟩
  · rw [GraphColoring.Verification.pairOk_iff]
    exact ⟨fun t => hne (Prod.ext t.1 t.2), fun t => (hw.2 e he).2.2.2
      (by rw [show (e.2, e.1) = f from Prod.ext t.2 t.1]; exact hf), id, id, id, id⟩

/-- The endpoint projection, oriented tree edges, ranks, branches and a SUBSET SUM instance
(total, list of addends). -/
private abbrev Cert := List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ × List (List ℕ) × ℕ × List ℕ

private def priced (i : Inst) (e : ℕ × ℕ) (w : ℕ) : Prop :=
  ∃ t ∈ i.2.1, ((e.1 = t.1 ∧ e.2 = t.2.1) ∨ (e.1 = t.2.1 ∧ e.2 = t.1)) ∧ w = t.2.2.2

/-- For a child-parent pair, check the child's requirement, strict descent, branch membership,
branch agreement up to the root and uniqueness of the parent. -/
private def stepOK (i : Inst) (c : Cert) (e : ℕ × ℕ) : Prop :=
  e.1 ≠ i.2.2.1 ∧ i.2.2.2.1.getD e.1 0 = 1 ∧
  c.2.2.1.getD e.2 0 < c.2.2.1.getD e.1 0 ∧
  (c.2.2.2.1.getD e.1 []).length ≤ 3 ∧ (∃ v ∈ c.2.2.2.1.getD e.1 [], v = e.1) ∧
  (e.2 = i.2.2.1 ∨ List.Forall₂ (· = ·) (c.2.2.2.1.getD e.1 []) (c.2.2.2.1.getD e.2 [])) ∧
  ∀ f ∈ c.2.1, e.1 ≠ f.1 ∨ e.2 = f.2

private def localOK (i : Inst) (c : Cert) : Prop :=
  i.2.2.1 < i.1 ∧ i.2.2.2.1.length = i.1 ∧
  GraphColoring.WellFormed (i.1, c.1, i.1) ∧
  List.Forall₂ (fun t e => (t.1 = e.1 ∧ t.2.1 = e.2) ∧ t.2.2.1 = 3) i.2.1 c.1 ∧
  GraphColoring.WellFormed (i.1, c.2.1, i.1) ∧ c.2.1.length + 1 = i.1 ∧
  (∀ e ∈ c.2.1, stepOK i c e) ∧ List.Forall₂ (priced i) c.2.1 c.2.2.2.2.2 ∧
  ¬i.2.2.2.2 < c.2.2.2.2.1

/-! ### Passing between list entries and undirected edges -/

open Cslib.Complexity.Karp (edgeGraph)

private def cost (i : Inst) (e : ℕ × ℕ) : ℕ :=
  ((i.2.1.find? fun t => s(e.1, e.2) = s(t.1, t.2.1)).map fun t => t.2.2.2).getD 0

private theorem record_iff {i : Inst} (hw : WellFormed i) (u v : Fin i.1) (w : ℕ) :
    priced i (u.val, v.val) w ↔ (Graph i).Adj u v ∧ edgeLength i s(u, v) = w := by
  have hwf := hw.1.1
  let P : ℕ × ℕ × ℕ × ℕ → Bool := fun t => decide (s(u.val, v.val) = s(t.1, t.2.1))
  have hex : (Graph i).Adj u v ↔ (i.2.1.find? P).isSome := by
    rw [Graph, edgeGraph, fromRel_adj, List.find?_isSome]
    constructor
    · rintro ⟨-, h | h⟩
      all_goals
        obtain ⟨t, ht, e⟩ := List.mem_map.mp h
        refine ⟨t, ht, ?_⟩
        simp only [Prod.mk.injEq] at e
        simp [P, e]
    · rintro ⟨t, ht, he⟩
      have hm : (t.1, t.2.1) ∈ endpoints i := List.mem_map_of_mem ht
      have hd := (hwf.2 _ hm).2.2.1
      rcases Sym2.eq_iff.mp (of_decide_eq_true he) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨fun h => hd (h₁.symm.trans ((congrArg Fin.val h).trans h₂)),
          Or.inl (by rwa [h₁, h₂])⟩
      · exact ⟨fun h => hd (h₂.symm.trans ((congrArg Fin.val h.symm).trans h₁)),
          Or.inr (by rwa [h₁, h₂])⟩
  rw [hex]
  change _ ↔ _ ∧ ((i.2.1.find? P).map fun t => t.2.2.2).getD 0 = w
  cases he : i.2.1.find? P with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_and, iff_false]
    rintro ⟨t, ht, h, -⟩
    exact List.find?_eq_none.mp he t ht (decide_eq_true (Sym2.eq_iff.mpr h))
  | some t =>
    have ht := List.mem_of_find?_eq_some he
    have hpt := List.find?_some he
    have hp : s(u.val, v.val) = s(t.1, t.2.1) := of_decide_eq_true hpt
    constructor
    · rintro ⟨a, ha, h, rfl⟩
      have heq : t = a := by
        rcases Sym2.eq_iff.mp (hp.symm.trans (Sym2.eq_iff.mpr h)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact List.inj_on_of_nodup_map hwf.1 ht ha (Prod.ext h₁ h₂)
        · have hm : (t.1, t.2.1) ∈ endpoints i := List.mem_map_of_mem ht
          exact False.elim ((hwf.2 _ hm).2.2.2 (by rw [h₁, h₂]; exact List.mem_map_of_mem ha))
      exact ⟨rfl, by subst a; rfl⟩
    · rintro ⟨-, rfl⟩
      exact ⟨t, ht, Sym2.eq_iff.mp hp, rfl⟩

private theorem cap_three {i : Inst} (hw : WellFormed i) {e : Sym2 (Fin i.1)}
    (he : e ∈ (Graph i).edgeSet) : capacity i e = 3 := by
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨t, ht, hp, -⟩ := (record_iff hw u v _).mpr ⟨he, rfl⟩
    unfold capacity
    cases h : entry i s(u, v) with
    | none => exact False.elim (List.find?_eq_none.mp h t ht (decide_eq_true (Sym2.eq_iff.mpr hp)))
    | some a => exact hw.2.1 a (List.mem_of_find?_eq_some h)

open Classical in
/-- Summing over a simple list counts each undirected edge once. -/
private theorem edge_sum {n : ℕ} {es : List (ℕ × ℕ)} (hs : GraphColoring.WellFormed (n, es, n))
    (f : (ℕ × ℕ) → ℕ) (g : Sym2 (Fin n) → ℕ)
    (h : ∀ u v : Fin n, (u.val, v.val) ∈ es → f (u.val, v.val) = g s(u, v)) :
    (es.map f).sum = ∑ e ∈ (edgeGraph n es).edgeFinset, g e := by
  classical
  rw [← List.sum_toFinset f hs.1]
  have bd := fun e (he : e ∈ es.toFinset) => hs.2 e (List.mem_toFinset.mp he)
  refine Finset.sum_bij (fun e he => s((⟨e.1, (bd e he).1⟩ : Fin n), ⟨e.2, (bd e he).2.1⟩))
    (fun e he => ?_) (fun e he t ht heq => ?_) (fun e he => ?_) (fun e he =>
      h ⟨e.1, (bd e he).1⟩ ⟨e.2, (bd e he).2.1⟩ (List.mem_toFinset.mp he))
  · rw [mem_edgeFinset, mem_edgeSet, edgeGraph, fromRel_adj]
    exact ⟨fun heq => (bd e he).2.2.1 (congrArg Fin.val heq), Or.inl (List.mem_toFinset.mp he)⟩
  · simp only [Sym2.eq_iff, Fin.mk.injEq] at heq
    rcases heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · exact False.elim ((bd e he).2.2.2 (by rw [h₁, h₂]; exact List.mem_toFinset.mp ht))
  · induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, edgeGraph, fromRel_adj] at he
      rcases he.2 with hm | hm
      · exact ⟨(u.val, v.val), List.mem_toFinset.mpr hm, rfl⟩
      · exact ⟨(v.val, u.val), List.mem_toFinset.mpr hm, Sym2.eq_swap⟩

/-! ### Capacity and branches -/

open Classical in
private noncomputable def users {n : ℕ} (T : SimpleGraph (Fin n)) (r : Fin n) (e : Sym2 (Fin n)) :=
  Finset.univ.filter fun u => ∃ p : T.Walk u r, p.IsPath ∧ e ∈ p.edges

private theorem off_root {n : ℕ} {T : SimpleGraph (Fin n)} {r u : Fin n} {e : Sym2 (Fin n)}
    (hu : u ∈ users T r e) : u ≠ r := by
  classical
  obtain ⟨p, hp, he⟩ := (Finset.mem_filter.mp hu).2
  clear hu
  intro h
  rw [Walk.edges_eq_nil.mpr (hp.nil_iff_eq.mpr h)] at he
  contradiction

private theorem unit_sum {i : Inst} (hw : WellFormed i) (T : SimpleGraph (Fin i.1))
    (e : Sym2 (Fin i.1)) (hr : i.2.2.1 < i.1) :
    ∑ u ∈ users T ⟨i.2.2.1, hr⟩ e, i.2.2.2.1.getD u 0 = (users T ⟨i.2.2.1, hr⟩ e).card := by
  rw [Finset.sum_const_nat (s := users T ⟨i.2.2.1, hr⟩ e) (m := 1)
    (f := fun u => i.2.2.2.1.getD u 0) (fun u hu => hw.2.2 u u.2 fun h => off_root hu (Fin.ext h)),
    Nat.mul_one]

/-- Along a simple path ending at the root, the nonroot vertices have one label. -/
private theorem same_label {n : ℕ} {T : SimpleGraph (Fin n)} {r : Fin n} (L : Fin n → List ℕ)
    (hl : ∀ u v, T.Adj u v → u ≠ r → v ≠ r → L u = L v)
    {x y : Fin n} (hx : x ≠ r) {u : Fin n} (hu : u ∈ users T r s(x, y)) : L u = L x := by
  classical
  obtain ⟨p, hp, he⟩ := (Finset.mem_filter.mp hu).2
  clear hu
  induction p with
  | nil => simp at he
  | @cons a b c h p ih =>
    have ha : a ≠ c := fun e => Walk.not_nil_cons (hp.nil_iff_eq.mpr e)
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rfl
      · exact hl _ _ h ha hx
    · have hb : b ≠ c := by
        intro e
        rw [Walk.edges_eq_nil.mpr (hp.of_cons.nil_iff_eq.mpr e)] at he
        contradiction
      exact (hl _ _ h ha hb).trans (ih hl hx hp.of_cons he)

private theorem branch_bound {n : ℕ} {T : SimpleGraph (Fin n)} {r : Fin n} (L : Fin n → List ℕ)
    (hb : ∀ u, u ≠ r → (L u).length ≤ 3 ∧ u.val ∈ L u)
    (hl : ∀ u v, T.Adj u v → u ≠ r → v ≠ r → L u = L v)
    (e : Sym2 (Fin n)) (he : e ∈ T.edgeSet) : (users T r e).card ≤ 3 := by
  have aux (x y : Fin n) (hx : x ≠ r) : (users T r s(x, y)).card ≤ 3 := by
    apply le_trans _ (hb x hx).1
    refine le_trans ?_ (List.toFinset_card_le (L x))
    refine Finset.card_le_card_of_injOn Fin.val (fun u hu => ?_) Fin.val_injective.injOn
    exact List.mem_toFinset.mpr (same_label L hl hx hu ▸ (hb u (off_root hu)).2)
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hx : x = r
    · rw [Sym2.eq_swap]
      exact aux _ _ fun hy => (show T.Adj x y from he).ne (hx.trans hy.symm)
    · exact aux _ _ hx

/-- A shortest path determines the branch by its final edge. A step towards the root preserves
that edge unless it ends at the root itself. -/
private theorem branches {n : ℕ} {T : SimpleGraph (Fin n)} (ht : T.IsTree) (r : Fin n)
    (hc : ∀ e ∈ T.edgeSet, (users T r e).card ≤ 3) :
    ∃ L : Fin n → List ℕ, (∀ u, (L u).length ≤ 3 ∧ ∀ v ∈ L u, v < n) ∧
      (∀ u, u ≠ r → u.val ∈ L u) ∧
      ∀ u v, T.Adj u v → T.dist r v + 1 = T.dist r u → v ≠ r → L u = L v := by
  classical
  choose p hp using fun u => ht.connected.exists_walk_length_eq_dist u r
  have hn (u) (hu : u ≠ r) : (p u).edges ≠ [] := fun h => hu
    (((p u).isPath_of_length_eq_dist (hp u)).nil_iff_eq.mp (Walk.edges_eq_nil.mp h))
  let group (e) := (users T r e).toList.map Fin.val
  let L (u) := if hu : u ≠ r then group ((p u).edges.getLast (hn u hu)) else []
  refine ⟨L, fun u => ?_, fun u hu => ?_, fun u v h hd hv => ?_⟩
  · unfold L
    split
    · rename_i hu
      refine ⟨by simpa [group] using hc _ ((p u).edges_subset_edgeSet (List.getLast_mem (hn u hu))),
        fun v hv => ?_⟩
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
      exact w.2
    · simp
  · rw [show L u = _ from dite_eq_left hu]
    exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, p u, (p u).isPath_of_length_eq_dist (hp u), List.getLast_mem _⟩))
  · have hu : u ≠ r := by rintro rfl; simp at hd
    have he : p u = Walk.cons h (p v) := by
      apply (ht.existsUnique_path u r).unique ((p u).isPath_of_length_eq_dist (hp u))
      apply Walk.isPath_of_length_eq_dist
      rw [Walk.length_cons, hp, dist_comm (u := v), dist_comm (u := u), hd]
    unfold L
    rw [dite_eq_left hu, dite_eq_left hv]
    congr 1
    generalize_proofs
    simp only [he, Walk.edges_cons, List.getLast_cons (hn v hv)]

/-! ### Soundness -/

/-- Every nonroot vertex has a parent: the keys are distinct and exhaust the vertex set once
we add the root. -/
private theorem covers {i : Inst} {c : Cert} (h : localOK i c) (u : Fin i.1)
    (hu : u.val ≠ i.2.2.1) : ∃ v : Fin i.1, (u.val, v.val) ∈ c.2.1 := by
  obtain ⟨hr, -, -, -, hs, hn, ht, -⟩ := h
  let keys := i.2.2.1 :: c.2.1.map Prod.fst
  have hnd : keys.Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, hs.1.map_on fun e he f hf heq => ?_⟩
    · obtain ⟨e, he, h⟩ := List.mem_map.mp hm
      exact (ht e he).1 h
    · exact Prod.ext heq (((ht e he).2.2.2.2.2.2 f hf).resolve_left (not_not.mpr heq))
  have hsub : keys ⊆ List.range i.1 := by
    intro a ha
    apply List.mem_range.mpr
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact (hs.2 _ he).1
  have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp [keys, hn])
  have hm := (List.mem_cons.mp (hperm.mem_iff.mpr (List.mem_range.mpr u.2))).resolve_left hu
  obtain ⟨⟨a, b⟩, hab, he⟩ := List.mem_map.mp hm
  exact ⟨⟨b, (hs.2 _ hab).2.1⟩, by rw [← he]; exact hab⟩

private theorem isTree {i : Inst} {c : Cert} (h : localOK i c) :
    (edgeGraph i.1 c.2.1).IsTree := by
  classical
  have hc₀ := h
  obtain ⟨hr, -, -, -, hs, hn, ht, -⟩ := hc₀
  let r : Fin i.1 := ⟨i.2.2.1, hr⟩
  let d (u : Fin i.1) := c.2.2.1.getD u 0
  let T := edgeGraph i.1 c.2.1
  have reach (u : Fin i.1) : T.Reachable u r := by
    induction u using (measure d).wf.induction with
    | h u ih =>
      by_cases he : u = r
      · subst u; exact Reachable.rfl
      obtain ⟨v, hv⟩ := covers h u (fun e => he (Fin.ext e))
      have hadj : T.Adj u v := by
        unfold T
        rw [edgeGraph, fromRel_adj]
        exact ⟨fun e => (hs.2 _ hv).2.2.1 (congrArg Fin.val e), Or.inl hv⟩
      exact hadj.reachable.trans (ih v (ht _ hv).2.2.1)
  have : Nonempty (Fin i.1) := ⟨r⟩
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun u v => (reach u).trans (reach v).symm⟩, ?_⟩
  have hc := edge_sum hs (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [List.map_const', List.sum_const_nat, Nat.mul_one, Finset.sum_const, smul_eq_mul] at hc
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← hc, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact hn

private theorem sound {i : Inst} {c : Cert} (h : localOK i c)
    (hsum : c.2.2.2.2.2.sum = c.2.2.2.2.1) : WellFormed i ∧ CapacitatedSpanningTreeFeasible i := by
  classical
  have hc₀ := h
  obtain ⟨hr, hl, hg, hp, hs, -, ht, hw, hb⟩ := hc₀
  have he : endpoints i = c.1 := by
    rw [← List.forall₂_eq_eq_eq, endpoints, List.forall₂_map_left_iff]
    exact hp.imp fun _ _ h => Prod.ext h.1.1 h.1.2
  have wf : WellFormed i := by
    refine ⟨⟨by rw [he]; exact hg, hr, hl⟩, fun t hm => ?_, fun v hv hne => ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm
      exact (hp.get j.2 (hp.length_eq ▸ j.2)).2
    · obtain ⟨w, hw⟩ := covers h ⟨v, hv⟩ hne
      exact (ht _ hw).2.1
  let T := edgeGraph i.1 c.2.1
  have adj (u v : Fin i.1) (hm : (u.val, v.val) ∈ c.2.1) : (Graph i).Adj u v := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
    have charge := hw.get j.2 (hw.length_eq ▸ j.2)
    rw [show c.2.1.get ⟨j.val, j.2⟩ = (u.val, v.val) from hj] at charge
    exact ((record_iff wf _ _ _).mp charge).1
  have hsub : T ≤ Graph i := by
    intro u v huv
    rcases huv.2 with hm | hm
    · exact adj u v hm
    · exact (adj v u hm).symm
  refine ⟨wf, hr, T, hsub, isTree h, ?_, ?_⟩
  · have hw' : c.2.1.map (cost i) = c.2.2.2.2.2 := by
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
      rw [List.forall₂_iff_zip]
      refine ⟨hw.length_eq, fun {e w} hm => ?_⟩
      have he := hs.2 e (List.of_mem_zip hm).1
      exact ((record_iff wf ⟨e.1, he.1⟩ ⟨e.2, he.2.1⟩ w).mp
        ((List.forall₂_iff_zip.mp hw).2 hm)).2
    exact (edge_sum hs (cost i) (edgeLength i) (fun _ _ _ => rfl)).symm.le.trans
      (by rw [hw', hsum]; exact not_lt.mp hb)
  · intro e he
    rw [cap_three wf (edgeSet_mono hsub he)]
    let r : Fin i.1 := ⟨i.2.2.1, hr⟩
    let L (u : Fin i.1) := c.2.2.2.1.getD u []
    refine (unit_sum wf T e hr).le.trans (branch_bound (r := r) L ?_ ?_ _ he)
    · intro u hu
      obtain ⟨v, hv⟩ := covers h u (fun e => hu (Fin.ext e))
      have hk := (ht _ hv).2.2.2
      exact ⟨hk.1, by simpa [L] using hk.2.1⟩
    · have same (u v : Fin i.1) (hm : (u.val, v.val) ∈ c.2.1) (hv : v ≠ r) : L u = L v := by
        rw [← List.forall₂_eq_eq_eq]
        exact (ht _ hm).2.2.2.2.2.1.resolve_left fun e => hv (Fin.ext e)
      intro u v huv hu hv
      rcases huv.2 with hm | hm
      · exact same _ _ hm hv
      · exact (same _ _ hm hu).symm

/-! ### Constructing a short certificate -/

private theorem groups_length {n : ℕ} (L : Fin n → List ℕ)
    (hb : ∀ u, (L u).length ≤ 3 ∧ ∀ v ∈ L u, v < n) :
    (bitEncode (List.ofFn L)).length ≤ n * (6 * (2 * n + 1) + 1) := by
  have hs (u : Fin n) : (bitEncode (L u)).length ≤ 3 * (2 * n + 1) := by
    refine (list_nat_encode_length_le _ n (fun v hv => ?_)).trans
      (Nat.mul_le_mul_right _ (hb u).1)
    exact Nat.size_le.mpr (((hb u).2 v hv).trans Nat.lt_two_pow_self)
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_def,
    List.length_flatten, List.map_map, List.map_ofFn, List.sum_ofFn]
  refine le_trans (Finset.sum_le_sum (g := fun _ => 6 * (2 * n + 1) + 1) (fun u _ => ?_)) ?_
  · simp only [Function.comp_apply, length_delimit]
    have := hs u
    omega
  · simp

/-- The requirement list bounds the number of vertices even for binary input. Branch lists
have at most three entries. The costs and their total may be large, but each has at most as
many binary digits as the budget, whose raw field may be noncanonical. -/
private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (p : List (ℕ × ℕ)) (hp : GraphColoring.WellFormed (i.1, p, i.1)) (hn : p.length + 1 = i.1)
    (d : Fin i.1 → ℕ) (hd : ∀ u, d u < i.1) (L : Fin i.1 → List ℕ)
    (hL : ∀ u, (L u).length ≤ 3 ∧ ∀ v ∈ L u, v < i.1) (w : List ℕ) (hl : w.length = p.length)
    (hb : w.sum ≤ i.2.2.2.2) :
    (bitEncode (endpoints i, p, List.ofFn d, List.ofFn L, w.sum, w)).length ≤
      100 * (x.length + 1) ^ 2 := by
  obtain ⟨_, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, h₂⟩ := decode_pair_fields h₁
  obtain ⟨_, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hr, hB⟩ := decode_pair_fields h₃
  have hn' : i.1 ≤ x.length := by
    have := decoded_list_length_le hr
    rw [hw.1.2.2] at this
    have := length_frames x
    have := length_frames (afterFrame x)
    have := length_frames (afterFrame (afterFrame x))
    have := length_frames (afterFrame (afterFrame (afterFrame x)))
    omega
  have he' : (endpoints i).length ≤ x.length := by
    rw [endpoints, List.length_map]
    refine (decoded_list_length_le he).trans ?_
    have := length_frames x
    have := length_frames (afterFrame x)
    omega
  have hs : w.sum.size ≤ x.length + 1 := by
    refine (Nat.size_le_size hb).trans ?_
    rw [← show decodeNat _ = i.2.2.2.2 from Option.some.inj hB,
      ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
      (Nat.add_le_add_right ((length_afterFrame_le _).trans ((length_afterFrame_le _).trans
        ((length_afterFrame_le _).trans (length_afterFrame_le _)))) 1)
  have ha := GraphColoring.Verification.witness_length_le (endpoints i) i.1 fun e h =>
    ⟨(hw.1.1.2 _ h).1, (hw.1.1.2 _ h).2.1⟩
  have ht := GraphColoring.Verification.witness_length_le p i.1 fun e h =>
    ⟨(hp.2 _ h).1, (hp.2 _ h).2.1⟩
  have hd' := bounded_nat_list_encode_length_le (List.ofFn d) i.1 (by simp) fun a h => by
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp h
    exact hd u
  have hg := groups_length L hL
  have hw' := list_nat_encode_length_le w (x.length + 1) fun a h =>
    (Nat.size_le_size (List.le_sum_of_mem h)).trans hs
  have pair {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (a : A) (b : B) :
      (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
    change (delimit (bitEncode a) ++ bitEncode b).length = _
    rw [List.length_append, length_delimit]
  simp only [pair, BinaryNatEncoding.length_bitEncode]
  have hp' : p.length ≤ x.length := by omega
  have hwl : w.length ≤ x.length := by omega
  have aa := ha.trans (Nat.mul_le_mul he' (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hn') 3))
  have at' := ht.trans (Nat.mul_le_mul hp' (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hn') 3))
  have aw := hw'.trans (Nat.mul_le_mul_right _ hwl)
  nlinarith [Nat.mul_le_mul hn' hn']

/-- Orient each tree edge towards the root. Depth is the ordinary graph distance. -/
private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : CapacitatedSpanningTreeFeasible i) :
    ∃ c : Cert, localOK i c ∧ c.2.2.2.2.2.sum = c.2.2.2.2.1 ∧
      (bitEncode c).length ≤ 100 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨hr, T, hsub, ht, hsum, hc⟩ := hf
  let r : Fin i.1 := ⟨i.2.2.1, hr⟩
  let d := T.dist r
  have hd (u) : d u < i.1 := by
    obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist r u
    simpa [d, hq] using (q.isPath_of_length_eq_dist hq).length_lt
  obtain ⟨L, hL, hm, heq⟩ := branches ht r (fun e he => by
    rw [← unit_sum hw T e hr, ← cap_three hw (edgeSet_mono hsub he)]
    exact hc e he)
  have parent (u : Fin i.1) : ∃ v, u ≠ r → T.Adj u v ∧ d v + 1 = d u := by
    by_cases hu : u = r
    · exact ⟨r, fun h => False.elim (h hu)⟩
    obtain ⟨v, hv⟩ := exists_parent ht.connected hu
    exact ⟨v, fun _ => hv⟩
  choose f h using parent
  let R := Finset.univ.erase r
  let P := R.toList.map fun u => (u.val, (f u).val)
  have mem (u : Fin i.1) : u ∈ R.toList ↔ u ≠ r := by simp [R]
  have hp : GraphColoring.WellFormed (i.1, P, i.1) := by
    refine ⟨R.nodup_toList.map (fun a b e => Fin.ext (congrArg Prod.fst e)), ?_⟩
    intro e he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    obtain ⟨ha, hd⟩ := h u ((mem u).mp hu)
    refine ⟨u.2, (f u).2, fun e => ha.ne (Fin.ext e), fun hr => ?_⟩
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hr
    have hv' := (h v ((mem v).mp hv)).2
    rw [show f v = u from Fin.ext (congrArg Prod.snd he),
      show v = f u from Fin.ext (congrArg Prod.fst he)] at hv'
    omega
  have hn : P.length + 1 = i.1 := by
    simpa [P, R] using Finset.card_erase_add_one (Finset.mem_univ r)
  have adj (u v : Fin i.1) (he : (u.val, v.val) ∈ P) : T.Adj u v := by
    obtain ⟨a, ha, he⟩ := List.mem_map.mp he
    rw [← show a = u from Fin.ext (congrArg Prod.fst he),
      ← show f a = v from Fin.ext (congrArg Prod.snd he)]
    exact (h a ((mem a).mp ha)).1
  have hle : edgeGraph i.1 P ≤ T := by
    intro u v huv
    rcases huv.2 with he | he
    · exact adj _ _ he
    · exact (adj _ _ he).symm
  let W := P.map (cost i)
  have hb : W.sum ≤ i.2.2.2.2 := by
    unfold W
    rw [edge_sum hp _ (edgeLength i) (fun _ _ _ => rfl)]
    exact (Finset.sum_le_sum_of_subset (edgeFinset_mono hle)).trans hsum
  refine ⟨(endpoints i, P, List.ofFn d, List.ofFn L, W.sum, W), ?_, rfl,
    short hx hw P hp hn d hd L hL W (List.length_map _) hb⟩
  refine ⟨hr, hw.1.2.2, hw.1.1, ?_, hp, hn, ?_, ?_, not_lt.mpr hb⟩
  · rw [endpoints, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun t ht => ⟨⟨rfl, rfl⟩, hw.2.1 t ht⟩
  · intro e he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    have hu' := (mem u).mp hu
    have hne : u.val ≠ i.2.2.1 := fun e => hu' (Fin.ext e)
    have hstep := h u hu'
    simp only [stepOK, List.forall₂_eq_eq_eq]
    simp only [List.getD_eq_getElem _ _ (show u.val < (List.ofFn d).length by simp),
      List.getD_eq_getElem _ _ (show (f u).val < (List.ofFn d).length by simp),
      List.getD_eq_getElem _ _ (show u.val < (List.ofFn L).length by simp),
      List.getD_eq_getElem _ _ (show (f u).val < (List.ofFn L).length by simp), List.getElem_ofFn]
    refine ⟨hne, hw.2.2 _ u.2 hne, Nat.lt_of_succ_le hstep.2.le, (hL u).1,
      ⟨u.val, hm u hu', rfl⟩, ?_, ?_⟩
    · by_cases hv : f u = r
      · exact Or.inl (congrArg Fin.val hv)
      · exact Or.inr (heq u (f u) hstep.1 hstep.2 hv)
    · intro e he
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
      exact or_iff_not_imp_left.mpr fun h => congrArg (fun u => (f u).val)
        (Fin.ext (not_not.mp h))
  · change List.Forall₂ (priced i) P (P.map (cost i))
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro e he
    have bd := hp.2 e he
    exact (record_iff hw ⟨e.1, bd.1⟩ ⟨e.2, bd.2.1⟩ _).mpr ⟨hsub (adj _ _ he), rfl⟩

/-! ### Checking the bill and combining the checks -/

open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck decodeSS decodeSS_eq_some ssCheck_encode)

/-- A bit for every bit of the bill gives at least one selection bit per summand. -/
private def paid (b : Bits) : Bool := ssCheck b (List.replicate b.length true)

private theorem polyPaid : IsPolyTime paid := by
  let step (_ : Unit) (_ : Bool) := ((), [true])
  have mask : scan step (fun _ => []) () = fun b : Bits => List.replicate b.length true := by
    funext b
    induction b <;> simp_all [scan, step, List.replicate_succ]
  have hm := polyScan step (fun _ => []) ()
  rw [mask] at hm
  exact (polyPair (f := id) ⟨Turing.idComputableInPolyTime bitEncode⟩ hm).comp isPolyTime_ssCheck

/-- A passing bill has the canonical form with the precise sum, not just a decodable total. -/
private theorem paid_spec (z : Bits) : paid z = true ↔ ∃ l : List ℕ, z = bitEncode (l.sum, l) := by
  have canonical (l : List ℕ) (t : ℕ) : encodeSS l t = bitEncode (t, l) := by
    change _ = delimit (encodeNat t) ++ bitEncode l
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
    rfl
  have mask (l : List ℕ) (t : ℕ) : l.length ≤ (encodeSS l t).length := by
    rw [encodeSS, List.length_append]
    exact (Cslib.Complexity.Karp.SSVerify.length_le_flatMap l).trans (Nat.le_add_left _ _)
  constructor
  · intro h
    cases hd : decodeSS z with
    | none => simp [paid, ssCheck, hd] at h
    | some q =>
      obtain ⟨l, t⟩ := q
      rw [decodeSS_eq_some] at hd
      subst z
      rw [paid, ssCheck_encode, Cslib.Complexity.SSVerifierSum.pick_all _ _ (mask l t)] at h
      exact ⟨l, by rw [h, canonical]⟩
  · rintro ⟨l, rfl⟩
    rw [← canonical, paid, ssCheck_encode,
      Cslib.Complexity.SSVerifierSum.pick_all _ _ (mask l l.sum)]

/-- Dropping the four table frames leaves the bill (total and addends). -/
private theorem decode_bill {w : Bits} {c : Cert} (hw : bitDecode w = some c) :
    bitDecode (afterFrame^[4] w) = some c.2.2.2.2 :=
  (decode_pair_fields (decode_pair_fields (decode_pair_fields (decode_pair_fields hw).2).2).2).2

private theorem encode_bill (c : Cert) : afterFrame^[4] (bitEncode c) = bitEncode c.2.2.2.2 := by
  have pair {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (x : A × B) :
      afterFrame (bitEncode x) = bitEncode x.2 := afterFrame_delimit _ _
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, pair]

/-! ### Reading the certificate directly with the public frame loops

`allF` iterates over child-parent pairs, `all2` pairs edges with their projections or costs,
and `anyF` searches the original edge list. The input need not be canonically encoded, so
we compare decoded naturals rather than their bit representations.
-/

open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)

/-- The context consists of the input and certificate. Each step reads the requirement,
rank and branch tables at the child and, where needed, at its parent. -/
private def parentTest (ctx e : Bits) : Bool :=
  let input := afterFrame (afterFrame (firstFrame ctx))
  let r := firstFrame input
  let req := firstFrame (afterFrame input)
  let tree := afterFrame (afterFrame ctx)
  let ranks := firstFrame (afterFrame tree)
  let labels := firstFrame (afterFrame (afterFrame tree))
  let u := firstFrame e
  let v := afterFrame e
  let group := frameAt u labels
  !decide (decodeNat u = decodeNat r) &&
    decide (decodeNat (frameAt u req) = decodeNat (encodeNat 1)) &&
    decide (decodeNat (frameAt v ranks) < decodeNat (frameAt u ranks)) &&
    !frameLt (encodeNat 3) group && natMemRaw group u &&
    (decide (decodeNat v = decodeNat r) ||
      all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] group (frameAt v labels)) &&
    allF (fun a b => !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
      decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))) e (firstFrame tree)

private theorem polyParentTest :
    IsPolyTime fun s => parentTest (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have R := polyAfterFrame
  have input := ((F.comp F).comp R).comp R
  have root := input.comp F
  have tree := (F.comp R).comp R
  have ranks := (tree.comp R).comp F
  have labels := ((tree.comp R).comp R).comp F
  have u := R.comp F
  have v := R.comp R
  have group := polyFrameAt u labels
  have same := polyAll2 (P := fun _ a b => decide (decodeNat a = decodeNat b))
    (polyNatEq u v) (polyConst []) group (polyFrameAt v labels)
  have unique := polyAllF (P := fun a b =>
      !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
        decide (decodeNat (afterFrame a) = decodeNat (afterFrame b)))
    (combine Bool.or (polyNotB (polyNatEq (F.comp F) u)) (polyNatEq (F.comp R) v))
    R (tree.comp F)
  have child := combine Bool.and (polyNotB (polyNatEq u root))
    (polyNatEq (polyFrameAt u ((input.comp R).comp F)) (polyConst (encodeNat 1)))
  have descent := combine Bool.and child (polyNatLt (polyFrameAt v ranks) (polyFrameAt u ranks))
  have small := combine Bool.and descent (polyNotB (polyFrameLt (polyConst (encodeNat 3)) group))
  exact combine Bool.and (combine Bool.and (combine Bool.and small (polyNatMemRaw group u))
    (combine Bool.or (polyNatEq v root) same)) unique

open Classical in
private theorem parentTest_eq {x w e : Bits} {i : Inst} {c : Cert} {p : ℕ × ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) (he : bitDecode e = some p) :
    parentTest (delimit x ++ w) e = decide (stepOK i c p) := by
  -- In each of these tables the default value (zero or the empty list) decodes from [].
  have atIndex {A : Type} [BitstringEncoding A] {raw : Bits} {l : List A}
      (hl : bitDecode raw = some l) (j : Bits) {d : A} (hd : bitDecode [] = some d) :
      bitDecode (frameAt j raw) = some (l.getD (decodeNat j) d) := by
    by_cases hj : decodeNat j < l.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact frameAt_decode hl hj
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hl
    have hlen := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    rw [frameAt, hb, List.getD_eq_default _ _ (not_lt.mp hj)]
    simpa only [List.getD_eq_default _ _ (show bs.length ≤ decodeNat j by omega)] using hd
  obtain ⟨hr, ht⟩ := decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2
  have hreq := (decode_pair_fields ht).1
  obtain ⟨hp, hrest⟩ := decode_pair_fields (decode_pair_fields hw).2
  obtain ⟨hd, hb⟩ := decode_pair_fields hrest
  have hl := (decode_pair_fields hb).1
  have lu := atIndex hl (firstFrame e) (d := []) rfl
  have lv := atIndex hl (afterFrame e) (d := []) rfl
  have hsame := all2_decode (P := fun _ a b => decide (decodeNat a = decodeNat b))
    (Q := fun a b => decide (a = b)) (c := []) lu lv fun a b u v ha hb => by
      rw [Option.some.inj ha, Option.some.inj hb]
  have hu : decodeNat (firstFrame e) = p.1 := Option.some.inj (decode_pair_fields he).1
  have hv : decodeNat (afterFrame e) = p.2 := Option.some.inj (decode_pair_fields he).2
  have uniq := allF_decode (P := fun a b =>
      !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
        decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))) (c := e)
    (Q := fun f => decide (p.1 ≠ f.1 ∨ p.2 = f.2)) hp fun f q hq => by
      rw [hu, hv, Option.some.inj (decode_pair_fields hq).1,
        Option.some.inj (decode_pair_fields hq).2]
      simp
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [parentTest, firstFrame_delimit, afterFrame_delimit, hsame, uniq,
    frameLt_decode lu, natMemRaw_eq lu, Option.some.inj (atIndex hreq (firstFrame e) (d := 0) rfl),
    Option.some.inj (atIndex hd (firstFrame e) (d := 0) rfl),
    Option.some.inj (atIndex hd (afterFrame e) (d := 0) rfl), Option.some.inj hr, hu, hv]
  simp [stepOK, List.forall₂_iff_zip, Prod.forall, and_assoc]

/-- Check the two endpoints and the fixed capacity on the same input record. -/
private def projectionTest (_ctx t e : Bits) : Bool :=
  decide (decodeNat (firstFrame t) = decodeNat (firstFrame e)) &&
    decide (decodeNat (firstFrame (afterFrame t)) = decodeNat (afterFrame e)) &&
    decide (decodeNat (firstFrame (afterFrame (afterFrame t))) = decodeNat (encodeNat 3))

/-- The context packs a parent edge and its claimed cost. Accept either orientation. -/
private def priceTest (ctx t : Bits) : Bool :=
  let u := decodeNat (firstFrame (firstFrame ctx))
  let v := decodeNat (afterFrame (firstFrame ctx))
  let a := decodeNat (firstFrame t)
  let b := decodeNat (firstFrame (afterFrame t))
  ((decide (u = a) && decide (v = b)) || (decide (u = b) && decide (v = a))) &&
    decide (decodeNat (afterFrame ctx) = decodeNat (afterFrame (afterFrame (afterFrame t))))

open Classical in
private theorem priceTest_eq {ts e k : Bits} {i : Inst} {p : ℕ × ℕ} {m : ℕ}
    (ht : bitDecode ts = some i.2.1) (he : bitDecode e = some p) (hk : bitDecode k = some m) :
    anyF priceTest (delimit e ++ k) ts = decide (priced i p m) := by
  rw [anyF_decode (Q := fun t => decide (((p.1 = t.1 ∧ p.2 = t.2.1) ∨
    (p.1 = t.2.1 ∧ p.2 = t.1)) ∧ m = t.2.2.2)) ht]
  · rw [Bool.eq_iff_iff]
    simp [priced]
  · intro t a ha
    obtain ⟨hu, h₁⟩ := decode_pair_fields ha
    obtain ⟨hv, h₂⟩ := decode_pair_fields h₁
    simp only [priceTest, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
      Option.some.inj hv, Option.some.inj (decode_pair_fields h₂).2, Option.some.inj hk,
      Option.some.inj (decode_pair_fields he).1, Option.some.inj (decode_pair_fields he).2]
    simp

/-- Use each vertex as its own color to check simplicity of both edge lists. -/
private def treeTest (x w : Bits) : Bool :=
  let n := firstFrame x
  let ts := firstFrame (afterFrame x)
  let r := firstFrame (afterFrame (afterFrame x))
  let data := afterFrame (afterFrame (afterFrame x))
  let es := firstFrame w
  let ps := firstFrame (afterFrame w)
  let b := afterFrame^[4] w
  decide (decodeNat r < decodeNat n) && frameCountEq n (firstFrame data) &&
    gcCheck (delimit n ++ (delimit es ++ n)) es && all2 projectionTest [] ts es &&
    gcCheck (delimit n ++ (delimit ps ++ n)) ps &&
    frameCountEq n (delimit (bitEncode (0, 0)) ++ ps) &&
    allF parentTest (delimit x ++ w) ps &&
    all2 (fun l e k => anyF priceTest (delimit e ++ k) l) ts ps (afterFrame b) &&
    !decide (decodeNat (afterFrame data) < decodeNat (firstFrame b))

private theorem polyTreeTest {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun z => treeTest (X z) (W z) := by
  have F := polyFirstFrame
  have R := polyAfterFrame
  have n := hx.comp F
  have ts := (hx.comp R).comp F
  have top := (hx.comp R).comp R
  have es := hw.comp F
  have ps := (hw.comp R).comp F
  have b := (((hw.comp R).comp R).comp R).comp R
  have t := R.comp F
  have e := R.comp R
  have prj : IsPolyTime fun z => projectionTest (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) := combine Bool.and (combine Bool.and
    (polyNatEq (t.comp F) (e.comp F)) (polyNatEq ((t.comp R).comp F) (e.comp R)))
    (polyNatEq (((t.comp R).comp R).comp F) (polyConst (encodeNat 3)))
  have u := (F.comp F).comp F
  have v := (F.comp F).comp R
  have a := R.comp F
  have y := (R.comp R).comp F
  have cost : IsPolyTime fun z => priceTest (firstFrame z) (afterFrame z) :=
    combine Bool.and (combine Bool.or (combine Bool.and (polyNatEq u a) (polyNatEq v y))
      (combine Bool.and (polyNatEq u y) (polyNatEq v a)))
      (polyNatEq (F.comp R) (((R.comp R).comp R).comp R))
  have charges := polyAll2 (P := fun l e k => anyF priceTest (delimit e ++ k) l)
    (polyAnyF (P := priceTest) cost (polyPack t e) F) ts ps (b.comp R)
  have sz := combine Bool.and (polyNatLt (top.comp F) n) (polyFrameCountEq n ((top.comp R).comp F))
  have edges := combine Bool.and (combine Bool.and sz
    ((polyPair (polyPack n (polyPack es n)) es).comp isPolyTime_gcCheck))
    (polyAll2 (P := projectionTest) prj (polyConst []) ts es)
  have parents := combine Bool.and (combine Bool.and edges
    ((polyPair (polyPack n (polyPack ps n)) ps).comp isPolyTime_gcCheck))
    (polyFrameCountEq n (polyPack (polyConst (bitEncode (0, 0))) ps))
  have steps := polyAllF (P := parentTest) polyParentTest (polyPack hx hw) ps
  exact combine Bool.and (combine Bool.and (combine Bool.and parents steps) charges)
    (polyNotB (polyNatLt ((top.comp R).comp R) (b.comp F)))

private theorem treeTest_iff {x w : Bits} {i : Inst} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : treeTest x w = true ↔ localOK i c := by
  classical
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨ht, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hr, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hreq, hbound⟩ := decode_pair_fields h₃
  obtain ⟨he, h₄⟩ := decode_pair_fields hw
  have hp := (decode_pair_fields h₄).1
  obtain ⟨hs, hcost⟩ := decode_pair_fields (decode_bill hw)
  have proj := all2_decode (P := projectionTest) (c := [])
    (Q := fun t e => decide ((t.1 = e.1 ∧ t.2.1 = e.2) ∧ t.2.2.1 = 3)) ht he
    (fun t e a p ha h => by
      obtain ⟨hu, ha⟩ := decode_pair_fields ha
      obtain ⟨hv, ha⟩ := decode_pair_fields ha
      simp only [projectionTest, Option.some.inj hu, Option.some.inj hv,
        Option.some.inj (decode_pair_fields ha).1, Option.some.inj (decode_pair_fields h).1,
        Option.some.inj (decode_pair_fields h).2]
      simp)
  have charges := all2_decode (P := fun l e k => anyF priceTest (delimit e ++ k) l)
    (c := firstFrame (afterFrame x)) (Q := fun p m => decide (priced i p m)) hp hcost
    (fun _ _ _ _ h k => priceTest_eq ht h k)
  have steps := allF_decode (P := parentTest) (c := delimit x ++ w)
    (Q := fun p => decide (stepOK i c p)) hp (fun _ _ h => parentTest_eq hx hw h)
  have hc : bitDecode (delimit (bitEncode (0, 0)) ++ firstFrame (afterFrame w)) =
      some ((0, 0) :: c.2.1) := by simp [decode_list_delimit, hp]
  simp only [treeTest, proj, charges, steps, frameCountEq_decode hc, frameCountEq_decode hreq,
    Bool.and_eq_true, simple_iff hn he, simple_iff hn hp, Option.some.inj hr, Option.some.inj hn,
    Option.some.inj hbound, Option.some.inj hs]
  simp [localOK, List.forall₂_iff_zip, Prod.forall, and_assoc]

/-- Accept a tree certificate only after parsing the input and witness as one framed pair. -/
private def acceptsTree (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst × Cert) (delimit q.1 ++ q.2)).isSome &&
    treeTest q.1 q.2 && paid (afterFrame^[4] q.2)

private theorem polyAcceptsTree : IsPolyTime acceptsTree := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have e := polyDecodable_list (polyDecodable_prod n n)
  have hi : PolyDecodable Inst := polyDecodable_prod n (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n (polyDecodable_prod n n))))
    (polyDecodable_prod n (polyDecodable_prod l n)))
  have hc : PolyDecodable Cert := polyDecodable_prod e (polyDecodable_prod e
    (polyDecodable_prod l (polyDecodable_prod (polyDecodable_list l) (polyDecodable_prod n l))))
  have hb : IsPolyTime (afterFrame^[4]) :=
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have parse := polyDecodable_prod hi hc _ (polyPack x w)
  have h := combine Bool.and (combine Bool.and parse (polyTreeTest x w)) ((w.comp hb).comp polyPaid)
  refine polyFromRaw h fun q => ?_
  change acceptsTree (unframeBits (firstFrame (delimit (bitEncode q.1) ++ bitEncode q.2)),
    unframeBits (afterFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) = acceptsTree q
  simp [unframeBits_encode]

/-- **CAPACITATED SPANNING TREE with all requirements 1 and all capacities 3 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem capacitatedSpanningTreeUnitRequirementsCapacityThree_mem_NP :
    capacitatedSpanningTreeUnitRequirementsCapacityThreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, acceptsTree, polyAcceptsTree, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none =>
    simp [capacitatedSpanningTreeUnitRequirementsCapacityThreeDec, hx, acceptsTree,
      decode_pair_isSome]
  | some i =>
    simp only [capacitatedSpanningTreeUnitRequirementsCapacityThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hs, hl⟩ := complete hx hw hf
      have ok := (treeTest_iff hx (bitDecode_bitEncode c)).mpr hc
      refine ⟨bitEncode c, by simpa using hl, ?_⟩
      have paid' : paid (bitEncode c.2.2.2.2) = true :=
        (paid_spec _).mpr ⟨_, by rw [hs]⟩
      simp [acceptsTree, decode_pair_isSome, hx, ok, encode_bill, paid']
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [acceptsTree, decode_pair_isSome, hw] at hv
      | some c =>
        simp only [acceptsTree, Bool.and_eq_true] at hv
        apply sound ((treeTest_iff hx hw).mp hv.1.2)
        obtain ⟨l, hl⟩ := (paid_spec _).mp hv.2
        have he := decode_bill hw
        rw [hl, bitDecode_bitEncode, Option.some.injEq] at he
        exact congrArg List.sum (congrArg Prod.snd he.symm) |>.trans (congrArg Prod.fst he)

end MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThree
