/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DiameterSpanningSubgraphDefs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# DIAMETER SPANNING SUBGRAPH belongs to NP

The certificate annotates the edges with suffix sums of the chosen weights and gives an
all-pairs table. A non-diagonal entry points to a shorter walk in number of hops, not
necessarily in weighted length: lengths may vanish. For completeness take shortest walks,
breaking ties by the number of hops. The verifier only scans supplied lists, never a range
specified by a binary input. Its polynomial-time proof composes tests on decoded values,
using the raw frame loops even for noncanonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DiameterSpanningSubgraph

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Cslib.Complexity.PolyTimeKit
open DecodedInputTests

/-! ### The certificate -/

private abbrev Inst := DiameterSpanningSubgraphInstance
private abbrev Edge := ℕ × ℕ × ℕ × ℕ

-- An edge, decreasing position, suffix cost including this edge, suffix cost after it.
private abbrev Row := Edge × ℕ × ℕ × ℕ

-- Source, destination, number of hops and weighted length.
private abbrev Entry := ℕ × ℕ × ℕ × ℕ
private abbrev Cert := List Row × List ℕ × List Entry

private def stopRow : Row := ((0, 0, 0, 0), 0, 0, 0)

private def Link (r s : Row) : Prop := s.2.1 < r.2.1 ∧ r.2.2.2 = s.2.2.1

private def ends (e : Edge) := (e.1, e.2.1)

private def Joins (e : Edge) (u v : ℕ) : Prop := ends e = (u, v) ∨ ends e = (v, u)

-- A strict cost drop selects an edge. The final sentinel forces the suffix cost to end at
-- zero. Decreasing positions let us detect repeated endpoints without counting occurrences.
private def Rows (i : Inst) (rs : List Row) : Prop :=
  rs.map Prod.fst = i.2.1 ∧ (rs ++ [stopRow]).IsChain Link ∧
  (∀ r ∈ rs, ¬ i.2.2.1 < r.2.2.1 ∧
    (r.2.2.1 = r.2.2.2 ∨ r.1.2.2.1 + r.2.2.2 = r.2.2.1)) ∧
  ∀ r ∈ rs, ∀ s ∈ rs, ¬ ends r.1 = ends s.1 ∨ r.2.1 = s.2.1

private def VertexList (n : ℕ) (vs : List ℕ) : Prop :=
  (n = 0 ∨ ∃ v ∈ vs, v = 0) ∧
    ∀ v ∈ vs, v + 1 = n ∨ ∃ w ∈ vs, v + 1 = w

-- One local justification per entry suffices. Soundness needs only an upper bound on the
-- realised length, so even a diagonal entry need not carry the exact length zero.
private def Routes (rs : List Row) (vs : List ℕ) (ps : List Entry) (K : ℕ) : Prop :=
  (∀ u ∈ vs, ∀ v ∈ vs, ∃ p ∈ ps, p.1 = u ∧ p.2.1 = v ∧ ¬ K < p.2.2.2) ∧
  ∀ p ∈ ps, p.1 = p.2.1 ∨ ∃ q ∈ ps, q.2.1 = p.2.1 ∧ q.2.2.1 < p.2.2.1 ∧
    ∃ r ∈ rs, r.2.2.2 < r.2.2.1 ∧ Joins r.1 p.1 q.1 ∧ r.1.2.2.2 + q.2.2.2 = p.2.2.2

private def Check (i : Inst) (c : Cert) : Prop :=
  0 < i.2.2.1 ∧ 0 < i.2.2.2 ∧
  (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ ¬ e.1 = e.2.1 ∧ 0 < e.2.2.1 ∧
    ∀ f ∈ i.2.1, ¬ ends f = (e.2.1, e.1)) ∧
  Rows i c.1 ∧ VertexList i.1 c.2.1 ∧ Routes c.1 c.2.1 c.2.2 i.2.2.2

/-! ### Polynomial time -/

private theorem testRows : Checks fun x : Inst × Cert => Rows x.1 x.2.1 := by
  have x := Reads.self (α := Inst × Cert)
  have rows := x.snd.fst
  -- Pair each row with its successor, appending the sentinel before taking the tail
  -- so that the empty list still gives an empty list of pairs.
  have next : Reads fun z : Inst × Cert => (z.2.1 ++ [stopRow]).tail := by
    obtain ⟨g, hg, eg⟩ := BusRouting.Reads.snoc rows (Reads.const stopRow)
    obtain ⟨c, hc, ec⟩ := Decodable.canon (α := List Row)
    refine ⟨_, (hg.comp hc).comp polyAfterFrame, ?_⟩
    intro w z hw
    simp only [Function.comp_apply, ec _ _ (eg w z hw)]
    cases z.2.1 <;> simp [PolyRaw.encode_cons]
  unfold Rows
  simp only [← List.forall₂_eq_eq_eq (α := Edge), List.forall₂_map_left_iff, Prod.ext_iff, ends,
    List.isChain_iff_forall₂, List.dropLast_concat]
  apply Checks.and
  · apply BusRouting.Reads.zip rows x.fst.snd.fst
    have r := (Reads.self (α := (Inst × Cert) × Row × Edge)).snd
    exact (Checks.eq r.fst.fst.fst r.snd.fst).and
      ((Checks.eq r.fst.fst.snd.fst r.snd.snd.fst).and
        ((Checks.eq r.fst.fst.snd.snd.fst r.snd.snd.snd.fst).and
          (Checks.eq r.fst.fst.snd.snd.snd r.snd.snd.snd.snd)))
  apply Checks.and
  · apply BusRouting.Reads.zip rows next
    have s := (Reads.self (α := (Inst × Cert) × Row × Row)).snd
    exact (Checks.lt s.snd.snd.fst s.fst.snd.fst).and
      (Checks.eq s.fst.snd.snd.snd s.snd.snd.snd.fst)
  apply Checks.and
  · apply Checks.all rows
    have r := (Reads.self (α := (Inst × Cert) × Row)).snd
    have t := r.snd.snd
    exact (Checks.lt x.fst.snd.snd.fst.lift t.fst).not.and ((Checks.eq t.fst t.snd).or
      (Checks.eq (Decoded.Readable.add r.fst.snd.snd.fst t.snd) t.fst))
  · apply Checks.all rows
    apply Checks.all rows.lift
    have b := Reads.self (α := ((Inst × Cert) × Row) × Row)
    have u := b.fst.snd
    have v := b.snd
    exact ((Checks.eq u.fst.fst v.fst.fst).and (Checks.eq u.fst.snd.fst v.fst.snd.fst)).not.or
      (Checks.eq u.snd.fst v.snd.fst)

private theorem testVertices : Checks fun x : Inst × Cert => VertexList x.1.1 x.2.2.1 := by
  have x := Reads.self (α := Inst × Cert)
  have vs := x.snd.snd.fst
  unfold VertexList
  apply Checks.and ((Checks.eq x.fst.fst (Reads.const 0)).or
    (Checks.any vs (Checks.eq Reads.self.snd (Reads.const 0))))
  apply Checks.all vs
  have v := (Reads.self (α := (Inst × Cert) × ℕ)).snd
  have next := Decoded.Readable.add v (Reads.const 1)
  exact (Checks.eq next x.fst.fst.lift).or
    (Checks.any vs.lift (Checks.eq next.lift Reads.self.snd))

private theorem testRoutes : Checks fun x : Inst × Cert =>
    Routes x.2.1 x.2.2.1 x.2.2.2 x.1.2.2.2 := by
  have x := Reads.self (α := Inst × Cert)
  have vs := x.snd.snd.fst
  have ps := x.snd.snd.snd
  unfold Routes
  apply Checks.and
  · apply Checks.all vs
    apply Checks.all vs.lift
    apply Checks.any ps.lift.lift
    have a := Reads.self (α := (((Inst × Cert) × ℕ) × ℕ) × Entry)
    exact (Checks.eq a.snd.fst a.fst.fst.snd).and ((Checks.eq a.snd.snd.fst a.fst.snd).and
      (Checks.lt x.fst.snd.snd.snd.lift.lift.lift a.snd.snd.snd.snd).not)
  apply Checks.all ps
  have p := (Reads.self (α := (Inst × Cert) × Entry)).snd
  apply Checks.or (Checks.eq p.fst p.snd.fst)
  apply Checks.any ps.lift
  have q := (Reads.self (α := ((Inst × Cert) × Entry) × Entry)).snd
  apply Checks.and (Checks.eq q.snd.fst p.snd.fst.lift)
  apply Checks.and (Checks.lt q.snd.snd.fst p.snd.snd.fst.lift)
  apply Checks.any x.snd.fst.lift.lift
  have r := (Reads.self (α := (((Inst × Cert) × Entry) × Entry) × Row)).snd
  have e := r.fst
  have y := p.lift (γ := Entry) |>.lift (γ := Row)
  have z := q.lift (γ := Row)
  simp only [Joins, ends, Prod.mk.injEq]
  exact (Checks.lt r.snd.snd.snd r.snd.snd.fst).and
    ((((Checks.eq e.fst y.fst).and (Checks.eq e.snd.fst z.fst)).or
      ((Checks.eq e.fst z.fst).and (Checks.eq e.snd.fst y.fst))).and
      (Checks.eq (Decoded.Readable.add e.snd.snd.snd z.snd.snd.snd) y.snd.snd.snd))

private theorem testCheck : Checks fun x : Inst × Cert => Check x.1 x.2 := by
  have i := (Reads.self (α := Inst × Cert)).fst
  unfold Check
  apply Checks.and (Checks.lt (Reads.const 0) i.snd.snd.fst)
  apply Checks.and (Checks.lt (Reads.const 0) i.snd.snd.snd)
  refine Checks.and (Checks.all i.snd.fst ?_) (testRows.and (testVertices.and testRoutes))
  have e := (Reads.self (α := (Inst × Cert) × Edge)).snd
  apply Checks.and (Checks.lt e.fst i.fst.lift)
  apply Checks.and (Checks.lt e.snd.fst i.fst.lift)
  apply Checks.and (Checks.eq e.fst e.snd.fst).not
  apply Checks.and (Checks.lt (Reads.const 0) e.snd.snd.fst)
  apply Checks.all i.snd.fst.lift
  simp only [ends, Prod.mk.injEq]
  exact ((Checks.eq Reads.self.snd.fst e.snd.fst.lift).and
    (Checks.eq Reads.self.snd.snd.fst e.fst.lift)).not

/-! ### Decoding an accepting certificate -/

private def cost (es : List Edge) := (es.map fun e => e.2.2.1).sum

private def kept (rs : List Row) :=
  (rs.filter fun r => decide (r.2.2.2 < r.2.2.1)).map Prod.fst

private theorem kept_mem {rs : List Row} {e : Edge} :
    e ∈ kept rs ↔ ∃ r ∈ rs, r.2.2.2 < r.2.2.1 ∧ r.1 = e := by
  simp [kept, and_assoc]

private theorem kept_sublist {i : Inst} {rs : List Row} (h : Rows i rs) :
    (kept rs).Sublist i.2.1 := by
  rw [← h.1]
  exact List.filter_sublist.map _

private theorem chain_cons {r : Row} {rs : List Row} :
    (r :: rs ++ [stopRow]).IsChain Link ↔
      Link r (rs.headD stopRow) ∧ (rs ++ [stopRow]).IsChain Link := by
  cases rs <;> simp [List.isChain_cons_cons]

private theorem kept_cost {rs : List Row} (hc : (rs ++ [stopRow]).IsChain Link)
    (hs : ∀ r ∈ rs, r.2.2.1 = r.2.2.2 ∨ r.1.2.2.1 + r.2.2.2 = r.2.2.1) :
    cost (kept rs) = (rs.headD stopRow).2.2.1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨⟨-, he⟩, ht⟩ := chain_cons.mp hc
    have h := ih ht fun s h => hs s (List.mem_cons_of_mem _ h)
    have hr := hs r List.mem_cons_self
    by_cases hk : r.2.2.2 < r.2.2.1
    · have e : kept (r :: rs) = r.1 :: kept rs := by simp [kept, hk]
      rw [e, List.headD_cons]
      change r.1.2.2.1 + cost (kept rs) = _
      omega
    · have e : kept (r :: rs) = kept rs := by simp [kept, hk]
      rw [e, List.headD_cons]
      omega

private theorem checked_wf {i : Inst} {c : Cert} (h : Check i c) : WellFormed i := by
  obtain ⟨hb, hk, he, ⟨hm, hc, -, hd⟩, -⟩ := h
  refine ⟨⟨?_, ?_⟩, fun e h => (he e h).2.2.2.1, hb, hk⟩
  · have hp : ((c.1 ++ [stopRow]).map fun r => r.2.1).IsChain (· > ·) :=
      (List.isChain_map _).mpr (hc.imp fun _ _ h => h.1)
    rw [List.isChain_iff_pairwise, List.map_append, List.pairwise_append] at hp
    unfold endpoints
    rw [← hm, List.map_map]
    apply List.Nodup.map_on _ (hp.1.nodup.of_map _)
    intro r hr s hs eq
    exact List.inj_on_of_nodup_map hp.1.nodup hr hs ((hd r hr s hs).resolve_left (not_not.mpr eq))
  · rw [endpoints, List.forall_mem_map]
    intro e h
    obtain ⟨hu, hv, hn, -, hr⟩ := he e h
    exact ⟨hu, hv, hn, fun H => by obtain ⟨f, hf, eq⟩ := List.mem_map.mp H; exact hr f hf eq⟩

private theorem edge_length {i : Inst} (hw : WellFormed i) {e : Edge} (he : e ∈ i.2.1)
    {u v : Fin i.1} (hj : Joins e u v) : edgeLength i s(u, v) = e.2.2.2 := by
  let test : Edge → Bool := fun f => decide (s(u.val, v.val) = s(f.1, f.2.1))
  have good : test e = true := by
    simp only [test, decide_eq_true_iff, Sym2.eq_iff]
    simp only [Joins, ends, Prod.mk.injEq] at hj
    grind
  have hs : (i.2.1.find? test).isSome := List.find?_isSome.mpr ⟨e, he, good⟩
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hs
  have hmem := List.mem_of_find?_eq_some hf
  have good' : test f = true := List.find?_some hf
  have eq := (of_decide_eq_true good).symm.trans (of_decide_eq_true good')
  have hfe : e = f := by
    rcases Sym2.eq_iff.mp eq with h | h
    · exact List.inj_on_of_nodup_map hw.1.1 he hmem (Prod.ext h.1 h.2)
    · have hm : ends e ∈ endpoints i.2.1 := List.mem_map_of_mem he
      exact ((hw.1.2 _ hm).2.2.2 (List.mem_map.mpr ⟨f, hmem, Prod.ext h.2.symm h.1.symm⟩)).elim
  change ((i.2.1.find? test).map _).getD 0 = _
  rw [hf, hfe]
  rfl

private theorem adj_iff {i : Inst} {es : List Edge} {u v : Fin i.1} :
    (spanning i es).Adj u v ↔ u ≠ v ∧ ∃ e ∈ es, Joins e u v := by
  simp only [spanning, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, endpoints,
    List.mem_map, Joins, ends]
  grind

private theorem walk_cons {i : Inst} {G : SimpleGraph (Fin i.1)} {u v w : Fin i.1}
    (a : G.Adj u v) (p : G.Walk v w) :
    walkLength i (.cons a p) = edgeLength i s(u, v) + walkLength i p := by
  simp [walkLength]

private theorem route_sound {i : Inst} (hw : WellFormed i) {rs : List Row} (hr : Rows i rs)
    {vs : List ℕ} {ps : List Entry} (hp : Routes rs vs ps i.2.2.2)
    (p : Entry) (hm : p ∈ ps) (u v : Fin i.1) (hu : p.1 = u) (hv : p.2.1 = v) :
    ∃ w : (spanning i (kept rs)).Walk u v, walkLength i w ≤ p.2.2.2 := by
  rcases hp.2 p hm with he | ⟨q, hq, ht, hd, r, hmem, hlt, hj, hlen⟩
  · have : u = v := Fin.ext (hu.symm.trans (he.trans hv))
    subst v
    exact ⟨.nil, Nat.zero_le _⟩
  have hk : r.1 ∈ kept rs := kept_mem.mpr ⟨r, hmem, hlt, rfl⟩
  have hi := (kept_sublist hr).subset hk
  have he : ends r.1 ∈ endpoints i.2.1 := List.mem_map_of_mem hi
  obtain ⟨ha, hb, hn, -⟩ := hw.1.2 _ he
  simp only [ends] at ha hb hn
  rw [hu] at hj
  have H : q.1 < i.1 ∧ u.val ≠ q.1 := by
    simp only [Joins, ends, Prod.mk.injEq] at hj
    grind
  let z : Fin i.1 := ⟨q.1, H.1⟩
  have a : (spanning i (kept rs)).Adj u z :=
    adj_iff.mpr ⟨fun e => H.2 (congrArg Fin.val e), r.1, hk, hj⟩
  obtain ⟨w, hw'⟩ := route_sound hw hr hp q hq z v rfl (ht.trans hv)
  refine ⟨.cons a w, ?_⟩
  rw [walk_cons, edge_length hw hi (u := u) (v := z) hj, ← hlen]
  exact Nat.add_le_add_left hw' _
termination_by p.2.2.1

private theorem vertices_cover {n : ℕ} {vs : List ℕ} (h : VertexList n vs) (v : ℕ)
    (hv : v < n) : v ∈ vs := by
  induction v with
  | zero => obtain ⟨w, hw, rfl⟩ := h.1.resolve_left (by omega); exact hw
  | succ v ih =>
    obtain ⟨w, hw, he⟩ := (h.2 v (ih (by omega))).resolve_left (by omega)
    exact he.symm ▸ hw

private theorem check_sound {i : Inst} {c : Cert} (h : Check i c) :
    WellFormed i ∧ DiameterSpanningSubgraphFeasible i := by
  have hw := checked_wf h
  obtain ⟨-, -, -, hr, hv, hp⟩ := h
  refine ⟨hw, kept c.1, kept_sublist hr, ?_, fun u v => ?_⟩
  · change cost (kept c.1) ≤ _
    rw [kept_cost hr.2.1 (fun r h => (hr.2.2.1 r h).2)]
    have h := hr.2.2.1
    cases e : c.1 with
    | nil => exact Nat.zero_le _
    | cons r rs => exact not_lt.mp (h r (by simp [e])).1
  · obtain ⟨p, hm, hu, ht, hk⟩ := hp.1 u (vertices_cover hv _ u.isLt) v (vertices_cover hv _ v.isLt)
    obtain ⟨w, hw'⟩ := route_sound hw hr hp p hm u v hu ht
    exact ⟨w, hw'.trans (not_lt.mp hk)⟩

/-! ### Annotating the selected sublist -/

private def Marked (es fs : List Edge) (rs : List Row) : Prop :=
  rs.map Prod.fst = es ∧ kept rs = fs ∧ (rs ++ [stopRow]).IsChain Link ∧
  (rs.headD stopRow).2.1 = es.length ∧ (rs.headD stopRow).2.2.1 = cost fs ∧
  ∀ r ∈ rs, r.2.1 ≤ es.length ∧ r.2.2.1 ≤ cost fs ∧ r.2.2.2 ≤ cost fs ∧
    (r.2.2.1 = r.2.2.2 ∨ r.1.2.2.1 + r.2.2.2 = r.2.2.1)

private theorem mark_cons {es fs : List Edge} {rs : List Row} (h : Marked es fs rs)
    (e : Edge) (gs : List Edge) (hg : gs = fs ∨ gs = e :: fs ∧ 0 < e.2.2.1) :
    ∃ rs, Marked (e :: es) gs rs := by
  obtain ⟨hm, hk, hc, hn, hw, ha⟩ := h
  have hcost : cost fs ≤ cost gs := by
    rcases hg with rfl | ⟨rfl, -⟩ <;> simp [cost]
  let r : Row := (e, es.length + 1, cost gs, cost fs)
  refine ⟨r :: rs, by simp [r, hm], ?_, chain_cons.mpr ⟨?_, hc⟩, rfl, rfl, ?_⟩
  · rcases hg with rfl | ⟨rfl, hp⟩
    · simpa [kept, r] using hk
    · have hlt : cost fs < cost (e :: fs) := by simp [cost, hp]
      simpa [kept, r, hlt] using hk
  · exact ⟨by change _ < es.length + 1; omega, hw.symm⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | ht
    · refine ⟨le_rfl, le_rfl, hcost, ?_⟩
      rcases hg with rfl | ⟨rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · obtain ⟨hi, ht, hw, he⟩ := ha s ht
      exact ⟨hi.trans (Nat.le_succ _), ht.trans hcost, hw.trans hcost, he⟩

private theorem mark {es fs : List Edge} (h : fs.Sublist es) (hw : ∀ e ∈ es, 0 < e.2.2.1) :
    ∃ rs, Marked es fs rs := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl, by simp, rfl, rfl, by simp⟩
  | cons e h ih =>
    obtain ⟨rs, hr⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    exact mark_cons hr e _ (Or.inl rfl)
  | cons_cons e h ih =>
    obtain ⟨rs, hr⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    exact mark_cons hr e _ (Or.inr ⟨rfl, hw e List.mem_cons_self⟩)

private theorem rows_of_marked {i : Inst} (hw : WellFormed i) {fs : List Edge} {rs : List Row}
    (hm : Marked i.2.1 fs rs) (hb : cost fs ≤ i.2.2.1) : Rows i rs := by
  obtain ⟨he, -, hc, -, -, ha⟩ := hm
  refine ⟨he, hc, fun r hr => ?_, fun r hr s hs => ?_⟩
  · obtain ⟨-, h, -, h'⟩ := ha r hr
    exact ⟨not_lt.mpr (h.trans hb), h'⟩
  · have hd := hw.1.1
    rw [endpoints, ← he, List.map_map] at hd
    exact or_iff_not_imp_left.mpr fun hn =>
      congrArg (fun t : Row => t.2.1) (List.inj_on_of_nodup_map hd hr hs (not_not.mp hn))

/-! ### Shortest walks, breaking ties by hop count -/

private def Optimal {i : Inst} {G : SimpleGraph (Fin i.1)} {u v : Fin i.1}
    (w : G.Walk u v) : Prop :=
  ∀ p : G.Walk u v, walkLength i w ≤ walkLength i p ∧
    (walkLength i p ≤ walkLength i w → w.length ≤ p.length)

private theorem optimal_exists (i : Inst) {G : SimpleGraph (Fin i.1)} {u v : Fin i.1}
    (w : G.Walk u v) : ∃ p : G.Walk u v, Optimal (i := i) p := by
  classical
  have h : ∃ d : ℕ, ∃ p : G.Walk u v, walkLength i p = d := ⟨_, w, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec h
  have k : ∃ n, ∃ p : G.Walk u v, walkLength i p = Nat.find h ∧ p.length = n :=
    ⟨_, s, hs, rfl⟩
  obtain ⟨p, hp, hl⟩ := Nat.find_spec k
  refine ⟨p, fun q => ?_⟩
  have hq : Nat.find h ≤ walkLength i q := Nat.find_min' h ⟨q, rfl⟩
  rw [hp, hl]
  exact ⟨hq, fun he => Nat.find_min' k ⟨q, le_antisymm he hq, rfl⟩⟩

private theorem optimal_short {i : Inst} {G : SimpleGraph (Fin i.1)} {u v : Fin i.1}
    {w : G.Walk u v} (h : Optimal (i := i) w) : w.length < i.1 := by
  have hle : walkLength i w.bypass ≤ walkLength i w :=
    (w.edges_bypass_sublist_edges.map (edgeLength i)).sum_le_sum fun _ _ => Nat.zero_le _
  exact lt_of_le_of_lt ((h _).2 hle) (by simpa using w.bypass_isPath.length_lt)

private def entry (i : Inst) {G : SimpleGraph (Fin i.1)} {u v : Fin i.1}
    (w : G.Walk u v) : Entry := (u, v, w.length, walkLength i w)

private theorem optimal_step {i : Inst} (hw : WellFormed i) {rs : List Row} (hr : Rows i rs)
    (W : ∀ u v, (spanning i (kept rs)).Walk u v) (ho : ∀ u v, Optimal (i := i) (W u v))
    {u v : Fin i.1} (w : (spanning i (kept rs)).Walk u v) (hw' : Optimal (i := i) w)
    (hne : u.val ≠ v.val) : ∃ z : Fin i.1, (W z v).length < w.length ∧
      ∃ r ∈ rs, r.2.2.2 < r.2.2.1 ∧ Joins r.1 u z ∧
        r.1.2.2.2 + walkLength i (W z v) = walkLength i w := by
  cases w with
  | nil => exact (hne rfl).elim
  | @cons a z v h p =>
    obtain ⟨-, e, he, hj⟩ := adj_iff.mp h
    obtain ⟨r, hm, hlt, rfl⟩ := kept_mem.mp he
    have eq := edge_length hw ((kept_sublist hr).subset he) (u := u) (v := z) hj
    have hl : walkLength i (.cons h (W z v)) ≤ walkLength i (.cons h p) := by
      rw [walk_cons, walk_cons]
      exact Nat.add_le_add_left ((ho z v p).1) _
    have ht := le_antisymm hl (hw' (.cons h (W z v))).1
    have hd : (W z v).length ≤ p.length := by
      apply (ho z v p).2
      rw [walk_cons, walk_cons] at ht
      exact (Nat.add_left_cancel ht).symm.le
    rw [walk_cons h (W z v), eq] at ht
    exact ⟨z, Nat.lt_succ_of_le hd, r, hm, hlt, hj, ht⟩

private theorem routes_exist {i : Inst} (hw : WellFormed i) {rs : List Row} (hr : Rows i rs)
    (h : ∀ u v, ∃ p : (spanning i (kept rs)).Walk u v, walkLength i p ≤ i.2.2.2) :
    ∃ ps : List Entry, Routes rs (List.range i.1) ps i.2.2.2 ∧ ps.length = i.1 * i.1 ∧
      ∀ p ∈ ps, p.1 < i.1 ∧ p.2.1 < i.1 ∧ p.2.2.1 < i.1 ∧ p.2.2.2 ≤ i.2.2.2 := by
  classical
  choose W ho using fun u v => optimal_exists i (h u v).choose
  have hk (u v : Fin i.1) : walkLength i (W u v) ≤ i.2.2.2 :=
    (ho u v _).1.trans (h u v).choose_spec
  let vs := List.finRange i.1
  let ps := (vs ×ˢ vs).map fun uv => entry i (W uv.1 uv.2)
  have mem (u v : Fin i.1) : entry i (W u v) ∈ ps :=
    List.mem_map.mpr ⟨(u, v), List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩
  refine ⟨ps, ⟨?_, ?_⟩, by simp [ps, vs, List.length_product], ?_⟩
  · intro u hu v hv
    let a : Fin i.1 := ⟨u, List.mem_range.mp hu⟩
    let b : Fin i.1 := ⟨v, List.mem_range.mp hv⟩
    exact ⟨_, mem a b, rfl, rfl, not_lt.mpr (hk a b)⟩
  · intro p hp
    obtain ⟨⟨u, v⟩, -, rfl⟩ := List.mem_map.mp hp
    by_cases he : u.val = v.val
    · exact Or.inl he
    obtain ⟨z, hz, H⟩ := optimal_step hw hr W ho (W u v) (ho u v) he
    exact Or.inr ⟨_, mem z v, rfl, hz, H⟩
  · intro p hp
    obtain ⟨⟨u, v⟩, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨u.isLt, v.isLt, optimal_short (ho u v), hk u v⟩

/-! ### Size of the certificate -/

-- A vertex other than zero occurs as an endpoint of the first edge on its way to zero.
private theorem vertex_bound {i : Inst} (h : DiameterSpanningSubgraphFeasible i) :
    i.1 ≤ 2 * i.2.1.length + 1 := by
  by_cases hn : i.1 = 0
  · omega
  obtain ⟨fs, hf, -, hw⟩ := h
  let z : Fin i.1 := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hsub : List.range i.1 ⊆ 0 :: (i.2.1.map Prod.fst ++ i.2.1.map fun e => e.2.1) := by
    intro a ha
    let u : Fin i.1 := ⟨a, List.mem_range.mp ha⟩
    obtain ⟨w, -⟩ := hw u z
    have step : ∀ {v t}, (spanning i fs).Walk v t → v = t ∨ ∃ b, (spanning i fs).Adj v b := by
      intro v t p
      cases p with
      | nil => exact Or.inl rfl
      | cons h _ => exact Or.inr ⟨_, h⟩
    rcases step w with h | ⟨b, hb⟩
    · exact List.mem_cons.mpr (Or.inl (congrArg Fin.val h))
    obtain ⟨-, e, he, hj⟩ := adj_iff.mp hb
    apply List.mem_cons_of_mem
    apply List.mem_append.mpr
    rcases hj with h | h
    · exact Or.inl (List.mem_map.mpr ⟨e, hf.subset he, congrArg Prod.fst h⟩)
    · exact Or.inr (List.mem_map.mpr ⟨e, hf.subset he, congrArg Prod.snd h⟩)
  simpa [two_mul] using List.nodup_range.length_le_of_subset hsub

private theorem cert_bound {i : Inst} {n : ℕ} (hlen : (bitEncode i).length ≤ n)
    (hf : DiameterSpanningSubgraphFeasible i) {rs : List Row} {fs : List Edge}
    (hm : Marked i.2.1 fs rs) (hc : cost fs ≤ i.2.2.1) {ps : List Entry}
    (hl : ps.length = i.1 * i.1)
    (hp : ∀ p ∈ ps, p.1 < i.1 ∧ p.2.1 < i.1 ∧ p.2.2.1 < i.1 ∧ p.2.2.2 ≤ i.2.2.2) :
    (bitEncode (rs, List.range i.1, ps)).length ≤ 300 * (n + 1) ^ 3 := by
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hlen
  have he := length_le_length_bitEncode i.2.1
  obtain ⟨heq, -, -, -, -, hr⟩ := hm
  have hn := vertex_bound hf
  let m := n + 1
  have hnm : i.1 ≤ 2 * m := by omega
  have small (a : ℕ) (ha : a < i.1) : a.size ≤ 2 * m :=
    (size_le_self a).trans (ha.le.trans hnm)
  have hrs : (bitEncode rs).length ≤ m * (2 * (16 * m) + 1) := by
    apply le_trans (length_bitEncode_list_le (l := rs) (m := 16 * m) ?_)
    · have hrows := congrArg List.length heq
      rw [List.length_map] at hrows
      exact Nat.mul_le_mul_right _ (by omega)
    intro r h
    have hmem : r.1 ∈ i.2.1 := heq ▸ List.mem_map_of_mem (f := Prod.fst) h
    have hedge := length_bitEncode_le_of_mem hmem
    obtain ⟨hi, ha, hd, -⟩ := hr r h
    have := Nat.size_le_size (ha.trans hc)
    have := Nat.size_le_size (hd.trans hc)
    have hidx := size_le_self r.2.1
    rw [length_bitEncode_prod]
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hedge ⊢
    omega
  have hvs : (bitEncode (List.range i.1)).length ≤ 2 * m * (2 * (2 * m) + 1) := by
    refine (length_bitEncode_list_le (m := 2 * m) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hnm))
    intro a h
    rw [BinaryNatEncoding.length_bitEncode]
    exact small a (List.mem_range.mp h)
  have hps : (bitEncode ps).length ≤ 2 * m * (2 * m) * (2 * (16 * m) + 1) := by
    apply le_trans (length_bitEncode_list_le (l := ps) (m := 16 * m) ?_)
    · rw [hl]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hnm hnm)
    intro p h
    obtain ⟨hu, hv, hd, ht⟩ := hp p h
    have := small _ hu
    have := small _ hv
    have := small _ hd
    have := Nat.size_le_size ht
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  change _ ≤ 300 * m ^ 3
  simp only [length_bitEncode_prod]
  have h1 : 1 ≤ m := by omega
  have h2 : m ≤ m ^ 2 := by nlinarith only [h1]
  have h3 : m ^ 2 ≤ m ^ 3 := by nlinarith only [h1, h2]
  nlinarith only [hrs, hvs, hps, h1, h2, h3]

private theorem check_complete {i : Inst} {n : ℕ} (hlen : (bitEncode i).length ≤ n)
    (hw : WellFormed i) (hf : DiameterSpanningSubgraphFeasible i) :
    ∃ c : Cert, Check i c ∧ (bitEncode c).length ≤ 300 * (n + 1) ^ 3 := by
  obtain ⟨fs, hs, hc, h⟩ := hf
  obtain ⟨rs, hm⟩ := mark hs hw.2.1
  have hr := rows_of_marked hw hm hc
  obtain ⟨ps, hp, hl, hb⟩ := routes_exist hw hr (by rw [hm.2.1]; exact h)
  refine ⟨(rs, List.range i.1, ps), ⟨hw.2.2.1, hw.2.2.2, ?_, hr, ?_, hp⟩,
    cert_bound hlen ⟨fs, hs, hc, h⟩ hm hc hl hb⟩
  · intro e he
    have hm : ends e ∈ endpoints i.2.1 := List.mem_map_of_mem he
    obtain ⟨hu, hv, hn, hd⟩ := hw.1.2 _ hm
    exact ⟨hu, hv, hn, hw.2.1 e he, fun f h eq => hd (List.mem_map.mpr ⟨f, h, eq⟩)⟩
  · refine ⟨?_, fun v hv => ?_⟩
    · by_cases hn : i.1 = 0
      · exact Or.inl hn
      · exact Or.inr ⟨0, List.mem_range.mpr (Nat.pos_of_ne_zero hn), rfl⟩
    · have hv' := List.mem_range.mp hv
      by_cases h : v + 1 = i.1
      · exact Or.inl h
      · exact Or.inr ⟨v + 1, List.mem_range.mpr (by omega), rfl⟩

/-- **DIAMETER SPANNING SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem diameterSpanningSubgraph_mem_NP :
    diameterSpanningSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨c, hc, ec⟩ := Decodable.canon (α := Inst)
  obtain ⟨q, hq⟩ := hc.length_bound
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ DiameterSpanningSubgraphFeasible i)
    (check := Check) (fun _ h => h.comp Decodable.isSome) (fun _ h => h.comp Decodable.isSome)
    (Polynomial.C 300 * (q + 1) ^ 3) (fun x => ?_) testCheck (fun _ _ => check_sound)
    (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [diameterSpanningSubgraphDec, hx]
  · have hlen := hq x
    rw [ec x i hx] at hlen
    simpa using check_complete hlen h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.DiameterSpanningSubgraph
