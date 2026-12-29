/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTreeDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MINIMUM MAX-FLOW SPANNING TREE belongs to NP

Certify each tree edge by a cut that it alone crosses and a list of at most `B` pairs
covering all pairs across that cut. These cuts prove acyclicity. Together with the edge
count this gives a tree, so the pairs disconnected by deleting an edge are exactly the
pairs across its cut. The verifier only loops over supplied lists, never up to a binary
input number. Two GRAPH COLORING certificates check simplicity of the input and tree
edge lists, using as many colors as vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree

open MetaMathlibExt BitstringEncoding SimpleGraph
open ShortestTotalPathLengthSpanningTree (ShortestTotalPathLengthSpanningTreeInstance Graph
  WellFormed)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_cons)
open GraphColoring.Verification (ok sound complete witness_length_le)

private abbrev Input := ShortestTotalPathLengthSpanningTreeInstance
private abbrev Edges := List (ℕ × ℕ)
private abbrev Cut := List ℕ × Edges
private abbrev Cert := Edges × Edges × Edges × List ℕ × List Cut

/-- `S` separates the endpoints of `e` but no other edge of `t`. The second field
covers all increasing pairs from `vs` on opposite sides. -/
private def Valid (t : Edges) (vs : List ℕ) (B : ℕ) (e : ℕ × ℕ) (c : Cut) : Prop :=
  e.1 ∈ c.1 ∧ e.2 ∉ c.1 ∧
  (∀ f ∈ t, f = e ∨ (f.1 ∈ c.1 ↔ f.2 ∈ c.1)) ∧
  c.2.length ≤ B ∧
  ∀ x ∈ vs, ∀ y ∈ vs, ¬ x < y ∨ (x ∈ c.1 ↔ y ∈ c.1) ∨ (x, y) ∈ c.2

private def Accept (i : Input) (w : Cert) : Prop :=
  ok i.1 i.1 i.2.1 w.1 = true ∧ ok i.1 i.1 w.2.2.1 w.2.1 = true ∧
  0 < i.2.2 ∧ w.2.2.1.length + 1 = i.1 ∧
  ∀ e ∈ w.2.2.1, e ∈ i.2.1 ∧ e.1 ∈ w.2.2.2.1 ∧ e.2 ∈ w.2.2.2.1 ∧
    ∃ c ∈ w.2.2.2.2, Valid w.2.2.1 w.2.2.2.1 i.2.2 e c

/-! ### Tree edges and cuts -/

private theorem edge_count {n : ℕ} {t : Edges} (ht : GraphColoring.WellFormed (n, t, n)) :
    (edgeGraph n t).edgeSet.ncard = t.length := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
    ← List.toFinset_card_of_nodup ht.1]
  have bounds (e : ℕ × ℕ) (he : e ∈ t.toFinset) := ht.2 e (List.mem_toFinset.mp he)
  symm
  refine Finset.card_bij (fun e he => s((⟨e.1, (bounds e he).1⟩ : Fin n),
    ⟨e.2, (bounds e he).2.1⟩)) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset, mem_edgeSet, edgeGraph, fromRel_adj]
    exact ⟨fun h => (bounds e he).2.2.1 (congrArg Fin.val h), Or.inl (List.mem_toFinset.mp he)⟩
  · intro e he f hf h
    simp only [Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with h | ⟨h₁, h₂⟩
    · exact Prod.ext h.1 h.2
    · exact ((bounds e he).2.2.2 (by rw [h₁, h₂]; exact List.mem_toFinset.mp hf)).elim
  · intro a
    induction a using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, edgeGraph, fromRel_adj]
      rintro ⟨_, h | h⟩
      · exact ⟨(x.val, y.val), List.mem_toFinset.mpr h, rfl⟩
      · exact ⟨(y.val, x.val), List.mem_toFinset.mpr h, Sym2.eq_swap⟩

/-- A predicate constant along all surviving edges is constant along any surviving walk.
In a connected graph, when it separates the deleted edge it also detects reachability. -/
private theorem cut_spec {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} {p : Fin n → Prop}
    (hu : p u) (hv : ¬ p v)
    (h : ∀ ⦃x y⦄, (G.deleteEdges {s(u, v)}).Adj x y → (p x ↔ p y)) :
    G.IsBridge s(u, v) ∧ (G.Connected → ∀ x y, (p x ↔ p y) →
      (G.deleteEdges {s(u, v)}).Reachable x y) := by
  let D := G.deleteEdges {s(u, v)}
  have same {x y} (r : D.Reachable x y) : p x ↔ p y := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => rfl
    | tail _ a ih => exact ih.trans (h a)
  refine ⟨isBridge_iff.mpr (fun r => hv ((same r).mp hu)), fun hc => ?_⟩
  have sides (x) : D.Reachable u x ∨ D.Reachable v x := by
    have r := (reachable_iff_reflTransGen _ _).mp (hc u x)
    induction r with
    | refl => exact Or.inl .rfl
    | @tail y z _ a ih =>
      by_cases he : s(y, z) = s(u, v)
      · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr .rfl
        · exact Or.inl .rfl
      have b : D.Adj y z := deleteEdges_adj.mpr ⟨a, he⟩
      exact ih.imp (·.trans b.reachable) (·.trans b.reachable)
  intro x y hxy
  rcases sides x with hx | hx <;> rcases sides y with hy | hy
  · exact hx.symm.trans hy
  · exact (hv ((same hy).mpr (hxy.mp ((same hx).mp hu)))).elim
  · exact (hv ((same hx).mpr (hxy.mpr ((same hy).mp hu)))).elim
  · exact hx.symm.trans hy

private theorem accept_sound {i : Input} {w : Cert} (h : Accept i w) :
    WellFormed i ∧ MinimumMaxFlowSpanningTreeFeasible i := by
  classical
  obtain ⟨n, E, B⟩ := i
  obtain ⟨a, b, t, vs, cs⟩ := w
  obtain ⟨ha, hb, hB, hl, ht⟩ := h
  let G := edgeGraph n t
  have sub : G ≤ edgeGraph n E := by
    intro x y hxy
    rw [edgeGraph, fromRel_adj]
    rw [show G = edgeGraph n t from rfl, edgeGraph, fromRel_adj] at hxy
    exact ⟨hxy.1, hxy.2.imp (fun h => (ht _ h).1) (fun h => (ht _ h).1)⟩
  have listed {x y : Fin n} (hxy : G.Adj x y) : x.val ∈ vs ∧ y.val ∈ vs := by
    rcases (fromRel_adj _ _ _).mp hxy |>.2 with h | h
    · exact ⟨(ht _ h).2.1, (ht _ h).2.2.1⟩
    · exact ⟨(ht _ h).2.2.1, (ht _ h).2.1⟩
  have per (u v : Fin n) (he : (u.val, v.val) ∈ t) :
      G.IsBridge s(u, v) ∧ (G.Connected → edgeFlow G u v ≤ B) := by
    obtain ⟨c, _, hu, hv, rest, len, pairs⟩ := (ht _ he).2.2.2
    have still : ∀ ⦃x y⦄, (G.deleteEdges {s(u, v)}).Adj x y → (x.val ∈ c.1 ↔ y.val ∈ c.1) := by
      intro x y axy
      obtain ⟨adj, ne⟩ := deleteEdges_adj.mp axy
      rcases (fromRel_adj _ _ _).mp adj |>.2 with h | h
      · refine (rest _ h).resolve_left fun eq => ne ?_
        exact Sym2.eq_iff.mpr (.inl
          ⟨Fin.ext (congrArg Prod.fst eq), Fin.ext (congrArg Prod.snd eq)⟩)
      · refine ((rest _ h).resolve_left fun eq => ne ?_).symm
        exact Sym2.eq_iff.mpr (.inr
          ⟨Fin.ext (congrArg Prod.snd eq), Fin.ext (congrArg Prod.fst eq)⟩)
    obtain ⟨br, reach⟩ := cut_spec (p := fun x => x.val ∈ c.1) hu hv still
    refine ⟨br, fun hc => le_trans ?_ (c.2.toFinset_card_le.trans len)⟩
    unfold edgeFlow
    refine Finset.card_le_card_of_injOn (fun z => (z.1.val, z.2.val)) ?_ ?_
    · rintro ⟨x, y⟩ hz
      obtain ⟨lt, nr⟩ := (Finset.mem_filter.mp hz).2
      obtain ⟨z, hx⟩ := (hc x y).nonempty_neighborSet_left lt.ne
      obtain ⟨q, hy⟩ := (hc x y).nonempty_neighborSet_right lt.ne
      exact List.mem_toFinset.mpr (((pairs _ (listed hx).1 _ (listed hy).1).resolve_left
        (not_not.mpr lt)).resolve_left (fun e => nr (reach hc x y e)))
    · exact fun _ _ _ _ e =>
        Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  have both (u v : Fin n) (a : G.Adj u v) :
      G.IsBridge s(u, v) ∧ (G.Connected → edgeFlow G u v ≤ B) := by
    rcases (fromRel_adj _ _ _).mp a |>.2 with h | h
    · exact per u v h
    · simpa only [edgeFlow, Sym2.eq_swap (a := v) (b := u)] using per v u h
  have tree : G.IsTree := by
    refine isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr
      ⟨isAcyclic_iff_forall_adj_isBridge.mpr fun u v a => (both u v a).1, ?_⟩
    rw [Nat.card_fin, show G = edgeGraph n t from rfl, edge_count (sound hb).1]
    exact hl
  exact ⟨⟨(sound ha).1, hB⟩, G, sub, tree, fun u v a => (both u v a).2 tree.connected⟩

/-! ### Constructing short certificates -/

private theorem one_cut {n B : ℕ} {t : Edges} (hw : GraphColoring.WellFormed (n, t, n))
    (tree : (edgeGraph n t).IsTree)
    (bound : ∀ u v, (edgeGraph n t).Adj u v → edgeFlow (edgeGraph n t) u v ≤ B)
    (e : ℕ × ℕ) (he : e ∈ t) :
    ∃ c : Cut, Valid t (List.range n) B e c ∧
      (bitEncode c).length ≤ 2 * (n * (2 * n + 1)) + 1 + n * n * (6 * n + 3) := by
  classical
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb, hab, hrev⟩ := hw.2 _ he
  let u : Fin n := ⟨a, ha⟩
  let v : Fin n := ⟨b, hb⟩
  let G := edgeGraph n t
  let D := G.deleteEdges {s(u, v)}
  have adj : G.Adj u v := (fromRel_adj _ _ _).mpr ⟨fun h => hab (congrArg Fin.val h), .inl he⟩
  have sep : ¬ D.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic adj)
  let S := ((Finset.univ.filter (D.Reachable u)).toList.map Fin.val)
  have mem (x : Fin n) : x.val ∈ S ↔ D.Reachable u x := by simp [S, Fin.val_inj]
  let F := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ D.Reachable p.1 p.2
  let P := F.toList.map fun z => (z.1.val, z.2.val)
  have len : P.length = F.card := by simp [P]
  refine ⟨(S, P), ⟨(mem u).mpr .rfl, fun h => sep ((mem v).mp h), ?_,
    len.le.trans (bound u v adj), ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ hf
    by_cases h : (x, y) = (a, b)
    · exact Or.inl h
    right
    obtain ⟨hx, hy, hxy, _⟩ := hw.2 _ hf
    let i : Fin n := ⟨x, hx⟩
    let j : Fin n := ⟨y, hy⟩
    have dij : D.Adj i j := by
      refine deleteEdges_adj.mpr ⟨(fromRel_adj _ _ _).mpr
        ⟨fun h => hxy (congrArg Fin.val h), Or.inl hf⟩, ?_⟩
      change s(i, j) ≠ s(u, v)
      simp only [ne_eq, i, j, u, v, Sym2.eq_iff, Fin.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h rfl
      · exact hrev hf
    exact (mem i).trans (Iff.trans ⟨(·.trans dij.reachable), (·.trans dij.reachable.symm)⟩
      (mem j).symm)
  · intro x hx y hy
    let i : Fin n := ⟨x, List.mem_range.mp hx⟩
    let j : Fin n := ⟨y, List.mem_range.mp hy⟩
    by_cases h : i < j
    · right
      by_cases r : D.Reachable i j
      · exact Or.inl ((mem i).trans (Iff.trans ⟨(·.trans r), (·.trans r.symm)⟩ (mem j).symm))
      · exact Or.inr (List.mem_map.mpr ⟨(i, j), Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, r⟩), rfl⟩)
    · exact Or.inl h
  · have hs := bounded_nat_list_encode_length_le S n (by
        simp only [S, List.length_map, Finset.length_toList]
        simpa using (Finset.univ.filter (D.Reachable u)).card_le_univ) (by
        intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact i.isLt)
    have hp := witness_length_le P n (by
      intro z hz
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
      exact ⟨p.1.isLt, p.2.isLt⟩)
    have hf : P.length ≤ n * n := len.le.trans (by simpa using F.card_le_univ)
    rw [length_bitEncode_prod]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _)
      (hp.trans (Nat.mul_le_mul_right _ hf))

private theorem accept_complete {x : List Bool} {i : Input} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : MinimumMaxFlowSpanningTreeFeasible i) :
    ∃ w : Cert, Accept i w ∧ (bitEncode w).length ≤ 200 * (x.length + 1) ^ 4 := by
  classical
  obtain ⟨n, E, B⟩ := i
  obtain ⟨hE, hB⟩ := hw
  obtain ⟨G, sub, tree, bound⟩ := hf
  change SimpleGraph (Fin n) at G
  change G ≤ edgeGraph n E at sub
  change GraphColoring.WellFormed (n, E, n) at hE
  let t := E.filter fun e => decide (∃ u v, G.Adj u v ∧ (u.val, v.val) = e)
  have incl : t ⊆ E := List.filter_sublist.subset
  have ht : GraphColoring.WellFormed (n, t, n) := by
    refine ⟨hE.1.filter _, fun e he => ?_⟩
    obtain ⟨a, b, c, d⟩ := hE.2 e (incl he)
    exact ⟨a, b, c, fun h => d (incl h)⟩
  have mem (u v : Fin n) : (u.val, v.val) ∈ t ↔ (u.val, v.val) ∈ E ∧ G.Adj u v := by
    simp [t, Fin.val_inj]
  have eg : edgeGraph n t = G := by
    ext u v
    rw [edgeGraph, fromRel_adj, mem, mem]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h.2
      · exact h.2.symm
    · intro h
      exact ⟨h.ne, ((fromRel_adj _ _ _).mp (sub h)).2.imp (⟨·, h⟩) (⟨·, h.symm⟩)⟩
  have count := tree.ncard_edgeSet_add_one
  rw [← eg, edge_count ht, Nat.card_fin] at count
  have col (es : Edges) : GraphColoring.GraphColoringFeasible (n, es, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph n es).colorable_of_fintype
  obtain ⟨a, ha, la, ba⟩ := complete hE (col E)
  obtain ⟨b, hb, lb, bb⟩ := complete ht (col t)
  let L := 2 * (n * (2 * n + 1)) + 1 + n * n * (6 * n + 3)
  have cuts (l : Edges) (hl : l ⊆ t) : ∃ cs : List Cut,
      (∀ e ∈ l, ∃ c ∈ cs, Valid t (List.range n) B e c) ∧
      (bitEncode cs).length ≤ l.length * (2 * L + 1) := by
    induction l with
    | nil => exact ⟨[], by simp, Nat.zero_le _⟩
    | cons e l ih =>
      obtain ⟨c, hc, bc⟩ := one_cut (B := B) ht (eg.symm ▸ tree) (by rw [eg]; exact bound)
        e (hl List.mem_cons_self)
      obtain ⟨cs, hcs, bcs⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
      refine ⟨c :: cs, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨c, List.mem_cons_self, hc⟩
        obtain ⟨d, hd, hv⟩ := hcs f hf
        exact ⟨d, List.mem_cons_of_mem _ hd, hv⟩
      · change (bitEncode c).length ≤ L at bc
        rw [length_bitEncode_cons, List.length_cons, Nat.succ_mul l.length]
        omega
  obtain ⟨cs, hcs, bcs⟩ := cuts t (by rfl)
  refine ⟨(a, b, t, List.range n, cs), ⟨ha, hb, hB, count, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨h₁, h₂, _⟩ := ht.2 e he
    exact ⟨incl he, List.mem_range.mpr h₁, List.mem_range.mpr h₂, hcs e he⟩
  · have h₁ := witness_length_le a (2 * E.length) ba
    have h₂ := witness_length_le b (2 * t.length) bb
    have h₃ := witness_length_le t n fun e he => ⟨(ht.2 e he).1, (ht.2 e he).2.1⟩
    have h₄ := bounded_nat_list_encode_length_le (List.range n) n (by simp)
      fun _ h => List.mem_range.mp h
    have hElen : E.length ≤ x.length := decoded_middle_list_length_le hx
    have htlen : t.length ≤ E.length := List.length_filter_le _ _
    rw [la] at h₁
    rw [lb] at h₂
    simp only [length_bitEncode_prod]
    have hn : n ≤ x.length + 1 := by omega
    have ht' := htlen.trans hElen
    dsimp only [L] at bcs
    grw [h₁, h₂, h₃, h₄, bcs, hElen, ht', hn]
    linarith only [Nat.zero_le x.length, Nat.zero_le (x.length ^ 2),
      Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 4)]

/-! ### Reading the check on raw bit strings

`Reads` and `Checks` keep the polynomial-time map and its decoding equation together.
In a nested loop the context is the original input paired with each successive record.
None of the lemmas assumes that a successfully decoded input was encoded canonically.
-/

open DecodedInputTests

private theorem valid_check {A : Type} [BitstringEncoding A]
    {t : A → Edges} {vs : A → List ℕ} {B : A → ℕ}
    {e : A → ℕ × ℕ} {c : A → Cut} (ht : Reads t) (hv : Reads vs) (hb : Reads B)
    (he : Reads e) (hc : Reads c) : Checks (fun a => Valid (t a) (vs a) (B a) (e a) (c a)) := by
  unfold Valid
  apply Checks.and (Checks.mem he.fst hc.fst)
  apply Checks.and (Checks.mem he.snd hc.fst).not
  apply Checks.and
  · apply Checks.all ht
    have f := (Reads.self (α := A × ℕ × ℕ)).snd
    have S := hc.fst.lift (γ := ℕ × ℕ)
    have left := Checks.mem f.fst S
    have right := Checks.mem f.snd S
    simp only [Prod.ext_iff, iff_iff_implies_and_implies]
    exact ((Checks.eq f.fst he.fst.lift).and (Checks.eq f.snd he.snd.lift)).or
      ((left.imp right).and (right.imp left))
  apply Checks.and (Checks.lengthLe hc.snd hb)
  apply Checks.all hv
  apply Checks.all hv.lift
  have z := Reads.self (α := (A × ℕ) × ℕ)
  have x := z.fst.snd
  have y := z.snd
  have C := (hc.lift (γ := ℕ)).lift (γ := ℕ)
  have left := Checks.mem x C.fst
  have right := Checks.mem y C.fst
  simp only [iff_iff_implies_and_implies]
  exact (Checks.lt x y).not.or (((left.imp right).and (right.imp left)).or (Checks.edge C.snd x y))

private theorem accept_check : Checks (fun a : Input × Cert => Accept a.1 a.2) := by
  have z := Reads.self (α := Input × Cert)
  have i := z.fst
  have w := z.snd
  have t := w.snd.snd.fst
  have vs := w.snd.snd.snd.fst
  have cs := w.snd.snd.snd.snd
  unfold Accept
  apply Checks.and (Checks.colour i.fst i.snd.fst w.fst)
  apply Checks.and (Checks.colour i.fst t w.snd.fst)
  apply Checks.and (Checks.lt (.const 0) i.snd.snd)
  apply Checks.and (Checks.eq (Decoded.Readable.add (Decoded.Readable.len t) (.const 1)) i.fst)
  apply Checks.all t
  have e := (Reads.self (α := (Input × Cert) × ℕ × ℕ)).snd
  apply Checks.and (Checks.edge i.snd.fst.lift e.fst e.snd)
  apply Checks.and (Checks.mem e.fst vs.lift)
  apply Checks.and (Checks.mem e.snd vs.lift)
  apply Checks.any cs.lift
  exact valid_check t.lift.lift vs.lift.lift i.snd.snd.lift.lift e.lift Reads.self.snd

/-- **MINIMUM MAX-FLOW SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumMaxFlowSpanningTree_mem_NP :
    minimumMaxFlowSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  have es := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have ns := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable Input :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod es polyDecodable_nat)
  have cuts := polyDecodable_list (polyDecodable_prod ns es)
  have hc : PolyDecodable Cert := polyDecodable_prod es (polyDecodable_prod es
    (polyDecodable_prod es (polyDecodable_prod ns cuts)))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MinimumMaxFlowSpanningTreeFeasible i)
    hi hc (Polynomial.C 200 * (Polynomial.X + 1) ^ 4) (fun x => ?_)
    accept_check (fun _ _ h => accept_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Input) x <;> simp [minimumMaxFlowSpanningTreeDec, hx]
  · obtain ⟨w, ha, hl⟩ := accept_complete hx hg.1 hg.2
    exact ⟨w, ha, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree
