/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RuralPostmanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Forall2

/-!
# RURAL POSTMAN belongs to NP

Mark the last traversal of every edge in a feasible walk. Shorten each gap between marks to a
simple path, and do the same before the first mark. This keeps every edge, does not increase
cost and bounds the number of steps in terms of the *listed edges*, not the binary vertex count.

The certificate lists the unweighted edges and a sequence of pairs (vertex, remaining cost).
The edge list doubles as a colouring by vertex number for the GRAPH COLORING verifier, which
checks simplicity and endpoint bounds. Two shifted copies of the sequence let the verifier
check all transitions and search for each required edge. A final stationary step allows the
empty walk without allowing a stationary step to count as an edge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RuralPostman

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open SimpleGraph Walk

/-! ### Shortening walks -/

private theorem gap_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v x : V}
    {p : G.Walk u x} {q : G.Walk x v} {w : G.Walk u v}
    (hs : (p.edges ++ q.edges).Sublist w.edges) : p.bypass.length ≤ w.edges.toFinset.card := by
  rw [← length_edges, ← List.toFinset_card_of_nodup p.bypass_isPath.isTrail.edges_nodup]
  apply Finset.card_le_card
  intro e hmem
  exact List.mem_toFinset.mpr (hs.subset (List.mem_append_left _
    (p.edges_bypass_subset_edges (List.mem_toFinset.mp hmem))))

-- The prefix `p` is still waiting to be shortened. All marked edges are in `q`.
private theorem markLast {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    ∃ x, ∃ p : G.Walk u x, ∃ q : G.Walk x v,
      (p.edges ++ q.edges).Sublist w.edges ∧ w.edges ⊆ q.edges ∧
        q.length ≤ w.edges.toFinset.card * (w.edges.toFinset.card + 1) := by
  induction w with
  | nil => exact ⟨_, .nil, .nil, .refl _, fun _ h => h, le_rfl⟩
  | @cons u v z h w ih =>
    obtain ⟨x, p, q, hs, hc, hl⟩ := ih
    rw [edges_cons]
    by_cases he : s(u, v) ∈ w.edges
    · refine ⟨x, .cons h p, q, hs.cons_cons _, ?_, ?_⟩
      · exact List.cons_subset.mpr ⟨hc he, hc⟩
      · simpa [he] using hl
    · have hp := gap_bound hs
      refine ⟨u, .nil, .cons h (p.bypass.append q), ?_, ?_, ?_⟩
      · simp only [edges_nil, List.nil_append, edges_cons, edges_append]
        exact ((p.edges_bypass_sublist_edges.append_right _).trans hs).cons_cons _
      · rw [edges_cons, edges_append]
        exact List.cons_subset_cons _ (fun _ he' => List.mem_append_right _ (hc he'))
      · rw [length_cons, length_append, List.toFinset_cons,
          Finset.card_insert_of_notMem (by simpa using he)]
        nlinarith

private theorem shorten {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    ∃ t : G.Walk u v, t.edges.Sublist w.edges ∧ w.edges ⊆ t.edges ∧
      t.length ≤ (w.edges.toFinset.card + 1) ^ 2 := by
  obtain ⟨x, p, q, hs, hc, hl⟩ := markLast w
  refine ⟨p.bypass.append q, ?_, ?_, ?_⟩
  · rw [edges_append]
    exact (p.edges_bypass_sublist_edges.append_right _).trans hs
  · rw [edges_append]
    exact fun _ he' => List.mem_append_right _ (hc he')
  · have hp := gap_bound hs
    rw [length_append]
    nlinarith

/-! ### Listed edges -/

private abbrev Pair := ℕ × ℕ
private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Cert := List Pair × Pair × List Pair

private def ends (e : Edge) : Pair := (e.1, e.2.1)

private abbrev Simple (i : RuralPostmanInstance) :=
  GraphColoring.WellFormed (i.1, i.2.1.map ends, i.1)

variable {i : RuralPostmanInstance} {u v : Fin i.1}

private theorem listed_iff (a b : ℕ) :
    (∃ e ∈ i.2.1, s(a, b) = s(e.1, e.2.1)) ↔
      (a, b) ∈ i.2.1.map ends ∨ (b, a) ∈ i.2.1.map ends := by
  simp only [List.mem_map, ends, Prod.mk.injEq, Sym2.eq_iff]
  constructor
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ⟨e, he, h.1.symm, h.2.symm⟩
    · exact Or.inr ⟨e, he, h.2.symm, h.1.symm⟩
  · rintro (⟨e, he, h, k⟩ | ⟨e, he, h, k⟩)
    · exact ⟨e, he, Or.inl ⟨h.symm, k.symm⟩⟩
    · exact ⟨e, he, Or.inr ⟨k.symm, h.symm⟩⟩

private theorem listed (h : (Graph i).Adj u v) :
    ∃ e ∈ i.2.1, s(u.val, v.val) = s(e.1, e.2.1) ∧ edgeLength i s(u, v) = e.2.2 := by
  let f : Edge → Bool := fun e => decide (s(u.val, v.val) = s(e.1, e.2.1))
  have hex := (listed_iff (i := i) u.val v.val).mpr h.2
  have hf : (i.2.1.find? f).isSome := List.find?_isSome.mpr (by simpa [f] using hex)
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hf
  have hfe := List.find?_some he
  refine ⟨e, List.mem_of_find?_eq_some he, of_decide_eq_true hfe, ?_⟩
  change ((i.2.1.find? f).map (fun a => a.2.2)).getD 0 = _
  rw [he]; rfl

private theorem edge_card_le (w : (Graph i).Walk u v) : w.edges.toFinset.card ≤ i.2.1.length := by
  let L := i.2.1.map fun e => s(e.1, e.2.1)
  rw [← Finset.card_image_of_injective _ (Sym2.map.injective (Fin.val_injective (n := i.1)))]
  refine le_trans (Finset.card_le_card (t := L.toFinset) ?_) (by
    simpa [L] using List.toFinset_card_le L)
  intro e he
  obtain ⟨⟨a, b⟩, hm, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨g, hg, heq, -⟩ := listed (i := i) (u := a) (v := b)
    (w.edges_subset_edgeSet (List.mem_toFinset.mp hm))
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq.symm⟩)

private theorem unique_length (hw : Simple i) (h : (Graph i).Adj u v)
    {e : Edge} (he : e ∈ i.2.1) (hm : s(u.val, v.val) = s(e.1, e.2.1)) :
    edgeLength i s(u, v) = e.2.2 := by
  obtain ⟨g, hg, hk, hl⟩ := listed h
  rcases Sym2.eq_iff.mp (hk.symm.trans hm) with hge | hge
  · have : g = e := List.inj_on_of_nodup_map hw.1 hg he (Prod.ext hge.1 hge.2)
    exact this ▸ hl
  · have hrev := (hw.2 (ends e) (List.mem_map_of_mem he)).2.2.2
    exact (hrev (List.mem_map.mpr ⟨g, hg, Prod.ext hge.1 hge.2⟩)).elim

/-! ### The certificate on decoded data -/

private def links (a : Pair) (C : List Pair) (z : ℕ) := (a :: C).zip (C ++ [(z, 0)])

private def Step (E : List Edge) (a b : Pair) : Prop :=
  a = b ∨ ∃ e ∈ E, s(a.1, b.1) = s(e.1, e.2.1) ∧ e.2.2 + b.2 = a.2

private def Valid (E : List Edge) (L : List (Pair × Pair)) := ∀ p ∈ L, Step E p.1 p.2

private def Hits (L : List (Pair × Pair)) (r : Sym2 ℕ) :=
  ∃ p ∈ L, p.1.1 ≠ p.2.1 ∧ r = s(p.1.1, p.2.1)

private def Pass (i : RuralPostmanInstance) (c : Cert) : Prop :=
  c.1 = i.2.1.map ends ∧ Simple i ∧ 0 < i.2.2.2 ∧ c.2.1.1 < i.1 ∧ c.2.1.2 ≤ i.2.2.2 ∧
    Valid i.2.1 (links c.2.1 c.2.2 c.2.1.1) ∧
    ∀ r ∈ i.2.2.1, Hits (links c.2.1 c.2.2 c.2.1.1) s(r.1, r.2)

private theorem hits_cons (a b : Pair) (L : List (Pair × Pair)) (r : Sym2 ℕ) :
    Hits ((a, b) :: L) r ↔ (a.1 ≠ b.1 ∧ r = s(a.1, b.1)) ∨ Hits L r := by
  simp [Hits]

private def cost (w : (Graph i).Walk u v) := (w.edges.map (edgeLength i)).sum

-- Prepend one checked transition to an already realised tail.
private theorem prepend (hw : Simple i) {a b : Pair} (hs : Step i.2.1 a b)
    (w : (Graph i).Walk u v) (hu : u.val = b.1) (hc : cost w = b.2) :
    ∃ x, ∃ t : (Graph i).Walk x v, x.val = a.1 ∧ cost t = a.2 ∧
      ∀ r, r ∈ t.edges.map (Sym2.map Fin.val) ↔ (a.1 ≠ b.1 ∧ r = s(a.1, b.1)) ∨
        r ∈ w.edges.map (Sym2.map Fin.val) := by
  rcases hs with rfl | ⟨e, he, h, hl⟩
  · exact ⟨u, w, hu, hc, by simp⟩
  have hbounds := hw.2 (ends e) (List.mem_map_of_mem he)
  change e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧ _ at hbounds
  have ha : a.1 < i.1 ∧ a.1 ≠ b.1 := by
    rcases Sym2.eq_iff.mp h with h | h <;> omega
  let x : Fin i.1 := ⟨a.1, ha.1⟩
  have hadj : (Graph i).Adj x u := by
    refine ⟨fun hxu => ha.2 ((congrArg Fin.val hxu).trans hu), ?_⟩
    apply (listed_iff (i := i) x.val u.val).mp
    exact ⟨e, he, by rw [hu]; exact h⟩
  refine ⟨x, .cons hadj w, rfl, ?_, ?_⟩
  · change edgeLength i s(x, u) + cost w = _
    rw [unique_length hw hadj he (by rw [hu]; exact h), hc, hl]
  · intro r
    rw [edges_cons, List.map_cons, List.mem_cons]
    change (r = s(a.1, u.val) ∨ _) ↔ _
    simp only [hu, ne_eq, ha.2, not_false_eq_true, true_and]

private theorem realize (hw : Simple i) (v : Fin i.1) (a : Pair) (C : List Pair)
    (hs : Valid i.2.1 (links a C v.val)) :
    ∃ x, ∃ t : (Graph i).Walk x v, x.val = a.1 ∧ cost t = a.2 ∧
      ∀ r, Hits (links a C v.val) r ↔ r ∈ t.edges.map (Sym2.map Fin.val) := by
  induction C generalizing a with
  | nil =>
    obtain ⟨x, t, hx, hc, ht⟩ := prepend hw (b := (v.val, 0))
      (hs _ List.mem_cons_self) (.nil : (Graph i).Walk v v) rfl rfl
    refine ⟨x, t, hx, hc, fun r => ?_⟩
    rw [ht]
    simp [links, Hits]
  | cons b C ih =>
    change Valid _ ((a, b) :: links b C v.val) at hs
    obtain ⟨u, w, hu, hc, hhit⟩ := ih b fun p hp => hs p (List.mem_cons_of_mem _ hp)
    obtain ⟨x, t, hx, hcost, ht⟩ := prepend hw (hs _ List.mem_cons_self) w hu hc
    refine ⟨x, t, hx, hcost, fun r => ?_⟩
    change Hits ((a, b) :: links b C v.val) r ↔ _
    rw [hits_cons, hhit, ht]

private theorem sound {c : Cert} (h : Pass i c) : WellFormed i ∧ RuralPostmanFeasible i := by
  obtain ⟨E, a, C⟩ := c
  obtain ⟨-, hw, hb, ha, hl, hs, hr⟩ := h
  let v : Fin i.1 := ⟨a.1, ha⟩
  obtain ⟨x, t, hx, hc, ht⟩ := realize hw v a C hs
  have hxv : x = v := Fin.ext hx
  subst x
  refine ⟨⟨⟨hw.1, fun e he => hw.2 (ends e) (List.mem_map_of_mem he)⟩, ?_, hb⟩,
    v, t, fun r hmem => (ht _).mp (hr r hmem), hc.le.trans hl⟩
  intro r hmem
  obtain ⟨p, hp, hne, heq⟩ := hr r hmem
  rcases hs p hp with h | ⟨e, he, h, -⟩
  · exact (hne (congrArg Prod.fst h)).elim
  · exact (listed_iff (i := i) r.1 r.2).mp ⟨e, he, heq.trans h⟩

private theorem trace (w : (Graph i).Walk u v) :
    ∃ C : List Pair, C.length = w.length ∧
      (∀ b ∈ C, b.1 < i.1 ∧ b.2 ≤ cost w) ∧
      Valid i.2.1 (links (u.val, cost w) C v.val) ∧
      ∀ r ∈ w.edges.map (Sym2.map Fin.val), Hits (links (u.val, cost w) C v.val) r := by
  induction w with
  | nil => exact ⟨[], rfl, by simp, by simp [Valid, links, Step, cost], by simp⟩
  | @cons u v z h w ih =>
    obtain ⟨C, hC, hb, hs, hr⟩ := ih
    let b := (v.val, cost w)
    let a := (u.val, cost (.cons h w))
    have hcost : a.2 = edgeLength i s(u, v) + cost w := rfl
    have hle : cost w ≤ a.2 := hcost.symm ▸ Nat.le_add_left _ _
    refine ⟨b :: C, by simp [hC], ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨v.isLt, hle⟩
      · exact ⟨(hb x hx).1, (hb x hx).2.trans hle⟩
    · change Valid _ ((a, b) :: links b C z.val)
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · obtain ⟨e, he, hm, hl⟩ := listed h
        exact Or.inr ⟨e, he, hm, by rw [← hl]; exact hcost.symm⟩
      · exact hs p hp
    · intro r hmem
      change Hits ((a, b) :: links b C z.val) r
      rw [hits_cons]
      rw [edges_cons, List.map_cons, List.mem_cons] at hmem
      exact hmem.imp (fun he => ⟨fun hab => h.ne (Fin.ext hab), he⟩) (hr r)

private theorem complete (hw : WellFormed i) (hf : RuralPostmanFeasible i) :
    ∃ a C, Pass i (i.2.1.map ends, a, C) ∧ C.length ≤ (i.2.1.length + 1) ^ 2 ∧
      ∀ b ∈ a :: C, b.1 < i.1 ∧ b.2 ≤ i.2.2.2 := by
  obtain ⟨v, w, hr, hl⟩ := hf
  obtain ⟨t, hs, hc, ht⟩ := shorten w
  have hcost : cost t ≤ i.2.2.2 :=
    ((hs.map (edgeLength i)).sum_le_sum fun _ _ => Nat.zero_le _).trans hl
  obtain ⟨C, hC, hb, hv, hh⟩ := trace t
  have hsimple : Simple i := by
    refine ⟨hw.1.1, fun p hp => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact hw.1.2 e he
  refine ⟨(v.val, cost t), C, ⟨rfl, hsimple, hw.2.2, v.isLt, hcost, hv, ?_⟩,
    hC.le.trans (ht.trans (Nat.pow_le_pow_left (Nat.succ_le_succ (edge_card_le w)) _)), ?_⟩
  · intro r hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (hr r hmem)
    exact hh _ (List.mem_map.mpr ⟨e, hc he, heq⟩)
  · intro b hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨v.isLt, hcost⟩
    · exact ⟨(hb b hmem).1, (hb b hmem).2.trans hcost⟩

/-! ### Verifying raw frames -/

open GraphColoring.Verification

private abbrev Bits := List Bool

private def readPair (b : Bits) : Pair := (decodeNat (firstFrame b), decodeNat (afterFrame b))

private def readEdge (b : Bits) : Edge := (decodeNat (firstFrame b), readPair (afterFrame b))

private def same (x y u v : ℕ) : Bool :=
  (decide (x = u) && decide (y = v)) || (decide (x = v) && decide (y = u))

private def projectRaw (_ e p : Bits) : Bool :=
  decide ((readEdge e).1 = (readPair p).1) && decide ((readEdge e).2.1 = (readPair p).2)

private def edgeRaw (ab e : Bits) : Bool :=
  let a := readPair (firstFrame ab)
  let b := readPair (afterFrame ab)
  let g := readEdge e
  same a.1 b.1 g.1 g.2.1 && decide (g.2.2 + b.2 = a.2)

private def stepRaw (E a b : Bits) : Bool :=
  (decide ((readPair a).1 = (readPair b).1) && decide ((readPair a).2 = (readPair b).2)) ||
    anyF edgeRaw (delimit a ++ b) E

private def missRaw (r a b : Bits) : Bool :=
  decide ((readPair a).1 = (readPair b).1) ||
    !same (readPair r).1 (readPair r).2 (readPair a).1 (readPair b).1

-- If `y` encodes `(a, C)` it also encodes the list `a :: C`. Shift by one and finish at the
-- starting vertex with zero cost remaining.
private def shift (y : Bits) : Bits :=
  afterFrame y ++ delimit (delimit (firstFrame (firstFrame y)))

private def coveredRaw (y r : Bits) : Bool := !(all2 missRaw r y (shift y))

private def raw (x w : Bits) : Bool :=
  let n := firstFrame x
  let E := firstFrame (afterFrame x)
  let R := firstFrame (afterFrame (afterFrame x))
  let B := afterFrame (afterFrame (afterFrame x))
  let es := firstFrame w
  let y := afterFrame w
  let a := readPair (firstFrame y)
  all2 projectRaw n E es && gcCheck (delimit n ++ (delimit es ++ n)) es &&
    !B.isEmpty && decide (a.1 < decodeNat n) && !decide (decodeNat B < a.2) &&
    all2 stepRaw E y (shift y) && allF coveredRaw y R

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := RuralPostmanInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    raw q.1 q.2

private theorem pair_eq {x : Bits} {a : Pair} (h : bitDecode x = some a) : readPair x = a := by
  obtain ⟨u, v⟩ := a
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hu) (Option.some.inj hv)

private theorem edge_eq {x : Bits} {e : Edge} (h : bitDecode x = some e) : readEdge x = e := by
  obtain ⟨u, p⟩ := e
  obtain ⟨hu, hp⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hu) (pair_eq hp)

private theorem same_iff (a b u v : ℕ) : same a b u v = true ↔ s(a, b) = s(u, v) := by
  simp only [same, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Sym2.eq_iff]

private theorem lockstep {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs ys c : Bits} {as : List α} {bs : List β} (P : Bits → Bits → Bits → Bool)
    (Q : α → β → Prop) (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs)
    (h : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → (P c x y = true ↔ Q a b)) :
    all2 P c xs ys = true ↔ as.length = bs.length ∧ ∀ p ∈ as.zip bs, Q p.1 p.2 := by
  classical
  rw [all2_decode (Q := fun a b => decide (Q a b)) hx hy (fun x y a b ha hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact h x y a b ha hb)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

private theorem project_iff {x y c : Bits} {E : List Edge} {es : List Pair}
    (hx : bitDecode x = some E) (hy : bitDecode y = some es) :
    all2 projectRaw c x y = true ↔ es = E.map ends := by
  rw [lockstep projectRaw (fun e p => ends e = p) hx hy (fun x y e p he hp => by
    simp only [projectRaw, edge_eq he, pair_eq hp, Bool.and_eq_true, decide_eq_true_eq]
    rw [Prod.ext_iff]; rfl)]
  rw [eq_comm (a := es), ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff,
    List.forall₂_iff_zip]
  simp only [Prod.forall]

-- The same list supplies both the edges and their endpoint colours.
private theorem identity_coloring {n : ℕ} {es : List Pair} :
    ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) := by
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun hw => ?_⟩
  have hr : recs es es = es.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map es id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, true_and, allPairs_iff, List.pairwise_map]
  refine ⟨⟨em _, ?_⟩, ?_⟩
  · intro r hr'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hw.1.imp_of_mem fun {e f} he hf hne => (pairOk_iff _ _).mpr ?_
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    apply (hw.2 f hf).2.2.2
    rwa [show (f.2, f.1) = e from Prod.ext h.1.symm h.2.symm]

private theorem gc_iff {p q : Bits} {n : ℕ} {es : List Pair}
    (hn : bitDecode p = some n) (he : bitDecode q = some es) :
    gcCheck (delimit p ++ (delimit q ++ p)) q = true ↔ GraphColoring.WellFormed (n, es, n) := by
  simp only [gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, he, Option.map_some, identity_coloring]

private theorem step_iff {x y z : Bits} {E : List Edge} {a b : Pair}
    (hx : bitDecode x = some E) (hy : bitDecode y = some a) (hz : bitDecode z = some b) :
    stepRaw x y z = true ↔ Step E a b := by
  have h := anyF_decode (P := edgeRaw) (c := delimit y ++ z)
    (Q := fun e => same a.1 b.1 e.1 e.2.1 && decide (e.2.2 + b.2 = a.2)) hx
    (fun g e he => by simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit, pair_eq hy,
      pair_eq hz, edge_eq he])
  simp only [stepRaw, h, pair_eq hy, pair_eq hz, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, same_iff, Step, Prod.ext_iff]

private theorem shifted {y : Bits} {a : Pair} {C : List Pair}
    (hy : bitDecode y = some (a, C)) :
    bitDecode y = some (a :: C) ∧ bitDecode (shift y) = some (C ++ [(a.1, 0)]) := by
  obtain ⟨b, r, rfl, hb, hr⟩ := decoded_pair_parts hy
  constructor
  · rw [decode_list_delimit, hb, hr]; rfl
  · have hh : bitDecode (delimit (firstFrame b)) = some ((a.1, 0) : Pair) := by
      rw [← List.append_nil (delimit (firstFrame b))]
      obtain ⟨u, v⟩ := a
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
      simp only [Option.bind_some, (decode_pair_fields hb).1]
      rfl
    simp only [shift, firstFrame_delimit, afterFrame_delimit]
    change (undelimitBlocks r).bind (List.mapM bitDecode) = some C at hr
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hr
    rw [blocks_decode_sound hbs]
    generalize hg : delimit (firstFrame b) = g at hh ⊢
    rw [show (bs.map delimit).flatten ++ delimit g = ((bs ++ [g]).map delimit).flatten by simp]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm]
    simp [hh]

private theorem cover_iff {x y : Bits} {r a : Pair} {C : List Pair}
    (hx : bitDecode x = some r) (hy : bitDecode y = some (a, C)) :
    coveredRaw y x = true ↔ Hits (links a C a.1) s(r.1, r.2) := by
  obtain ⟨h₁, h₂⟩ := shifted hy
  have hm := lockstep (c := x) missRaw
    (fun u v => ¬(u.1 ≠ v.1 ∧ s(r.1, r.2) = s(u.1, v.1))) h₁ h₂ (by
      intro b c u v hu hv
      simp only [missRaw, pair_eq hx, pair_eq hu, pair_eq hv, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, same_iff]
      tauto)
  simp only [coveredRaw, Bool.not_eq_true', ← Bool.not_eq_true, hm, List.length_cons,
    List.length_append, List.length_nil, true_and, Hits, links, not_forall, not_not, exists_prop]

private theorem raw_iff {x w : Bits} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : raw x w = true ↔ Pass i c := by
  classical
  obtain ⟨n, E, R, B⟩ := i
  obtain ⟨es, a, C⟩ := c
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨hE, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hR, hB⟩ := decode_pair_fields h₂
  obtain ⟨hes, hy⟩ := decode_pair_fields hw
  obtain ⟨ha, -⟩ := decode_pair_fields hy
  obtain ⟨hy₁, hy₂⟩ := shifted hy
  have hstep := lockstep (c := firstFrame (afterFrame x)) stepRaw (Step E) hy₁ hy₂
    (fun _ _ _ _ hb hc => step_iff hE hb hc)
  have hcover := allF_decode (P := coveredRaw) (c := afterFrame w)
    (Q := fun r => decide (Hits (links a C a.1) s(r.1, r.2))) hR (fun _ _ hr => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact cover_iff hr hy)
  have hpos : (!(afterFrame (afterFrame (afterFrame x))).isEmpty) = true ↔ 0 < B := by
    rw [← Option.some.inj hB, Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff,
      Bool.not_eq_true', List.isEmpty_eq_false_iff]
  simp only [raw, Bool.and_eq_true, project_iff hE hes, gc_iff hn hes, pair_eq ha,
    hpos, hstep, hcover, Option.some.inj hn, Option.some.inj hB, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, List.all_eq_true, List.length_cons,
    List.length_append, List.length_nil, true_and, Pass, Simple, Valid, and_assoc]
  constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

/-! ### Polynomial-time implementation -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)
open StreamScan (polyPair polyAppend polyDelimit unframeBits)

private theorem polySame {x y u v : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => same (decodeNat (x s)) (decodeNat (y s)) (decodeNat (u s))
      (decodeNat (v s)) :=
  combine Bool.or (combine Bool.and (polyNatEq hx hu) (polyNatEq hy hv))
    (combine Bool.and (polyNatEq hx hv) (polyNatEq hy hu))

private theorem polyShift {y : Bits → Bits} (hy : IsPolyTime y) :
    IsPolyTime fun s => shift (y s) :=
  polyAppend (hy.comp polyAfterFrame)
    ((((hy.comp polyFirstFrame).comp polyFirstFrame).comp polyDelimit).comp polyDelimit)

private theorem polyRaw {X W : Bits → Bits} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => raw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have h₁ := A.comp F
  have h₂ := A.comp A
  have hproj : IsPolyTime fun s => projectRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatEq (h₁.comp F) (h₂.comp F)) (polyNatEq (h₁.comp h₁) (h₂.comp A))
  have he : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polySame ((F.comp F).comp F) (F.comp h₁) h₁ (h₂.comp F))
      (polyNatAdd (h₂.comp A) (F.comp h₂) ((F.comp F).comp A))
  have hs : IsPolyTime fun s => stepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.and (polyNatEq (h₁.comp F) (h₂.comp F))
      (polyNatEq (h₁.comp A) (h₂.comp A))) (polyAnyF he (polyPack h₁ h₂) F)
  have hm : IsPolyTime fun s => missRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (h₁.comp F) (h₂.comp F))
      (polyNotB (polySame (F.comp F) (F.comp A) (h₁.comp F) (h₂.comp F)))
  have hc : IsPolyTime fun s => coveredRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyAll2 hm A F (polyShift F))
  have hn := hX.comp F
  have hE := hX.comp h₁
  have hR := (hX.comp h₂).comp F
  have hB := (hX.comp h₂).comp A
  have hes := hW.comp F
  have hy := hW.comp A
  have ha := hy.comp F
  have hgc := (polyPair (polyPack hn (polyPack hes hn)) hes).comp isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyAll2 hproj hn hE hes) hgc)
      (polyNotB (hB.comp polyIsEmpty))) (polyNatLt (ha.comp F) hn))
      (polyNotB (polyNatLt hB (ha.comp A)))) (polyAll2 hs hE hy (polyShift hy)))
    (polyAllF hc hy hR)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp : PolyDecodable Pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have he : PolyDecodable Edge := polyDecodable_prod polyDecodable_nat hp
  have hi : PolyDecodable RuralPostmanInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list he)
      (polyDecodable_prod (polyDecodable_list hp) polyDecodable_nat))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hp)
    (polyDecodable_prod hp (polyDecodable_list hp))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyRaw hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have heq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [heq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Certificate size -/

private theorem pairs_bound (L : List Pair) (m : ℕ)
    (h : ∀ a ∈ L, a.1.size ≤ m ∧ a.2.size ≤ m) :
    (bitEncode L).length ≤ L.length * (6 * m + 3) := by
  rw [encoded_pairs_length]
  have hs := List.sum_le_length_nsmul
    (L.map fun p => 4 * p.1.size + 2 * p.2.size + 3) (6 * m + 3) (by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
      have := h a ha
      omega)
  simpa only [List.length_map, smul_eq_mul] using hs

private theorem cert_bound {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    {a : Pair} {C : List Pair} (hlen : C.length ≤ (i.2.1.length + 1) ^ 2)
    (hb : ∀ b ∈ a :: C, b.1 < i.1 ∧ b.2 ≤ i.2.2.2) :
    (bitEncode (i.2.1.map ends, a, C)).length ≤ 40 * (x.length + 1) ^ 3 := by
  obtain ⟨n, E, R, B⟩ := i
  have hE := decoded_middle_list_length_le hx
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨-, h₂⟩ := decode_pair_fields h₁
  obtain ⟨-, hB⟩ := decode_pair_fields h₂
  have h₀ := length_frames x
  have h₃ := length_frames (afterFrame x)
  have h₄ := length_frames (afterFrame (afterFrame x))
  have hn' := size_decodeNat_le (firstFrame x)
  have hB' := size_decodeNat_le (afterFrame (afterFrame (afterFrame x)))
  rw [Option.some.inj hn] at hn'
  rw [Option.some.inj hB] at hB'
  have hnsize : n.size ≤ x.length + 1 := by omega
  have hBsize : B.size ≤ x.length + 1 := by omega
  have he := pairs_bound (E.map ends) (x.length + 1) (by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hu, hv, -⟩ := hw.1.2 e he
    exact ⟨(Nat.size_le_size hu.le).trans hnsize, (Nat.size_le_size hv.le).trans hnsize⟩)
  have hc := pairs_bound (a :: C) (x.length + 1) (by
    intro b hmem
    obtain ⟨hu, hv⟩ := hb b hmem
    exact ⟨(Nat.size_le_size hu.le).trans hnsize, (Nat.size_le_size hv).trans hBsize⟩)
  change (delimit (bitEncode (E.map ends)) ++ bitEncode (a :: C)).length ≤ _
  rw [List.length_append, length_delimit]
  rw [List.length_map] at he
  rw [List.length_cons] at hc
  have hc' := hc.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ
    (hlen.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hE) 2))))
  have he' := he.trans (Nat.mul_le_mul_right _ hE)
  nlinarith

/-- **RURAL POSTMAN belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem ruralPostman_mem_NP :
    ruralPostmanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := RuralPostmanInstance) x with
  | none => simp [ruralPostmanDec, hx, verify]
  | some i =>
    simp only [ruralPostmanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨a, C, hp, hl, hb⟩ := complete hw hf
      refine ⟨bitEncode (i.2.1.map ends, a, C), ?_, ?_⟩
      · simpa using cert_bound hx hw hl hb
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (raw_iff hx (bitDecode_bitEncode _)).mpr hp
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hv.1.2
      exact sound ((raw_iff hx hc).mp hv.2)

end MetaMathlibExt.Complexity.NPComplete.RuralPostman
