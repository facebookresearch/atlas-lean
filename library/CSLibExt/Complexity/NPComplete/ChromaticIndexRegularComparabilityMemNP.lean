/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularComparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.Internal.EdgeListCertificates
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# CHROMATIC INDEX of k-regular comparability graphs belongs to NP

Proves `chromaticIndexRegularComparability_mem_NP`. Membership is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Computability (decodeNat encodeNat)
open MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular
  (ChromaticIndexRegularInstance Graph ChromaticIndexRegularFeasible)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top (decode_nat)
open Cslib.Complexity.PolynomialEncoding (blocks_decode_sound length_eq_of_mapM_eq_some)
open MetaMathlibExt.Complexity.NPComplete.Internal.EdgeListCertificates
  (Row edge Simple edge_lt eqN of_decode pair_eq bits_le)

/-! ### The check on decoded data -/

-- A certificate is a GRAPH COLORING certificate for the edge list with as many colors as
-- vertices, a list with one entry per vertex, and a list of rows `((u, v), c)`: an edge, in
-- one of its two directions, with a color `c`.

-- The pairs `p` and `q` share an endpoint.
private def Meet (p q : ℕ × ℕ) : Prop := p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

private def Good (k n : ℕ) (es : List (ℕ × ℕ)) (cs : List (ℕ × ℕ)) (ds : List ℕ)
    (rs : List Row) : Prop :=
  GraphColoring.Verification.ok n n es cs = true ∧ ds.length = n ∧
    2 * es.length = k * ds.length ∧
    (∀ e ∈ es, ∃ r ∈ rs, (r.1 = e ∨ r.1 = (e.2, e.1)) ∧ r.2 < k) ∧
    (∀ r ∈ rs, edge es r.1.1 r.1.2) ∧ (∀ r ∈ rs, ∀ s ∈ rs, s.1 ≠ (r.1.2, r.1.1)) ∧
    (∀ r ∈ rs, ∀ s ∈ rs, r.1.2 = s.1.1 → r.1.1 ≠ s.1.2 → ∃ t ∈ rs, t.1 = (r.1.1, s.1.2)) ∧
    ∀ r ∈ rs, ∀ s ∈ rs, r.2 = s.2 → r.1 ≠ s.1 → ¬Meet r.1 s.1

private theorem graph_adj {n : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, es)).Adj u v ↔ u ≠ v ∧ edge es u v :=
  Iff.rfl

-- A simple edge list has one edge of the graph per entry.
private theorem card_edges {n : ℕ} {es : List (ℕ × ℕ)} (hs : Simple n es)
    [Fintype (Graph (n, es)).edgeSet] : (Graph (n, es)).edgeFinset.card = es.length := by
  classical
  obtain ⟨hnd, hw⟩ := hs
  let g : {e // e ∈ es.toFinset} → Sym2 (Fin n) := fun e =>
    have h := hw e.1 (List.mem_toFinset.mp e.2)
    s(⟨e.1.1, h.1⟩, ⟨e.1.2, h.2.1⟩)
  have hinj : Function.Injective g := by
    rintro ⟨⟨a, b⟩, h₁⟩ ⟨⟨c, d⟩, h₂⟩ h
    simp only [g, Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((hw _ (List.mem_toFinset.mp h₁)).2.2.2 (List.mem_toFinset.mp h₂)).elim
  have hset : (Graph (n, es)).edgeFinset = Finset.univ.image g := by
    ext x
    induction x using Sym2.inductionOn with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases ((graph_adj u v).mp h).2 with h' | h'
        · exact ⟨⟨_, List.mem_toFinset.mpr h'⟩, rfl⟩
        · exact ⟨⟨_, List.mem_toFinset.mpr h'⟩, Sym2.eq_swap⟩
      · rintro ⟨⟨e, he⟩, h⟩
        rw [← SimpleGraph.mem_edgeSet, ← h]
        have h' := hw e (List.mem_toFinset.mp he)
        exact (graph_adj _ _).mpr ⟨fun e' => h'.2.2.1 (congrArg Fin.val e'),
          Or.inl (List.mem_toFinset.mp he)⟩
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
    List.toFinset_card_of_nodup hnd]

-- A proper edge coloring with `k` colors and a degree sum of `k n` make the graph `k`-regular.
private theorem regular_of {k n : ℕ} {es : List (ℕ × ℕ)} (hs : Simple n es)
    (hc : (Graph (n, es)).lineGraph.Colorable k) (hsum : 2 * es.length = k * n)
    [DecidableRel (Graph (n, es)).Adj] :
    ∀ v, (Graph (n, es)).degree v = k := by
  let G := Graph (n, es)
  obtain ⟨c⟩ := hc
  have hle : ∀ v ∈ (Finset.univ : Finset (Fin n)), G.degree v ≤ k := by
    intro v _
    let f : G.incidenceSet v → Fin k := fun e => c ⟨e.val, e.property.1⟩
    have hf : Function.Injective f := by
      intro e e' he
      by_contra hne
      refine c.valid (v := ⟨e.val, e.property.1⟩) (w := ⟨e'.val, e'.property.1⟩) ?_ he
      exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun h => hne (Subtype.ext (Subtype.mk.inj h)), v, e.property.2, e'.property.2⟩
    have := Fintype.card_le_of_injective f hf
    rwa [SimpleGraph.card_incidenceSet_eq_degree, Fintype.card_fin] at this
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by
    rw [G.sum_degrees_eq_twice_card_edges, card_edges hs, hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm])
  exact fun v => heq v (Finset.mem_univ v)

/-! ### Soundness -/

-- Each edge of the graph has a row with a color below `k` whose pair lists its endpoints.
private theorem row_of_edge {k n : ℕ} {es : List (ℕ × ℕ)} {rs : List Row}
    (hcov : ∀ e ∈ es, ∃ r ∈ rs, (r.1 = e ∨ r.1 = (e.2, e.1)) ∧ r.2 < k)
    (e : (Graph (n, es)).edgeSet) :
    ∃ r ∈ rs, r.2 < k ∧ ∀ v : Fin n, v ∈ (e : Sym2 (Fin n)) ↔ (v.val = r.1.1 ∨ v.val = r.1.2) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab := ((graph_adj a b).mp ((SimpleGraph.mem_edgeSet _).mp he)).2
    have key : ∀ p ∈ es, (p = (a.val, b.val) ∨ p = (b.val, a.val)) →
        ∃ r ∈ rs, r.2 < k ∧ ∀ v : Fin n, v ∈ s(a, b) ↔ (v.val = r.1.1 ∨ v.val = r.1.2) := by
      intro p hp hpe
      obtain ⟨r, hr, hre, hrk⟩ := hcov p hp
      refine ⟨r, hr, hrk, fun v => ?_⟩
      rw [Sym2.mem_iff, Fin.ext_iff, Fin.ext_iff]
      rcases hpe with rfl | rfl <;> rcases hre with h | h <;> rw [h] <;> simp only <;> tauto
    rcases hab with h | h
    · exact key _ h (Or.inl rfl)
    · exact key _ h (Or.inr rfl)

private theorem good_sound {k n : ℕ} {es cs : List (ℕ × ℕ)} {ds : List ℕ} {rs : List Row}
    (h : Good k n es cs ds rs) :
    WellFormed k (n, es) ∧ ChromaticIndexRegularFeasible k (n, es) := by
  classical
  obtain ⟨hok, hdl, hsum, hcov, hadj, hanti, htrans, hcomp⟩ := h
  have hs : Simple n es := (GraphColoring.Verification.sound hok).1
  -- The coloring: each edge takes the color of a row listing it.
  choose row hrow hrk hmem using row_of_edge (n := n) hcov
  have hfeas : ChromaticIndexRegularFeasible k (n, es) := by
    refine ⟨SimpleGraph.Coloring.mk (fun e => ⟨(row e).2, hrk e⟩) fun {e f} hef => ?_⟩
    intro hcol
    obtain ⟨hne, v, hve, hvf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hef
    have hc : (row e).2 = (row f).2 := congrArg Fin.val hcol
    have hp : (row e).1 ≠ (row f).1 := by
      intro hp
      apply hne
      apply Subtype.ext
      ext w
      rw [hmem e w, hmem f w, hp]
    refine hcomp _ (hrow e) _ (hrow f) hc hp ?_
    rcases (hmem e v).mp hve with h1 | h1 <;> rcases (hmem f v).mp hvf with h2 | h2 <;>
      simp only [Meet] <;> omega
  refine ⟨⟨⟨hs, ?_⟩, ?_⟩, hfeas⟩
  · intro v
    exact regular_of hs hfeas (by rw [hsum, hdl]) v
  · -- The comparability order: the pairs of the rows.
    let r : Fin n → Fin n → Prop := fun u v => ∃ t ∈ rs, t.1 = (u.val, v.val)
    have hirr : ∀ u, ¬r u u := fun u ⟨t, ht, he⟩ => by
      have := (edge_lt hs (hadj t ht)).2.2
      rw [he] at this
      exact this rfl
    have hstrict : IsStrictOrder (Fin n) r :=
      { irrefl := hirr
        trans := fun a b c ⟨t, ht, hte⟩ ⟨t', ht', hte'⟩ => by
          by_cases hac : a = c
          · subst hac
            exact absurd (by rw [hte, hte']) (hanti t ht t' ht')
          · obtain ⟨t'', ht'', he⟩ := htrans t ht t' ht' (by rw [hte, hte'])
              (by rw [hte, hte']; exact fun h => hac (Fin.ext h))
            exact ⟨t'', ht'', by rw [he, hte, hte']⟩ }
    refine ⟨r, hstrict, fun u v => ?_⟩
    rw [graph_adj]
    constructor
    · rintro ⟨-, h⟩
      have key : ∀ p ∈ es, (p = (u.val, v.val) ∨ p = (v.val, u.val)) → r u v ∨ r v u := by
        intro p hp hpe
        obtain ⟨t, ht, hte, -⟩ := hcov p hp
        rcases hpe with rfl | rfl <;> rcases hte with h' | h'
        · exact Or.inl ⟨t, ht, h'⟩
        · exact Or.inr ⟨t, ht, h'⟩
        · exact Or.inr ⟨t, ht, h'⟩
        · exact Or.inl ⟨t, ht, h'⟩
      rcases h with h | h
      · exact key _ h (Or.inl rfl)
      · exact key _ h (Or.inr rfl)
    · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
      · have h := hadj t ht
        rw [he] at h
        exact ⟨fun e => (edge_lt hs h).2.2 (congrArg Fin.val e), h⟩
      · have h := hadj t ht
        rw [he] at h
        exact ⟨fun e => (edge_lt hs h).2.2 (congrArg Fin.val e).symm, h.symm⟩

/-! ### Completeness -/

private theorem good_complete {k n : ℕ} {es : List (ℕ × ℕ)} (hk : 2 ≤ k)
    (hw : WellFormed k (n, es)) (hf : ChromaticIndexRegularFeasible k (n, es)) :
    ∃ cs ds rs, Good k n es cs ds rs ∧ n ≤ es.length ∧ cs.length = es.length ∧
      (∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) ∧ ds = List.replicate n 0 ∧
      rs.length = es.length ∧ ∀ t ∈ rs, t.1.1 < n ∧ t.1.2 < n ∧ t.2 < k := by
  classical
  obtain ⟨⟨hs, hreg⟩, ⟨r, hr, hiff⟩⟩ := hw
  set G := Graph (n, es)
  obtain ⟨c⟩ := hf
  -- The degree sum of a `k`-regular graph.
  have hsum : 2 * es.length = k * n := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [card_edges hs] at h
    rw [← h, Finset.sum_congr rfl fun v _ => (by convert hreg v), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  have hgc : GraphColoring.WellFormed (n, es, n) := hs
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    have := (Cslib.Complexity.Karp.edgeGraph n es).selfColoring.colorable
    rwa [Fintype.card_fin] at this
  obtain ⟨cs, hok, hcsl, hcsb⟩ := GraphColoring.Verification.complete hgc hcol
  -- The order on vertex numbers.
  let rN : ℕ → ℕ → Prop := fun a b => ∃ (ha : a < n) (hb : b < n), r ⟨a, ha⟩ ⟨b, hb⟩
  have htr : ∀ a b c, rN a b → rN b c → rN a c := fun a b c ⟨ha, _, h₁⟩ ⟨_, hc, h₂⟩ =>
    ⟨ha, hc, _root_.trans h₁ h₂⟩
  have hasym : ∀ a b, rN a b → ¬rN b a := fun a b h₁ h₂ => by
    obtain ⟨ha, _, h⟩ := htr _ _ _ h₁ h₂
    exact irrefl _ h
  have hedge : ∀ a b, edge es a b ↔ rN a b ∨ rN b a := by
    intro a b
    constructor
    · intro h
      obtain ⟨ha, hb, hne⟩ := edge_lt hs h
      rcases (hiff ⟨a, ha⟩ ⟨b, hb⟩).mp
          ((graph_adj _ _).mpr ⟨fun e => hne (congrArg Fin.val e), h⟩) with h' | h'
      · exact Or.inl ⟨ha, hb, h'⟩
      · exact Or.inr ⟨hb, ha, h'⟩
    · rintro (⟨ha, hb, h⟩ | ⟨hb, ha, h⟩)
      · exact ((graph_adj _ _).mp ((hiff ⟨a, ha⟩ ⟨b, hb⟩).mpr (Or.inl h))).2
      · exact ((graph_adj _ _).mp ((hiff ⟨a, ha⟩ ⟨b, hb⟩).mpr (Or.inr h))).2
  let orient : ℕ × ℕ → ℕ × ℕ := fun e => if rN e.1 e.2 then e else (e.2, e.1)
  -- The graph edge of a listed pair.
  have hmemE : ∀ e (he : e ∈ es),
      s((⟨e.1, (hs.2 e he).1⟩ : Fin n), ⟨e.2, (hs.2 e he).2.1⟩) ∈ G.edgeSet := fun e he =>
    (graph_adj _ _).mpr ⟨fun h => (hs.2 e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
  let toE : {e // e ∈ es} → G.edgeSet := fun e => ⟨_, hmemE e.1 e.2⟩
  let rs : List Row := es.attach.map fun e => (orient e.1, (c (toE e)).val)
  have hrs : ∀ t ∈ rs, ∃ e : {e // e ∈ es}, t = (orient e.1, (c (toE e)).val) := by
    intro t ht
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨e, rfl⟩
  have horient : ∀ e ∈ es, rN (orient e).1 (orient e).2 ∧
      (orient e = e ∨ orient e = (e.2, e.1)) := by
    intro e he
    simp only [orient]
    split_ifs with h
    · exact ⟨h, Or.inl rfl⟩
    · exact ⟨((hedge _ _).mp (Or.inl he)).resolve_left h, Or.inr rfl⟩
  have hrow : ∀ a b, rN a b → edge es a b → ∃ t ∈ rs, t.1 = (a, b) := by
    intro a b hab h
    rcases h with h | h
    · exact ⟨_, List.mem_map.mpr ⟨⟨_, h⟩, List.mem_attach _ _, rfl⟩, by simp [orient, hab]⟩
    · exact ⟨_, List.mem_map.mpr ⟨⟨_, h⟩, List.mem_attach _ _, rfl⟩,
        by simp [orient, hasym _ _ hab]⟩
  have hn : n ≤ es.length := by
    rcases Nat.eq_zero_or_pos n with h | h
    · omega
    · nlinarith
  refine ⟨cs, List.replicate n 0, rs, ⟨hok, List.length_replicate, by
    rw [List.length_replicate]; exact hsum, ?_, ?_, ?_, ?_, ?_⟩, hn, hcsl, hcsb, rfl,
    by simp [rs], ?_⟩
  · intro e he
    refine ⟨_, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, (horient e he).2,
      (c (toE ⟨e, he⟩)).isLt⟩
  · intro t ht
    obtain ⟨e, rfl⟩ := hrs t ht
    rcases (horient e.1 e.2).2 with h | h <;> rw [h]
    · exact Or.inl e.2
    · exact Or.inr e.2
  · intro t ht u hu hut
    obtain ⟨e, rfl⟩ := hrs t ht
    obtain ⟨f, rfl⟩ := hrs u hu
    have h₁ := (horient e.1 e.2).1
    have h₂ := (horient f.1 f.2).1
    simp only at hut
    rw [hut] at h₂
    exact hasym _ _ h₁ h₂
  · intro t ht u hu h₁ h₂
    obtain ⟨e, rfl⟩ := hrs t ht
    obtain ⟨f, rfl⟩ := hrs u hu
    have ha := (horient e.1 e.2).1
    have hb := (horient f.1 f.2).1
    simp only at h₁ h₂ ⊢
    rw [← h₁] at hb
    have hac := htr _ _ _ ha hb
    exact hrow _ _ hac ((hedge _ _).mpr (Or.inl hac))
  · intro t ht u hu hc hne hmeet
    obtain ⟨e, rfl⟩ := hrs t ht
    obtain ⟨f, rfl⟩ := hrs u hu
    simp only at hc hne hmeet
    have hef : toE e ≠ toE f := by
      intro h
      apply hne
      have h' := congrArg Subtype.val h
      simp only [toE, Sym2.eq_iff, Fin.mk.injEq] at h'
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [show e.1 = f.1 from Prod.ext h1 h2]
      · exact absurd (show (e.1.2, e.1.1) ∈ es by rw [h1, h2]; exact f.2)
          (hs.2 _ e.2).2.2.2
    have hadjL : G.lineGraph.Adj (toE e) (toE f) := by
      refine SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hef, ?_⟩
      have he := (horient e.1 e.2).2
      have hf := (horient f.1 f.2).2
      have hle := hs.2 _ e.2
      have hlf := hs.2 _ f.2
      have hx : ∃ x, (x = e.1.1 ∨ x = e.1.2) ∧ (x = f.1.1 ∨ x = f.1.2) := by
        simp only [Meet] at hmeet
        rcases he with he | he <;> rcases hf with hf | hf <;> rw [he, hf] at hmeet <;>
          (try simp only at hmeet) <;>
          rcases hmeet with h | h | h | h <;>
          first
          | exact ⟨_, Or.inl rfl, by omega⟩
          | exact ⟨_, Or.inr rfl, by omega⟩
      obtain ⟨x, hxe, hxf⟩ := hx
      have hxn : x < n := by rcases hxe with rfl | rfl <;> [exact hle.1; exact hle.2.1]
      refine ⟨⟨x, hxn⟩, ?_, ?_⟩
      · simp only [toE, Sym2.mem_iff, Fin.ext_iff]
        exact hxe
      · simp only [toE, Sym2.mem_iff, Fin.ext_iff]
        exact hxf
    exact c.valid hadjL (Fin.ext hc)
  · intro t ht
    obtain ⟨e, rfl⟩ := hrs t ht
    have hle := hs.2 _ e.2
    refine ⟨?_, ?_, (c (toE e)).isLt⟩ <;> rcases (horient e.1 e.2).2 with h | h <;> rw [h] <;>
      simp [hle.1, hle.2.1]

/-! ### The check on raw bit strings

Numbers are compared after decoding, so noncanonical payloads are read correctly. In each loop
the first argument is the context and the second the current frame. A raw row is
`delimit p ++ c` for a raw pair `p` and a raw color `c`. -/

-- The raw pair `e` with its two entries exchanged.
private def swapRaw (e : Bits) : Bits := delimit (afterFrame e) ++ firstFrame e

-- The row `ρ` lists the edge `e` in either direction with a color below `k`.
private def coverRow (k : ℕ) (e ρ : Bits) : Bool :=
  (MaximumLeafSpanningTree.pairEqRaw (firstFrame ρ) e ||
      MaximumLeafSpanningTree.pairEqRaw (firstFrame ρ) (swapRaw e)) &&
    decide (decodeNat (afterFrame ρ) < k)

private def coverR (k : ℕ) (R e : Bits) : Bool := anyF (coverRow k) e R

private def adjRow (E ρ : Bits) : Bool :=
  MaximumLeafSpanningTree.inListRaw E (firstFrame ρ) ||
    MaximumLeafSpanningTree.inListRaw E (swapRaw (firstFrame ρ))

private def reverseOf (ρ σ : Bits) : Bool :=
  MaximumLeafSpanningTree.pairEqRaw (firstFrame σ) (swapRaw (firstFrame ρ))

private def antiRow (R ρ : Bits) : Bool := !anyF reverseOf ρ R

-- The row `t` has the pair `p`.
private def hasPair (p t : Bits) : Bool := MaximumLeafSpanningTree.pairEqRaw (firstFrame t) p

-- The context is `delimit ρ ++ R`.
private def transRow₂ (c σ : Bits) : Bool :=
  !eqN (afterFrame (firstFrame (firstFrame c))) (firstFrame (firstFrame σ)) ||
    eqN (firstFrame (firstFrame (firstFrame c))) (afterFrame (firstFrame σ)) ||
    anyF hasPair (delimit (firstFrame (firstFrame (firstFrame c))) ++ afterFrame (firstFrame σ))
      (afterFrame c)

private def transRow (R ρ : Bits) : Bool := allF transRow₂ (delimit ρ ++ R) R

private def meetRaw (p q : Bits) : Bool :=
  eqN (firstFrame p) (firstFrame q) || eqN (firstFrame p) (afterFrame q) ||
    eqN (afterFrame p) (firstFrame q) || eqN (afterFrame p) (afterFrame q)

private def compRow₂ (ρ σ : Bits) : Bool :=
  !eqN (afterFrame ρ) (afterFrame σ) ||
    MaximumLeafSpanningTree.pairEqRaw (firstFrame ρ) (firstFrame σ) ||
    !meetRaw (firstFrame ρ) (firstFrame σ)

private def compRow (R ρ : Bits) : Bool := allF compRow₂ ρ R

-- `k` copies of the list `D`.
private def rep (k : ℕ) (D : Bits) : Bits := (List.replicate k D).flatten

-- Twice the number of edges is `k` times the length of `D`.
private def balance (k : ℕ) (E D : Bits) : Bool := all2 (fun _ _ _ => true) [] (E ++ E) (rep k D)

private def check (k : ℕ) (N E C D R : Bits) : Bool :=
  (bitDecode (α := List (ℕ × ℕ)) C).isSome && (bitDecode (α := List ℕ) D).isSome &&
    (bitDecode (α := List Row) R).isSome &&
    GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst N E) C &&
    frameCountEq N D && balance k E D && allF (coverR k) R E && allF adjRow E R &&
    allF antiRow R R && allF transRow R R && allF compRow R R

private def verify (k : ℕ) (q : Bits × Bits) : Bool :=
  (bitDecode (α := ChromaticIndexRegularInstance) q.1).isSome &&
    check k (firstFrame q.1) (afterFrame q.1) (firstFrame q.2) (firstFrame (afterFrame q.2))
      (afterFrame (afterFrame q.2))

/-! ### The raw check reads the decoded data -/

-- Every bit string of the form `delimit a ++ b` decodes as a pair of numbers.
private theorem decode_raw_pair (a b : Bits) :
    bitDecode (α := ℕ × ℕ) (delimit a ++ b) = some (decodeNat a, decodeNat b) := by
  simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, decode_nat, Option.map_some]

private theorem decode_swap {e : Bits} {p : ℕ × ℕ} (h : bitDecode e = some p) :
    bitDecode (α := ℕ × ℕ) (swapRaw e) = some (p.2, p.1) := by
  rw [swapRaw, decode_raw_pair, ← pair_eq h]

private theorem row_parts {ρ : Bits} {r : Row} (h : bitDecode ρ = some r) :
    bitDecode (α := ℕ × ℕ) (firstFrame ρ) = some r.1 ∧ decodeNat (afterFrame ρ) = r.2 :=
  ⟨(decode_pair_fields h).1, of_decode (decode_pair_fields h).2⟩

private theorem inList_eq {E e : Bits} {es : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (hE : bitDecode E = some es) (he : bitDecode e = some p) :
    MaximumLeafSpanningTree.inListRaw E e = decide (p ∈ es) := by
  rw [MaximumLeafSpanningTree.inListRaw, anyF_decode (Q := fun q => decide (p = q)) hE
    fun f q hf => MaximumLeafSpanningTree.pairEqRaw_eq he hf]
  rw [Bool.eq_iff_iff]
  simp

private theorem coverR_eq (k : ℕ) {R e : Bits} {rs : List Row} {p : ℕ × ℕ}
    (hR : bitDecode R = some rs) (he : bitDecode e = some p) :
    coverR k R e = decide (∃ r ∈ rs, (r.1 = p ∨ r.1 = (p.2, p.1)) ∧ r.2 < k) := by
  rw [coverR, anyF_decode (Q := fun r => decide ((r.1 = p ∨ r.1 = (p.2, p.1)) ∧ r.2 < k)) hR
    fun ρ r hρ => by
      obtain ⟨h1, h2⟩ := row_parts hρ
      rw [Bool.eq_iff_iff]
      simp [coverRow, MaximumLeafSpanningTree.pairEqRaw_eq h1 he,
        MaximumLeafSpanningTree.pairEqRaw_eq h1 (decode_swap he), h2]]
  rw [Bool.eq_iff_iff]
  simp

open Classical in
private theorem adjRow_eq {E ρ : Bits} {es : List (ℕ × ℕ)} {r : Row}
    (hE : bitDecode E = some es) (hρ : bitDecode ρ = some r) :
    adjRow E ρ = decide (edge es r.1.1 r.1.2) := by
  have h1 := (row_parts hρ).1
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [adjRow, inList_eq hE h1, inList_eq hE (decode_swap h1), edge]

private theorem antiRow_eq {R ρ : Bits} {rs : List Row} {r : Row} (hR : bitDecode R = some rs)
    (hρ : bitDecode ρ = some r) : antiRow R ρ = decide (∀ s ∈ rs, s.1 ≠ (r.1.2, r.1.1)) := by
  rw [antiRow, anyF_decode (Q := fun s => decide (s.1 = (r.1.2, r.1.1))) hR fun σ s hσ => by
    rw [reverseOf, MaximumLeafSpanningTree.pairEqRaw_eq (row_parts hσ).1
      (decode_swap (row_parts hρ).1)]]
  rw [Bool.eq_iff_iff]
  simp

open Classical in
private theorem transRow_eq {R ρ : Bits} {rs : List Row} {r : Row} (hR : bitDecode R = some rs)
    (hρ : bitDecode ρ = some r) :
    transRow R ρ = decide (∀ s ∈ rs, r.1.2 = s.1.1 → r.1.1 ≠ s.1.2 →
      ∃ t ∈ rs, t.1 = (r.1.1, s.1.2)) := by
  have hp := pair_eq (row_parts hρ).1
  simp only [Prod.ext_iff] at hp
  rw [transRow, allF_decode (Q := fun s => decide (r.1.2 = s.1.1 → r.1.1 ≠ s.1.2 →
      ∃ t ∈ rs, t.1 = (r.1.1, s.1.2))) hR fun σ s hσ => by
    have hq := pair_eq (row_parts hσ).1
    simp only [Prod.ext_iff] at hq
    simp only [transRow₂, firstFrame_delimit, afterFrame_delimit, eqN, hp.1, hp.2, hq.1, hq.2]
    rw [anyF_decode (Q := fun t => decide (t.1 = (r.1.1, s.1.2))) hR fun τ t hτ => by
      rw [hasPair, MaximumLeafSpanningTree.pairEqRaw_eq (row_parts hτ).1 (decode_raw_pair _ _),
        hp.1, hq.2]]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      List.any_eq_true]
    tauto]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  exact forall₂_congr fun _ _ => decide_eq_true_iff

open Classical in
private theorem compRow_eq {R ρ : Bits} {rs : List Row} {r : Row} (hR : bitDecode R = some rs)
    (hρ : bitDecode ρ = some r) :
    compRow R ρ = decide (∀ s ∈ rs, r.2 = s.2 → r.1 ≠ s.1 → ¬Meet r.1 s.1) := by
  have hp := pair_eq (row_parts hρ).1
  simp only [Prod.ext_iff] at hp
  rw [compRow, allF_decode (Q := fun s => decide (r.2 = s.2 → r.1 ≠ s.1 → ¬Meet r.1 s.1)) hR
    fun σ s hσ => by
      have hq := pair_eq (row_parts hσ).1
      simp only [Prod.ext_iff] at hq
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [compRow₂, meetRaw, eqN, MaximumLeafSpanningTree.pairEqRaw_eq (row_parts hρ).1
        (row_parts hσ).1, (row_parts hρ).2, (row_parts hσ).2, hp.1, hp.2, hq.1, hq.2, Meet,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        Bool.or_eq_false_iff, not_or]
      tauto]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  exact forall₂_congr fun _ _ => decide_eq_true_iff

private theorem balance_eq (k : ℕ) {E D : Bits} {es : List (ℕ × ℕ)} {ds : List ℕ}
    (hE : bitDecode E = some es) (hD : bitDecode D = some ds) :
    balance k E D = decide (2 * es.length = k * ds.length) := by
  obtain ⟨xs, hx, hxs⟩ := Option.bind_eq_some_iff.mp hE
  obtain ⟨ys, hy, hys⟩ := Option.bind_eq_some_iff.mp hD
  have hE' := blocks_decode_sound hx
  have hD' := blocks_decode_sound hy
  have hrep : rep k D = ((List.replicate k ys).flatten.map delimit).flatten := by
    rw [rep, hD']
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  have hEE : E ++ E = ((xs ++ xs).map delimit).flatten := by
    rw [hE']
    simp
  rw [balance, hEE, hrep, all2_frames, length_eq_of_mapM_eq_some _ hxs,
    length_eq_of_mapM_eq_some _ hys]
  rw [Bool.eq_iff_iff]
  simp [two_mul, List.length_flatten, List.sum_replicate]

private theorem check_iff (k : ℕ) {N E C D R : Bits} {es cs : List (ℕ × ℕ)} {ds : List ℕ}
    {rs : List Row} (hE : bitDecode E = some es) (hC : bitDecode C = some cs)
    (hD : bitDecode D = some ds) (hR : bitDecode R = some rs) :
    check k N E C D R = true ↔ Good k (decodeNat N) es cs ds rs := by
  classical
  have hg := MaximumLeafSpanningTree.gcCheck_eq (decode_nat N) hE hC
  have hcov : allF (coverR k) R E = true ↔
      ∀ e ∈ es, ∃ r ∈ rs, (r.1 = e ∨ r.1 = (e.2, e.1)) ∧ r.2 < k := by
    rw [allF_decode hE fun e p he => coverR_eq k hR he]
    simp
  have hadj : allF adjRow E R = true ↔ ∀ r ∈ rs, edge es r.1.1 r.1.2 := by
    rw [allF_decode hR fun ρ r hρ => adjRow_eq hE hρ, List.all_eq_true]
    exact forall₂_congr fun _ _ => decide_eq_true_iff
  have hanti : allF antiRow R R = true ↔ ∀ r ∈ rs, ∀ s ∈ rs, s.1 ≠ (r.1.2, r.1.1) := by
    rw [allF_decode hR fun ρ r hρ => antiRow_eq hR hρ]
    simp
  have htr : allF transRow R R = true ↔ ∀ r ∈ rs, ∀ s ∈ rs, r.1.2 = s.1.1 → r.1.1 ≠ s.1.2 →
      ∃ t ∈ rs, t.1 = (r.1.1, s.1.2) := by
    rw [allF_decode hR fun ρ r hρ => transRow_eq hR hρ]
    simp
  have hcomp : allF compRow R R = true ↔
      ∀ r ∈ rs, ∀ s ∈ rs, r.2 = s.2 → r.1 ≠ s.1 → ¬Meet r.1 s.1 := by
    rw [allF_decode hR fun ρ r hρ => compRow_eq hR hρ]
    simp
  unfold check Good
  rw [hC, hD, hR, hg, frameCountEq_decode hD, balance_eq k hE hD]
  simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, hcov, hadj,
    hanti, htr, hcomp, and_assoc]

/-! ### The verifier is polynomial-time -/

section Poly

variable {X Y : Bits → Bits}

private theorem polyLtK (k : ℕ) (hX : IsPolyTime X) :
    IsPolyTime fun s => decide (decodeNat (X s) < k) := by
  have h := polyNatLt hX (polyConst (encodeNat k))
  simpa only [Computability.decode_encodeNat] using h

private theorem polySwap (hX : IsPolyTime X) : IsPolyTime fun s => swapRaw (X s) :=
  polyPack (hX.comp polyAfterFrame) (hX.comp polyFirstFrame)

private theorem polyPairEq (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => MaximumLeafSpanningTree.pairEqRaw (X s) (Y s) :=
  combine Bool.and (polyNatEq (hX.comp polyFirstFrame) (hY.comp polyFirstFrame))
    (polyNatEq (hX.comp polyAfterFrame) (hY.comp polyAfterFrame))

private theorem polyInList (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => MaximumLeafSpanningTree.inListRaw (X s) (Y s) :=
  polyAnyF (polyPairEq polyFirstFrame polyAfterFrame) hY hX

private theorem polyRep (k : ℕ) (hX : IsPolyTime X) : IsPolyTime fun s => rep k (X s) := by
  induction k with
  | zero => exact polyConst []
  | succ k ih =>
    have h := polyAppend hX ih
    simpa only [rep, List.replicate_succ, List.flatten_cons] using h

private theorem polyCheck (k : ℕ) {N E C D R : Bits → Bits} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hC : IsPolyTime C) (hD : IsPolyTime D) (hR : IsPolyTime R) :
    IsPolyTime fun s => check k (N s) (E s) (C s) (D s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hn := polyDecodable_nat
  have pairs := polyDecodable_prod hn hn
  have hd := combine Bool.and (combine Bool.and (polyDecodable_list pairs _ hC)
    (polyDecodable_list hn _ hD)) (polyDecodable_list (polyDecodable_prod pairs hn) _ hR)
  have hgc := (polyPair (polyAppend (polyAppend (hN.comp polyDelimit) (hE.comp polyDelimit)) hN)
    hC).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hbal : IsPolyTime fun s => balance k (E s) (D s) :=
    polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst [])
      (polyAppend hE hE) (polyRep k hD)
  have af := a.comp f
  have hcovRow : IsPolyTime fun s => coverRow k (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.or (polyPairEq af f) (polyPairEq af (polySwap f)))
      (polyLtK k (a.comp a))
  have hcov : IsPolyTime fun s => coverR k (firstFrame s) (afterFrame s) :=
    polyAnyF hcovRow a f
  have hadj : IsPolyTime fun s => adjRow (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyInList f af) (polyInList f (polySwap af))
  have hrev : IsPolyTime fun s => reverseOf (firstFrame s) (afterFrame s) :=
    polyPairEq af (polySwap (f.comp f))
  have hanti : IsPolyTime fun s => antiRow (firstFrame s) (afterFrame s) :=
    polyNotB (polyAnyF hrev a f)
  have hpair : IsPolyTime fun s => hasPair (firstFrame s) (afterFrame s) :=
    polyPairEq af f
  have hp := (f.comp f).comp f
  have htr₂ : IsPolyTime fun s => transRow₂ (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNotB (polyNatEq (hp.comp a) (af.comp f)))
      (polyNatEq (hp.comp f) (af.comp a)))
      (polyAnyF hpair (polyPack (hp.comp f) (af.comp a)) (f.comp a))
  have htr : IsPolyTime fun s => transRow (firstFrame s) (afterFrame s) :=
    polyAllF htr₂ (polyPack a f) f
  have ff := f.comp f
  have hmeet : IsPolyTime fun s =>
      meetRaw (firstFrame (firstFrame s)) (firstFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatEq (ff.comp f) (af.comp f)) (polyNatEq (ff.comp f) (af.comp a)))
      (polyNatEq (ff.comp a) (af.comp f))) (polyNatEq (ff.comp a) (af.comp a))
  have hcomp₂ : IsPolyTime fun s => compRow₂ (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNotB (polyNatEq (f.comp a) (a.comp a)))
      (polyPairEq ff af)) (polyNotB hmeet)
  have hcomp : IsPolyTime fun s => compRow (firstFrame s) (afterFrame s) :=
    polyAllF hcomp₂ a f
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and hd hgc) (polyFrameCountEq hN hD)) hbal)
    (polyAllF hcov hR hE)) (polyAllF hadj hE hR)) (polyAllF hanti hR hR)) (polyAllF htr hR hR))
    (polyAllF hcomp hR hR)

private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have hn := polyDecodable_nat
  have hd : PolyDecodable ChromaticIndexRegularInstance :=
    polyDecodable_prod hn (polyDecodable_list (polyDecodable_prod hn hn))
  have h := combine Bool.and (hd _ x) (polyCheck k (x.comp f) (x.comp a) (w.comp f)
    ((w.comp a).comp f) ((w.comp a).comp a))
  apply polyFromRaw h
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

end Poly

/-! ### The certificate bound and membership -/

private noncomputable def bound (k : ℕ) : Polynomial ℕ :=
  Polynomial.C (2 * k + 60) * (Polynomial.X + 1) ^ 2

private theorem cert_size {k L n : ℕ} {es cs : List (ℕ × ℕ)} {rs : List Row}
    (hL : es.length ≤ L) (hn : n ≤ es.length) (hsz : n.size ≤ L + 1)
    (hcsl : cs.length = es.length) (hcsb : ∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length)
    (hrl : rs.length = es.length) (hrb : ∀ t ∈ rs, t.1.1 < n ∧ t.1.2 < n ∧ t.2 < k) :
    (delimit (bitEncode cs) ++ (delimit (bitEncode (List.replicate n 0)) ++ bitEncode rs)).length ≤
      (bound k).eval L := by
  have hC := GraphColoring.Verification.witness_length_le cs (2 * es.length) hcsb
  have hD := MaximumLeafSpanningTree.length_encode_list_le (List.replicate n 0) (B := 0)
    fun v hv => by rw [List.eq_of_mem_replicate hv]; exact bits_le 0
  have hs : ∀ v, v < n → (bitEncode v).length ≤ L + 1 := fun v hv => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size hv.le).trans hsz
  have hR := MaximumLeafSpanningTree.length_encode_list_le rs (B := 6 * L + 9 + k) fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hrb t ht
    change (delimit (delimit (bitEncode t.1.1) ++ bitEncode t.1.2) ++ bitEncode t.2).length ≤ _
    simp only [List.length_append, length_delimit]
    have := hs _ h1
    have := hs _ h2
    have := (bits_le t.2).trans h3.le
    omega
  rw [hcsl] at hC
  rw [hrl] at hR
  simp only [List.length_replicate] at hD
  simp only [List.length_append, length_delimit, bound, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have h1 : es.length * (6 * (2 * es.length) + 3) ≤ L * (12 * L + 3) := by nlinarith
  have h2 : es.length * (2 * (6 * L + 9 + k) + 1) ≤ L * (2 * (6 * L + 9 + k) + 1) :=
    Nat.mul_le_mul_right _ hL
  nlinarith

private theorem check_decodes {k : ℕ} {N E C D R : Bits} (h : check k N E C D R = true) :
    (bitDecode (α := List (ℕ × ℕ)) C).isSome ∧ (bitDecode (α := List ℕ) D).isSome ∧
      (bitDecode (α := List Row) R).isSome := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  tauto

/-- **CHROMATIC INDEX of k-regular comparability graphs belongs to NP for every fixed `k ≥ 3`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem chromaticIndexRegularComparability_mem_NP (k : ℕ) (_hk : 3 ≤ k) :
    chromaticIndexRegularComparabilityDec k ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound k, verify k, polyVerify k, fun x => ?_⟩
  cases hx : bitDecode (α := ChromaticIndexRegularInstance) x with
  | none => simp [chromaticIndexRegularComparabilityDec, verify, hx]
  | some i =>
    obtain ⟨n, es⟩ := i
    obtain ⟨N, E, rfl, hN, hE⟩ := decoded_pair_parts hx
    obtain rfl : decodeNat N = n := of_decode hN
    simp only [chromaticIndexRegularComparabilityDec, hx, decide_eq_true_eq, verify,
      Option.isSome_some, Bool.true_and, firstFrame_delimit, afterFrame_delimit]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, ds, rs, hgood, hn, hcsl, hcsb, rfl, hrl, hrb⟩ :=
        good_complete (by omega) hw hf
      refine ⟨delimit (bitEncode cs) ++ (delimit (bitEncode (List.replicate (decodeNat N) 0)) ++
        bitEncode rs), cert_size ?_ hn ?_ hcsl hcsb hrl hrb, ?_⟩
      · have := decoded_list_length_le hE
        simp only [List.length_append, length_delimit]
        omega
      · have := MinimumEquivalentDigraph.size_decodeNat_le N
        simp only [List.length_append, length_delimit]
        omega
      · simpa only [firstFrame_delimit, afterFrame_delimit] using
          (check_iff k (N := N) hE (bitDecode_bitEncode cs) (bitDecode_bitEncode _)
            (bitDecode_bitEncode rs)).mpr hgood
    · rintro ⟨w, -, hc⟩
      obtain ⟨hC, hD, hR⟩ := check_decodes hc
      obtain ⟨cs, hC⟩ := Option.isSome_iff_exists.mp hC
      obtain ⟨ds, hD⟩ := Option.isSome_iff_exists.mp hD
      obtain ⟨rs, hR⟩ := Option.isSome_iff_exists.mp hR
      exact good_sound ((check_iff k hE hC hD hR).mp hc)

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability
