/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuitDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CIRCUIT on line graphs of bipartite graphs belongs to NP

The certificate lists the vertices in cyclic order and gives each vertex a pair of labels.
These are the endpoints of its edge in a bipartite root, with a separate alphabet on each side.
Only equality of labels on the same side matters, so each alphabet needs at most `n` labels,
even if the original root has arbitrarily many isolated vertices.

We encode a vertex `v` in the tour as the spoke `(v, n)`. This lets the graph coloring verifier
check for repetitions both in the edge list and in the tour, using each list as its own coloring.
The tour has length `n`, which is polynomially bounded on yes-instances because the cycle uses
`n` distinct edges from the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuit

open HamiltonianCycleUndirected SimpleGraph
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Pair := ℕ × ℕ
private abbrev Bits := List Bool

variable {n : ℕ}

/-! ### Certificates for bipartite roots -/

private def Layout (G : SimpleGraph (Fin n)) (f : Fin n → Pair) : Prop :=
  ∀ u v, u ≠ v → f u ≠ f v ∧ (G.Adj u v ↔ (f u).1 = (f v).1 ∨ (f u).2 = (f v).2)

private theorem compress {α : Type} (f : Fin n → α) :
    ∃ g : Fin n → Fin n, ∀ u v, g u = g v ↔ f u = f v := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (Fintype.card_range_le f)
  exact ⟨fun u => e (Set.rangeFactorization f u), fun u v =>
    e.injective.eq_iff.trans Subtype.ext_iff⟩

private theorem labels_of_root {G : SimpleGraph (Fin n)} (h : IsBipartiteLineGraph G) :
    ∃ f : Fin n → Pair, Layout G f ∧ ∀ u, (f u).1 < n ∧ (f u).2 < n := by
  obtain ⟨k, H, ⟨c⟩, ⟨e⟩⟩ := h
  have orient (d : H.edgeSet) : ∃ x y, d.val = s(x, y) ∧ c x = 0 ∧ c y = 1 := by
    obtain ⟨d, hd⟩ := d
    induction d using Sym2.inductionOn with
    | _ x y =>
      have hxy := c.valid ((H.mem_edgeSet).mp hd)
      change ∃ a b, s(x, y) = s(a, b) ∧ c a = 0 ∧ c b = 1
      by_cases hx : c x = 0
      · exact ⟨x, y, rfl, hx, by omega⟩
      · exact ⟨y, x, Sym2.eq_swap, by omega, by omega⟩
  choose l r he hl hr using fun u => orient (e u)
  obtain ⟨a, ha⟩ := compress l
  obtain ⟨b, hb⟩ := compress r
  refine ⟨fun u => (a u, b u), ?_, fun u => ⟨(a u).isLt, (b u).isLt⟩⟩
  intro u v huv
  have hne : e u ≠ e v := e.injective.ne huv
  have disj (i j : Fin n) : l i ≠ r j := fun h => by
    have := congrArg c h
    rw [hl, hr] at this
    contradiction
  constructor
  · intro eq
    have h₁ := (ha u v).mp (Fin.ext (congrArg Prod.fst eq))
    have h₂ := (hb u v).mp (Fin.ext (congrArg Prod.snd eq))
    apply hne
    exact Subtype.ext (by rw [he, he, h₁, h₂])
  · rw [← e.map_adj_iff, lineGraph_adj_iff_exists, and_iff_right hne, he, he]
    simp only [Sym2.mem_iff, Fin.val_inj, ha, hb]
    simp [or_and_right, exists_or, disj, (disj v u).symm]

private theorem root_of_labels {G : SimpleGraph (Fin n)} {f : Fin n → Pair}
    (h : Layout G f) : IsBipartiteLineGraph G := by
  obtain ⟨a, ha⟩ := compress (fun u => (f u).1)
  obtain ⟨b, hb⟩ := compress (fun u => (f u).2)
  let d : Fin n → Sym2 (Fin n ⊕ Fin n) := fun u => s(Sum.inl (a u), Sum.inr (b u))
  let H := fromEdgeSet (Set.range d)
  have bip : H.Colorable 2 := by
    refine ⟨Coloring.mk (Sum.elim (fun _ => 0) (fun _ => 1)) ?_⟩
    intro x y hxy
    obtain ⟨u, hu⟩ := ((fromEdgeSet_adj _).mp hxy).1
    rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  let edge : Fin n → H.edgeSet := fun u => ⟨d u, (fromEdgeSet_adj _).mpr
    ⟨⟨u, rfl⟩, by simp⟩⟩
  have inj : Function.Injective edge := by
    intro u v eq
    by_contra huv
    apply (h u v huv).1
    have hd : d u = d v := congrArg Subtype.val eq
    simpa [d, Sym2.eq_iff, ha, hb, Prod.ext_iff] using hd
  have surj : Function.Surjective edge := by
    rintro ⟨p, hp⟩
    rw [show H = fromEdgeSet (Set.range d) from rfl, edgeSet_fromEdgeSet] at hp
    obtain ⟨u, hu⟩ := hp.1
    exact ⟨u, Subtype.ext hu⟩
  let iso : G ≃g H.lineGraph := {
    toEquiv := Equiv.ofBijective edge ⟨inj, surj⟩
    map_rel_iff' := by
      intro u v
      change H.lineGraph.Adj (edge u) (edge v) ↔ G.Adj u v
      by_cases heq : u = v
      · subst v; simp
      rw [lineGraph_adj_iff_exists, and_iff_right (inj.ne heq), (h u v heq).2]
      simp [edge, d, Sym2.mem_iff, or_and_right, ha, hb]
  }
  let t := Iso.map (Fintype.equivFin _) H
  exact ⟨_, _, Colorable.of_hom t.symm.toHom bip, ⟨iso.trans t.lineGraph⟩⟩

/-! ### Raw certificate checks -/

-- Check the graph with the identity coloring: the colors are the endpoints themselves.
private def simple (N E : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E

open GraphColoring.Verification in
private theorem simple_iff {N E : Bits} {es : List Pair} (he : bitDecode E = some es) :
    simple N E = true ↔ GraphColoring.WellFormed (decodeNat N, es, decodeNat N) := by
  have hd : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit E ++ N)) = some (decodeNat N, es, decodeNat N) := by
    have hn : bitDecode (α := ℕ) N = some (decodeNat N) := rfl
    have valid : (bitDecode (α := ℕ × List Pair × ℕ)
        (delimit N ++ (delimit E ++ N))).isSome = true := by
      simp only [decode_pair_isSome, undelimit_delimit, firstFrame_delimit, afterFrame_delimit,
        he, hn, Option.isSome_some, Bool.and_self]
    obtain ⟨⟨m, ds, k⟩, h⟩ := Option.isSome_iff_exists.mp valid
    obtain ⟨hm, ht⟩ := decode_pair_fields h
    obtain ⟨hd, hk⟩ := decode_pair_fields ht
    simp only [firstFrame_delimit, afterFrame_delimit, he, hn, Option.some.injEq] at hm hd hk
    rwa [← hm, ← hd, ← hk] at h
  rw [simple, gcCheck, hd, he]
  refine ⟨fun h => (sound h).1, fun hw => ?_⟩
  let f : Pair → GraphColoring.Verification.Rec := fun e => (e.1, e.2, e.1, e.2)
  have recEq : recs es es = es.map f := by simpa using recs_map es id
  change ok _ _ _ _ = true
  rw [ok, recEq]
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, List.all_eq_true,
    allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne _ _⟩, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hr
    obtain ⟨h₁, h₂, h₃, _⟩ := hw.2 e he'
    exact (single_iff _ _ _).mpr ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
  · apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hw.1)
    intro e d he' hd' hne
    rw [pairOk_iff]
    refine ⟨fun H => hne (Prod.ext H.1 H.2), ?_, id, id, id, id⟩
    intro H
    have eq : (e.2, e.1) = d := Prod.ext H.2 H.1
    exact (hw.2 e he').2.2.2 (eq.symm ▸ hd')

private def spoke (v : Fin n) : Pair := (v, n)

private def sameEdge (p e : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
  decide (decodeNat (afterFrame p) = decodeNat (afterFrame e))

private def linked (E u v : Bits) : Bool :=
  !decide (decodeNat u = decodeNat v) &&
    (anyF sameEdge (delimit u ++ v) E || anyF sameEdge (delimit v ++ u) E)

private def label (R : Bits) (i : ℕ) : Pair :=
  let p := frameAt (encodeNat i) R
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

-- A row carries the edge list and the table of endpoint labels, then the first vertex.
private def compatible (ctx t : Bits) : Bool :=
  let E := firstFrame ctx
  let R := firstFrame (afterFrame ctx)
  let u := afterFrame (afterFrame ctx)
  let v := firstFrame t
  let p := frameAt u R
  let q := frameAt v R
  let left := decide (decodeNat (firstFrame p) = decodeNat (firstFrame q))
  let right := decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))
  decide (decodeNat u = decodeNat v) || (!(left && right) && (linked E u v == (left || right)))

private def row (ctx s : Bits) : Bool :=
  let W := firstFrame ctx
  let E := firstFrame (afterFrame ctx)
  let R := afterFrame (afterFrame ctx)
  allF compatible (delimit E ++ (delimit R ++ firstFrame s)) W

private def along (E s t : Bits) : Bool := linked E (firstFrame s) (firstFrame t)

-- The input has fields `N` (vertex count) and `E` (edges). The witness supplies `B` (a bound
-- for the endpoints of the spokes, normally `n + 1`), `W` (the tour of spokes) and `R` (the
-- label table in vertex order). Even a malformed `R` gives a total labeling via `frameAt`;
-- soundness needs only the pairwise checks on those labels, not a canonical table.
private def fields (N E B W R : Bits) : Bool :=
  decide (decodeNat (encodeNat 2) < decodeNat N) && simple N E && simple B W &&
  frameCountEq N W &&
  allF (fun k s => decide (decodeNat (firstFrame s) < decodeNat k) &&
    decide (decodeNat (afterFrame s) = decodeNat k)) N W &&
  allF row (delimit W ++ (delimit E ++ R)) W &&
  all2 along E W (afterFrame W ++ delimit (firstFrame W))

private def verify (q : Bits × Bits) : Bool :=
  let W := firstFrame (afterFrame q.2)
  (bitDecode (α := HamiltonianCycleUndirectedInstance) q.1).isSome &&
    (bitDecode (α := List Pair) W).isSome &&
    fields (firstFrame q.1) (afterFrame q.1) (firstFrame q.2) W (afterFrame (afterFrame q.2))

/-! ### Interpreting the checks on decoded data -/

private theorem endpoints {s : Bits} {p : Pair} (hs : bitDecode s = some p) :
    decodeNat (firstFrame s) = p.1 ∧ decodeNat (afterFrame s) = p.2 :=
  ⟨Option.some.inj (decode_pair_fields hs).1, Option.some.inj (decode_pair_fields hs).2⟩

private def arc (es : List Pair) (i j : ℕ) : Bool :=
  decide (i ≠ j ∧ ((i, j) ∈ es ∨ (j, i) ∈ es))

private theorem arc_iff (es : List Pair) (i j : Fin n) :
    arc es i j = true ↔ (Graph (n, es)).Adj i j := by
  simp only [arc, decide_eq_true_eq, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj,
    ne_eq, Fin.val_inj]

private theorem linked_eq {E : Bits} {es : List Pair} (he : bitDecode E = some es) (u v : Bits) :
    linked E u v = arc es (decodeNat u) (decodeNat v) := by
  have occurs (x y : Bits) : anyF sameEdge (delimit x ++ y) E =
      decide ((decodeNat x, decodeNat y) ∈ es) := by
    rw [anyF_decode (Q := fun e => decide ((decodeNat x, decodeNat y) = e)) he]
    · rw [Bool.eq_iff_iff]
      simp
    · intro s p hs
      simp [sameEdge, (endpoints hs).1, (endpoints hs).2, Prod.ext_iff]
  rw [Bool.eq_iff_iff]
  simp [linked, occurs, arc]

private def fit (es : List Pair) (R : Bits) (i j : ℕ) : Bool :=
  let x := label R i
  let y := label R j
  decide (i = j) || (!(decide (x.1 = y.1) && decide (x.2 = y.2)) &&
    (arc es i j == (decide (x.1 = y.1) || decide (x.2 = y.2))))

private theorem rows_iff {E W : Bits} {es : List Pair} {vs : List (Fin n)}
    (he : bitDecode E = some es) (hw : bitDecode W = some (vs.map spoke))
    (hm : ∀ u, u ∈ vs) (R : Bits) :
    allF row (delimit W ++ (delimit E ++ R)) W = true ↔
      Layout (Graph (n, es)) (fun u => label R u) := by
  rw [allF_decode (Q := fun p => (vs.map spoke).all fun q => fit es R p.1 q.1) hw]
  · simp only [List.all_eq_true, List.forall_mem_map, hm, forall_const, spoke]
    unfold Layout
    apply forall_congr' fun u => forall_congr' fun v => ?_
    by_cases huv : u = v
    · subst v; simp [fit]
    simp only [fit, Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj, huv, false_or,
      Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, ne_eq, Prod.ext_iff, not_false_eq_true,
      true_implies]
    rw [Bool.eq_iff_iff, Bool.eq_iff_iff (a := arc es u v), arc_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true,
      iff_false]
  · intro s p hs
    simp only [row, firstFrame_delimit, afterFrame_delimit]
    apply allF_decode hw
    intro t q ht
    have atLabel (j : Bits) : frameAt j R = frameAt (encodeNat (decodeNat j)) R := by
      simp [frameAt]
    simp only [compatible, firstFrame_delimit, afterFrame_delimit, linked_eq he,
      atLabel (firstFrame s), atLabel (firstFrame t), (endpoints hs).1, (endpoints ht).1,
      fit, label]
    rfl

-- Rotate the raw frames, not the decoded numbers. Their binary representations need not be
-- canonical. The single parallel scan therefore also checks the closing edge.
private theorem tour_iff {E W : Bits} {es : List Pair} (he : bitDecode E = some es)
    {u : Fin n} {vs : List (Fin n)} (hw : bitDecode W = some ((u :: vs).map spoke)) :
    all2 along E W (afterFrame W ++ delimit (firstFrame W)) = true ↔
      (u :: (vs ++ [u])).IsChain (Graph (n, es)).Adj := by
  have rot : bitDecode (afterFrame W ++ delimit (firstFrame W)) =
      some ((vs ++ [u]).map spoke) := by
    change (undelimitBlocks W).bind (List.mapM (bitDecode (α := Pair))) = _ at hw
    obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp hw
    rw [blocks_decode_sound hb]
    cases bs with
    | nil => simp at hd
    | cons b bs =>
      have hall := List.mapM_eq_some_iff_forall₂.mp hd
      cases hall with
      | cons hb' htail =>
        have ht := List.mapM_eq_some_iff_forall₂.mpr htail
        simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit]
        have rep : (bs.map delimit).flatten ++ delimit b = ((bs ++ [b]).map delimit).flatten :=
          by simp
        rw [rep]
        change (undelimitBlocks _).bind (List.mapM (bitDecode (α := Pair))) = _
        rw [undelimitBlocks_flatten_delimit]
        simp [List.mapM_append, ht, hb']
  rw [all2_decode (Q := fun p q => arc es p.1 q.1) hw rot]
  · simp only [List.length_map, List.length_cons, List.length_append, List.length_nil,
      decide_true, Bool.true_and, List.zip_map, List.all_eq_true, List.forall_mem_map,
      Prod.map_fst, Prod.map_snd, spoke, arc_iff]
    suffices ∀ (a : Fin n) (l : List (Fin n)),
        (∀ p ∈ (a :: l).zip (l ++ [u]), (Graph (n, es)).Adj p.1 p.2) ↔
          (a :: (l ++ [u])).IsChain (Graph (n, es)).Adj from this u vs
    intro a l
    induction l generalizing a with
    | nil => simp
    | cons b l ih =>
      simp only [List.cons_append, List.zip_cons_cons, List.forall_mem_cons,
        List.isChain_cons_cons, ih]
  · intro s t p q hs ht
    simp only [along, linked_eq he, (endpoints hs).1, (endpoints ht).1]

/-! ### Running time on arbitrary bit strings -/

private theorem polyLinked {E u v : Bits → Bits} (he : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => linked (E s) (u s) (v s) := by
  have h : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame))
  exact combine Bool.and (polyNotB (polyNatEq hu hv)) (combine Bool.or
    (polyAnyF h (polyPack hu hv) he) (polyAnyF h (polyPack hv hu) he))

private theorem polyRows : IsPolyTime fun s => row (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hr := (F.comp A).comp F
  have hu := (F.comp A).comp A
  have hv := A.comp F
  have hp := polyFrameAt hu hr
  have hq := polyFrameAt hv hr
  have hl := polyNatEq (hp.comp F) (hq.comp F)
  have hd := polyNatEq (hp.comp A) (hq.comp A)
  have h : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq hu hv) (combine Bool.and (polyNotB (combine Bool.and hl hd))
      (combine (· == ·) (polyLinked (F.comp F) hu hv) (combine Bool.or hl hd)))
  exact polyAllF h (polyPack hr (polyPack hu hv)) (F.comp F)

private theorem polyVerify : IsPolyTime verify := by
  have U : IsPolyTime unframeBits := polyBlocks _ _ _
  have F := polyFirstFrame
  have A := polyAfterFrame
  have X := F.comp U
  have Y := A.comp U
  have N := X.comp F
  have E := X.comp A
  have B := Y.comp F
  have W := (Y.comp A).comp F
  have R := (Y.comp A).comp A
  have lists := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hs {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun t => simple (a t) (b t) :=
    (polyPair (polyPack ha (polyPack hb ha)) hb).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hStep : IsPolyTime fun s => along (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyLinked F ((A.comp F).comp F) ((A.comp A).comp F)
  have h₁ := combine Bool.and (polyNatLt (polyConst (encodeNat 2)) N) (hs N E)
  have h₂ := combine Bool.and (combine Bool.and h₁ (hs B W)) (polyFrameCountEq N W)
  have h₃ := combine Bool.and h₂ (polyAllF (P := fun k s =>
    decide (decodeNat (firstFrame s) < decodeNat k) &&
    decide (decodeNat (afterFrame s) = decodeNat k)) (combine Bool.and
      (polyNatLt (A.comp F) F) (polyNatEq (A.comp A) F)) N W)
  have h₄ := combine Bool.and h₃ (polyAllF polyRows (polyPack W (polyPack E R)) W)
  have h₅ := combine Bool.and h₄ (polyAll2 hStep E W
    (polyAppend (W.comp A) ((W.comp F).comp polyDelimit)))
  have h := combine Bool.and (combine Bool.and ((polyDecodable_prod polyDecodable_nat lists) _ X)
    (lists _ W)) h₅
  apply polyFromRaw h
  rintro ⟨x, y⟩
  have enc : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [Function.comp_apply, enc, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### Soundness and completeness -/

private theorem fields_iff {N E B W R : Bits} {es ws : List Pair}
    (hn : decodeNat N = n) (he : bitDecode E = some es) (hw : bitDecode W = some ws) :
    fields N E B W R = true ↔ 3 ≤ n ∧ GraphColoring.WellFormed (n, es, n) ∧
      GraphColoring.WellFormed (decodeNat B, ws, decodeNat B) ∧ ws.length = n ∧
      (∀ p ∈ ws, p.1 < n ∧ p.2 = n) ∧ allF row (delimit W ++ (delimit E ++ R)) W = true ∧
      all2 along E W (afterFrame W ++ delimit (firstFrame W)) = true := by
  unfold fields
  rw [allF_decode (Q := fun p => decide (p.1 < n) && decide (p.2 = n)) hw]
  · simp only [Bool.and_eq_true, decode_encodeNat, decide_eq_true_eq, simple_iff he, simple_iff hw,
      frameCountEq_decode hw, hn, List.all_eq_true, and_assoc]
    rfl
  · intro s p hs
    simp only [hn, (endpoints hs).1, (endpoints hs).2]

private theorem covers {vs : List (Fin n)} (nd : vs.Nodup) (hl : vs.length = n) :
    ∀ u, u ∈ vs := by
  have h := Finset.eq_univ_of_card vs.toFinset (by rw [List.toFinset_card_of_nodup nd,
    Fintype.card_fin, hl])
  intro u
  rw [← List.mem_toFinset, h]
  exact Finset.mem_univ u

private theorem sound {x w : Bits} {es : List Pair} (hx : bitDecode x = some (n, es))
    (h : verify (x, w) = true) :
    WellFormed (n, es) ∧ HamiltonianCycleUndirectedFeasible (n, es) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨_, ws, hw⟩, h⟩ := h
  obtain ⟨h₃, hE, hW, hl, hs, hr, ht⟩ := (fields_iff (Option.some.inj hn) he hw).mp h
  let vs := ws.attach.map fun p => (⟨p.val.1, (hs p.val p.property).1⟩ : Fin n)
  have hvs : vs.map spoke = ws := by
    have eq : (fun p : {p // p ∈ ws} => spoke (⟨p.val.1, (hs p.val p.property).1⟩ : Fin n)) =
        Subtype.val := by
      funext p
      exact Prod.ext rfl (hs p.val p.property).2.symm
    simpa only [vs, List.map_map, Function.comp_def, eq] using List.attach_map_subtype_val ws
  have nd := List.Nodup.of_map spoke (l := vs) (by rw [hvs]; exact hW.1)
  have len : vs.length = n := by simpa using congrArg List.length hvs |>.trans hl
  rw [← hvs] at hw
  have root := root_of_labels ((rows_iff he hw (covers nd len) _).mp hr)
  refine ⟨⟨⟨by change 0 < n; omega, hE⟩, root⟩, h₃, ?_⟩
  obtain ⟨u, l, hv⟩ := List.exists_cons_of_ne_nil (l := vs) (by
    intro eq
    rw [eq, List.length_nil] at len
    omega)
  rw [hv] at hw nd len
  have chain := (tour_iff he hw).mp ht
  have nd' : (l ++ [u]).Nodup := List.nodup_append_comm.mpr nd
  have hl' : (l ++ [u]).length = n := by simpa using len
  exact IsHamiltonian.of_cyclic_list _ (u :: (l ++ [u])) (by simp) (by simp) chain nd'
    (covers nd' hl') (by simp only [List.length_cons, hl', Nat.add_sub_cancel]; exact h₃)

private theorem input_bound {es : List Pair} {u : Fin n} {p : (Graph (n, es)).Walk u u}
    (hp : p.IsHamiltonianCycle) : n ≤ es.length := by
  let f : Sym2 (Fin n) → Sym2 ℕ := Sym2.map Fin.val
  have nd := hp.isCycle.isCircuit.isTrail.edges_nodup.map
    (show Function.Injective f from Sym2.map.injective Fin.val_injective)
  have sub : p.edges.map f ⊆ es.map (fun e => s(e.1, e.2)) := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    induction d using Sym2.inductionOn with
    | _ i j =>
      have he := (Graph (n, es)).mem_edgeSet.mp (p.edges_subset_edgeSet hd)
      rcases ((fromRel_adj _ _ _).mp he).2 with hij | hji
      · exact List.mem_map.mpr ⟨(i, j), hij, rfl⟩
      · exact List.mem_map.mpr ⟨(j, i), hji, Sym2.eq_swap⟩
  simpa [hp.length_eq] using (nd.subperm sub).length_le

private theorem complete {x : Bits} {es : List Pair} (hx : bitDecode x = some (n, es))
    (hw : WellFormed (n, es)) (hf : HamiltonianCycleUndirectedFeasible (n, es)) :
    ∃ w : Bits, w.length ≤ 40 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨hd, he⟩ := decode_pair_fields hx
  have h₃ : 3 ≤ n := hf.1
  obtain ⟨u, p, hp⟩ := hf.2 (by rw [Fintype.card_fin]; exact ne_of_gt (by omega))
  have hn : n ≤ x.length := (input_bound hp).trans (decoded_snd_list_length_le hx)
  have hl : p.support.length = n + 1 := by rw [p.length_support, hp.length_eq, Fintype.card_fin]
  obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil p.support_ne_nil
  have hhead := p.head_support
  simp only [hv, List.head_cons] at hhead
  subst v
  have hvn : vs ≠ [] := by intro eq; rw [hv, eq] at hl; simp at hl; omega
  let l := vs.dropLast
  have hlast := p.getLast_support
  simp only [hv, List.getLast_cons hvn] at hlast
  have hs : p.support = u :: (l ++ [u]) := by
    have h := List.dropLast_append_getLast hvn
    rw [hlast] at h
    exact hv.trans (congrArg (u :: ·) h.symm)
  have nd : (u :: l).Nodup := by
    have h := hp.isCycle.support_nodup
    rw [hs, List.tail_cons, List.nodup_append_comm] at h
    exact h
  have len : (u :: l).length = n := by rw [hs] at hl; simp at hl; simpa using hl
  obtain ⟨f, layout, bound⟩ := labels_of_root hw.2
  let ws := (u :: l).map spoke
  let W := bitEncode ws
  let R := bitEncode (List.ofFn f)
  have hw' : bitDecode W = some ws := bitDecode_bitEncode _
  have hR : (fun i : Fin n => label R i) = f := by
    funext i
    have hi : decodeNat (encodeNat i.val) < (List.ofFn f).length := by simp
    have h := frameAt_decode (bitDecode_bitEncode (List.ofFn f)) hi
    have eq := endpoints h
    unfold label R
    exact (Prod.ext eq.1 eq.2).trans (by simp)
  have hws : ∀ e ∈ ws, e.1 < n ∧ e.2 = n := by
    intro e hem
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hem
    exact ⟨a.isLt, rfl⟩
  have lenW : ws.length = n := by simpa only [ws, List.length_map] using len
  refine ⟨delimit (encodeNat (n + 1)) ++ (delimit W ++ R), ?_, ?_⟩
  · have hW : W.length ≤ n * (6 * (n + 1) + 3) := by
      rw [← lenW] -- use the endpoint bound on every spoke
      apply GraphColoring.Verification.witness_length_le
      intro e he'
      obtain ⟨he₁, he₂⟩ := hws e he'
      rw [lenW]; omega
    have hR' : R.length ≤ n * (6 * n + 3) := by
      have h := GraphColoring.Verification.witness_length_le (List.ofFn f) n (by
        intro e he'
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he'
        exact bound i)
      rwa [List.length_ofFn] at h
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    have hsize : (n + 1).size ≤ n + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    nlinarith
  · simp only [verify, hx, firstFrame_delimit, afterFrame_delimit, hw', Option.isSome_some,
      Bool.true_and]
    rw [fields_iff (Option.some.inj hd) he hw', decode_encodeNat]
    refine ⟨h₃, hw.1.2, ⟨nd.map (fun a b h => Fin.ext (congrArg Prod.fst h)), ?_⟩, lenW, hws,
      (rows_iff he hw' (covers nd len) R).mpr (hR.symm ▸ layout), (tour_iff he hw').mpr ?_⟩
    · intro e hem
      obtain ⟨he₁, he₂⟩ := hws e hem
      refine ⟨by omega, by omega, by omega, fun h => ?_⟩
      have := (hws _ h).1
      omega
    · rw [← hs]
      exact p.isChain_adj_support

/-- **HAMILTONIAN CIRCUIT on line graphs of bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem bipartiteLineGraphHamiltonianCircuit_mem_NP :
    bipartiteLineGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [bipartiteLineGraphHamiltonianCircuitDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [bipartiteLineGraphHamiltonianCircuitDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      simpa using complete hx hw hf
    · rintro ⟨w, _, h⟩
      exact sound hx h

end MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuit
