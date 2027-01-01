/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvexMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetStarConvexSatDecPolyManyOneRedFeedbackVertexSetStarConvex
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# SAT reduces to FEEDBACK VERTEX SET on tree convex bipartite graphs

This module proves `satDec_polyManyOneRed_feedbackVertexSetTreeConvex`: SAT has a polynomial-time
many-one reduction to `feedbackVertexSetTreeConvexDec`. The reduction is derived here from the one
to `FeedbackVertexSetStarConvex.feedbackVertexSetStarConvexDec`. The works cited below for the
NP-hardness result are listed in full in
`CSLibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvexMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex

open BitstringEncoding Computability ComplexityTheory
open FeedbackVertexSet (FeedbackVertexSetInstance Graph)
open FeedbackVertexSetStarConvex (IsStarConvex feedbackVertexSetStarConvexDec)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)

/-! ## Star convex and tree convex graphs -/

section Graphs

variable {V : Type*} {G : SimpleGraph V} {X : Set V}

private theorem isBipartiteWith_compl_iff :
    G.IsBipartiteWith X Xᶜ ↔ ∀ u v, G.Adj u v → (u ∈ X ↔ v ∉ X) := by
  grind [SimpleGraph.IsBipartiteWith, disjoint_compl_right]

-- The star with centre `c` connects the neighbours of `y` exactly when `c` is one of them or there
-- is at most one.
private theorem preconnected_iff (hX : ∀ u v, G.Adj u v → (u ∈ X ↔ v ∉ X)) (c : X) {y : V}
    (hy : y ∉ X) : ((SimpleGraph.starGraph c).induce {x : X | G.Adj y x}).Preconnected ↔
      G.Adj y c ∨ ∀ u v, G.Adj y u → G.Adj y v → u = v := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hc, u, v, hu, hv, huv⟩ := hn
    have side {u : V} (h : G.Adj y u) : u ∈ X := not_not.mp (mt (hX y u h).mpr hy)
    let a : {x : X | G.Adj y x} := ⟨⟨u, side hu⟩, hu⟩
    let b : {x : X | G.Adj y x} := ⟨⟨v, side hv⟩, hv⟩
    have : Nontrivial {x : X | G.Adj y x} := ⟨a, b, fun h => huv (congrArg (·.val.val) h)⟩
    obtain ⟨z, hz⟩ := h.exists_adj_of_nontrivial a
    rw [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj] at hz
    rcases hz.2 with h | h
    · exact hc (h ▸ hu)
    · exact hc (h ▸ z.property)
  · rintro (hc | h)
    · refine (SimpleGraph.Connected.of_isUniversal (v := ⟨c, hc⟩) fun z hz => ?_).preconnected
      exact SimpleGraph.starGraph_center_adj (fun h => hz (Subtype.ext h))
    · have : Subsingleton {x : X | G.Adj y x} :=
        ⟨fun a b => Subtype.ext (Subtype.ext (h _ _ a.property b.property))⟩
      exact .of_subsingleton

-- Every edge has an end that is adjacent to `c` or has no other neighbour.
private def Central (G : SimpleGraph V) (c : V) : Prop :=
  ∀ u v, G.Adj u v → (G.Adj u c ∨ G.Adj v c) ∨ (∀ w, G.Adj u w → w = v) ∨ ∀ w, G.Adj v w → w = u

private theorem exists_central (h : IsStarConvex G) : ∃ c, Central G c := by
  obtain ⟨X, hX, c, hc⟩ := h
  refine ⟨c, fun u v huv => ?_⟩
  by_cases hu : u ∈ X
  · have hv := (hX u v huv).mp hu
    exact ((preconnected_iff hX c hv).mp (hc v hv)).imp .inr
      fun h => .inr fun w hw => h _ _ hw huv.symm
  · exact ((preconnected_iff hX c hu).mp (hc u hu)).imp .inl
      fun h => .inl fun w hw => h _ _ hw huv

private theorem isStarConvex_of_central (hX : ∀ u v, G.Adj u v → (u ∈ X ↔ v ∉ X)) {c : V}
    (h : Central G c) : IsStarConvex G := by
  -- Opposite `c` lie its neighbours and each `v` whose only neighbour `u` is not one of them; if
  -- `v` is also the only neighbour of `u`, then `X` chooses between the two.
  let P (v : V) : Prop := ∀ a b, G.Adj v a → G.Adj v b → a = b
  let Y : Set V := {v | ¬(G.Adj v c ∨ P v ∧ ∃ u, G.Adj v u ∧ ¬G.Adj u c ∧ (P u → v ∉ X))}
  have hY (u v) (huv : G.Adj u v) : u ∈ Y ↔ v ∉ Y := by
    have := huv.symm
    have := h u v huv
    have := hX u v huv
    have := hX u c
    have := hX v c
    simp only [Y, P, Set.mem_ofPred_eq]
    grind
  refine ⟨Y, hY, ⟨c, ?_⟩, fun y hy =>
    (preconnected_iff hY _ hy).mpr ((not_not.mp hy).imp_right And.left)⟩
  rintro (h | ⟨-, u, hu, hn, -⟩)
  · exact G.irrefl h
  · exact hn hu.symm

private theorem isTreeConvex_of_isStarConvex {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsStarConvex G) : IsTreeConvex G := by
  obtain ⟨X, hX, c, hc⟩ := h
  -- A vertex opposite the tree needs a neighbour, so isolated vertices join the side of the tree.
  let Z : Set (Fin n) := X ∪ {v | ∀ u, ¬G.Adj v u}
  have hZ (u v) (h : G.Adj u v) : u ∈ Z ↔ v ∉ Z := by
    have mem {u v} (h : G.Adj u v) : u ∈ Z ↔ u ∈ X := or_iff_left fun hu => hu v h
    rw [mem h, mem h.symm, hX u v h]
  refine ⟨Z, isBipartiteWith_compl_iff.mpr hZ, _,
    SimpleGraph.isTree_starGraph ⟨c, .inl c.property⟩, fun y hy => ?_⟩
  obtain ⟨hy', hu⟩ := not_or.mp hy
  obtain ⟨u, hu⟩ := not_forall_not.mp hu
  have : Nonempty {x : Z | G.Adj y x} := ⟨⟨u, not_not.mp (mt (hZ y u hu).mpr hy)⟩, hu⟩
  exact ⟨(preconnected_iff hZ _ hy).mpr ((preconnected_iff hX c hy').mp (hc y hy'))⟩

end Graphs

/-! ## Testing star convexity on an edge list -/

private def isPair (u v : ℕ) (f : ℕ × ℕ) : Bool := decide (u = f.1) && decide (v = f.2)

-- `f` joins `u` and `v`.
private def joins (u v : ℕ) (f : ℕ × ℕ) : Bool := isPair u v f || isPair v u f

-- `f` joins `u` to no vertex other than `v`.
private def avoids (u v : ℕ) (f : ℕ × ℕ) : Bool :=
  !(decide (u = f.1) || decide (u = f.2)) || joins u v f

-- Whether `c` is `Central` in the graph with the edges `es`.
private def isCentral (es : List (ℕ × ℕ)) (c : ℕ) : Bool :=
  es.all fun e => es.any (fun f => joins e.1 c f || joins e.2 c f) ||
    (es.all (avoids e.1 e.2) || es.all (avoids e.2 e.1))

-- The bound is positive and, unless there is no edge, some edge has a central end.
private def starTest (i : FeedbackVertexSetInstance) : Bool :=
  decide (0 < i.2.2) &&
    i.2.1.all fun _ => i.2.1.any fun e => isCentral i.2.1 e.1 || isCentral i.2.1 e.2

section EdgeLists

variable {n K : ℕ} {es : List (ℕ × ℕ)}

private theorem adj_iff (hw : FeedbackVertexSet.WellFormed (n, es, K)) {u v : Fin n} :
    (Graph (n, es, K)).Adj u v ↔ (u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es :=
  and_iff_right_of_imp fun h e => h.elim (fun h => (hw.2 _ h).2.2.1 (congrArg Fin.val e))
    fun h => (hw.2 _ h).2.2.1 (congrArg Fin.val e.symm)

private theorem joins_iff {u v : ℕ} {f : ℕ × ℕ} : joins u v f = true ↔ f = (u, v) ∨ f = (v, u) := by
  simp only [joins, isPair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
  grind

private theorem isCentral_iff (hw : FeedbackVertexSet.WellFormed (n, es, K)) (c : Fin n) :
    isCentral es c = true ↔ Central (Graph (n, es, K)) c := by
  have near (u : Fin n) : (∃ f ∈ es, joins u c f = true) ↔ (Graph (n, es, K)).Adj u c := by
    simp only [joins_iff, adj_iff hw]
    grind
  have only (u v : Fin n) : (∀ f ∈ es, avoids u v f = true) ↔
      ∀ w, (Graph (n, es, K)).Adj u w → w = v := by
    simp only [avoids, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, joins_iff,
      adj_iff hw, decide_eq_false_iff_not]
    refine ⟨fun h w hw => by grind, fun h f hf => ?_⟩
    obtain ⟨h₁, h₂, -⟩ := hw.2 f hf
    have := h ⟨f.1, h₁⟩
    have := h ⟨f.2, h₂⟩
    grind
  simp only [isCentral, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, and_or_left,
    exists_or]
  refine ⟨fun h u v huv => ?_, fun h e he => ?_⟩
  · rcases (adj_iff hw).mp huv with he | he
    · simpa only [near, only] using h _ he
    · have := h _ he
      simp only [near, only] at this
      tauto
  · obtain ⟨h₁, h₂, -⟩ := hw.2 e he
    simpa only [← near, ← only] using h ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ ((adj_iff hw).mpr (.inl he))

private theorem starTest_iff (hw : FeedbackVertexSet.WellFormed (n, es, K)) :
    starTest (n, es, K) = true ↔
      0 < K ∧ (Nonempty (Fin n) → ∃ c, Central (Graph (n, es, K)) c) := by
  simp only [starTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true]
  refine and_congr_right fun _ => ⟨fun h ⟨c⟩ => ?_, fun h e he => ?_⟩
  · by_cases hes : es = []
    · exact ⟨c, fun u v huv => by simp [adj_iff hw, hes] at huv⟩
    · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hes
      obtain ⟨f, hf, hc⟩ := h e he
      obtain ⟨h₁, h₂, -⟩ := hw.2 f hf
      rcases hc with hc | hc
      · exact ⟨_, (isCentral_iff hw ⟨f.1, h₁⟩).mp hc⟩
      · exact ⟨_, (isCentral_iff hw ⟨f.2, h₂⟩).mp hc⟩
  · obtain ⟨h₁, h₂, -⟩ := hw.2 e he
    obtain ⟨c, hc⟩ := h ⟨⟨e.1, h₁⟩⟩
    by_cases hf : ∃ f ∈ es, c.val = f.1 ∨ c.val = f.2
    · obtain ⟨f, hf, h | h⟩ := hf
      · exact ⟨f, hf, .inl (h ▸ (isCentral_iff hw c).mpr hc)⟩
      · exact ⟨f, hf, .inr (h ▸ (isCentral_iff hw c).mpr hc)⟩
    · -- Without an edge at `c`, every vertex is central.
      refine ⟨e, he, .inl ((isCentral_iff hw ⟨e.1, h₁⟩).mpr fun u v huv => .inr ?_)⟩
      refine (hc u v huv).resolve_left ?_
      simp only [adj_iff hw]
      grind

end EdgeLists

private theorem wellFormed_iff (i : FeedbackVertexSetInstance) :
    FeedbackVertexSetStarConvex.WellFormed i ↔ starTest i = true ∧ WellFormed i := by
  obtain ⟨n, es, K⟩ := i
  constructor
  · rintro ⟨hw, hs, hK⟩
    exact ⟨(starTest_iff hw).mpr ⟨hK, fun _ => exists_central hs⟩, hw,
      isTreeConvex_of_isStarConvex hs⟩
  · rintro ⟨ht, hw, X, hX, T, hT, -⟩
    obtain ⟨hK, hc⟩ := (starTest_iff hw).mp ht
    obtain ⟨c, hc⟩ := hc (hT.connected.nonempty.map Subtype.val)
    exact ⟨hw, isStarConvex_of_central (isBipartiteWith_compl_iff.mp hX) hc, hK⟩

/-! ## Testing star convexity on a bit string -/

private def edge (s : Bits) : ℕ × ℕ := (decodeNat (firstFrame s), decodeNat (afterFrame s))

-- `isCentral` on raw bit strings. The loop over the edges `e` carries `c` and `E`, and the search
-- for an edge that joins `c` to an end of `e` carries `c` and `e`.
private def isCentralRaw (E c : Bits) : Bool :=
  allF (fun t e =>
      anyF (fun r f => joins (edge (afterFrame r)).1 (decodeNat (firstFrame r)) (edge f) ||
          joins (edge (afterFrame r)).2 (decodeNat (firstFrame r)) (edge f))
        (delimit (firstFrame t) ++ e) (afterFrame t) ||
      (allF (fun e f => avoids (edge e).1 (edge e).2 (edge f)) e (afterFrame t) ||
        allF (fun e f => avoids (edge e).2 (edge e).1 (edge f)) e (afterFrame t)))
    (delimit c ++ E) E

private def starTestRaw (x : Bits) : Bool :=
  decide (0 < decodeNat (afterFrame (afterFrame x))) &&
    allF (fun E _ =>
        anyF (fun E e => isCentralRaw E (firstFrame e) || isCentralRaw E (afterFrame e)) E E)
      (firstFrame (afterFrame x)) (firstFrame (afterFrame x))

private theorem edge_eq {s : Bits} {e : ℕ × ℕ} (h : bitDecode s = some e) : edge s = e := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem isCentralRaw_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (c : Bits) : isCentralRaw E c = isCentral es (decodeNat c) := by
  refine allF_decode hE fun s e he => ?_
  simp only [firstFrame_delimit, afterFrame_delimit]
  congr 1
  · refine anyF_decode hE fun t f hf => ?_
    simp only [firstFrame_delimit, afterFrame_delimit, edge_eq he, edge_eq hf]
  · congr 1 <;> refine allF_decode hE fun t f hf => ?_ <;> rw [edge_eq he, edge_eq hf]

private theorem starTestRaw_eq {x : Bits} {i : FeedbackVertexSetInstance}
    (hx : bitDecode x = some i) : starTestRaw x = starTest i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hE, hK⟩ := decode_pair_fields (decode_pair_fields hx).2
  rw [starTestRaw, starTest,
    show decodeNat (afterFrame (afterFrame x)) = K from Option.some.inj hK]
  congr 1
  refine allF_decode hE fun _ _ _ => anyF_decode hE fun s e he => ?_
  rw [isCentralRaw_eq hE, isCentralRaw_eq hE, ← edge_eq he]
  rfl

section PolyTime

variable {u v f : Bits → Bits}

private theorem polyIsPair (hu : IsPolyTime u) (hv : IsPolyTime v) (hf : IsPolyTime f) :
    IsPolyTime fun s => isPair (decodeNat (u s)) (decodeNat (v s)) (edge (f s)) :=
  combine Bool.and (polyNatEq hu (hf.comp polyFirstFrame)) (polyNatEq hv (hf.comp polyAfterFrame))

private theorem polyJoins (hu : IsPolyTime u) (hv : IsPolyTime v) (hf : IsPolyTime f) :
    IsPolyTime fun s => joins (decodeNat (u s)) (decodeNat (v s)) (edge (f s)) :=
  combine Bool.or (polyIsPair hu hv hf) (polyIsPair hv hu hf)

private theorem polyAvoids (hu : IsPolyTime u) (hv : IsPolyTime v) (hf : IsPolyTime f) :
    IsPolyTime fun s => avoids (decodeNat (u s)) (decodeNat (v s)) (edge (f s)) :=
  combine Bool.or (polyNotB (combine Bool.or (polyNatEq hu (hf.comp polyFirstFrame))
    (polyNatEq hu (hf.comp polyAfterFrame)))) (polyJoins hu hv hf)

private theorem polyIsCentralRaw {E c : Bits → Bits} (hE : IsPolyTime E) (hc : IsPolyTime c) :
    IsPolyTime fun s => isCentralRaw (E s) (c s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  exact polyAllF (combine Bool.or
    (polyAnyF (combine Bool.or (polyJoins ((F.comp A).comp F) (F.comp F) A)
      (polyJoins ((F.comp A).comp A) (F.comp F) A)) (polyPack (F.comp F) A) (F.comp A))
    (combine Bool.or (polyAllF (polyAvoids (F.comp F) (F.comp A) A) A (F.comp A))
      (polyAllF (polyAvoids (F.comp A) (F.comp F) A) A (F.comp A)))) (polyPack hc hE) hE

private theorem polyStarTestRaw : IsPolyTime starTestRaw := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  exact combine Bool.and (polyNatLt (polyConst []) (A.comp A))
    (polyAllF (P := fun E _ => anyF _ E E) (polyAnyF (combine Bool.or
      (polyIsCentralRaw F (A.comp F)) (polyIsCentralRaw F (A.comp A))) F F) (A.comp F) (A.comp F))

end PolyTime

/-! ## The reduction -/

-- Keep the instances that pass the test. The empty string decodes to no instance.
private def keep (x : Bits) : Bits := if starTestRaw x then x else []

private theorem starConvexDec_eq (x : Bits) :
    feedbackVertexSetStarConvexDec x = feedbackVertexSetTreeConvexDec (keep x) := by
  have empty : bitDecode (α := FeedbackVertexSetInstance) [] = none := rfl
  rw [keep, Bool.eq_iff_iff]
  cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
  | none =>
    split <;> simp only [feedbackVertexSetStarConvexDec, feedbackVertexSetTreeConvexDec, hx, empty]
  | some i =>
    rw [starTestRaw_eq hx]
    split <;> rename_i h <;> simp only [feedbackVertexSetStarConvexDec,
      feedbackVertexSetTreeConvexDec, hx, empty, decide_eq_true_eq, wellFormed_iff, h, true_and,
      false_and, Bool.false_eq_true]

/-- **SAT reduces to FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7]; Wang, Liu, Jiang and Xu
(2012); Jiang, Liu, Ren and Xu (2011). -/
public theorem satDec_polyManyOneRed_feedbackVertexSetTreeConvex :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetTreeConvexDec :=
  FeedbackVertexSetStarConvex.satDec_polyManyOneRed_feedbackVertexSetStarConvex.trans
    ⟨keep, polyIte polyStarTestRaw ⟨Turing.idComputableInPolyTime bitEncode⟩ (polyConst []),
      starConvexDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex
