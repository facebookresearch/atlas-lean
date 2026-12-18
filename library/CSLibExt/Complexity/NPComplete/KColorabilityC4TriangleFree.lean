/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KColorabilityC4TriangleFreeSatDecPolyManyOneRedKColorabilityC4TriangleFree
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.FinCases

/-!
# GRAPH K-COLORABILITY OF (C4,TRIANGLE)-FREE GRAPHS belongs to NP

This module proves `kColorabilityC4TriangleFree_mem_NP`: the decision problem
`kColorabilityC4TriangleFreeDec` belongs to `Cslib.Complexity.NP`.

An instance `(n, E, K)` of the problem is a GRAPH COLORING instance satisfying three extra
conditions: `0 < K`, the graph has no triangle (`SimpleGraph.CliqueFree 3`), and the graph has no
induced 4-cycle (`¬ (SimpleGraph.cycleGraph 4).IsIndContained G`). Every vertex of a triangle or a
4-cycle is incident to an edge of `E`, so both forbidden-subgraph checks scan only the edge list
`E` without unrolling `n`. In a triangle-free graph every 4-cycle is induced, since any chord
closes a triangle; thus a triangle-free graph contains an induced 4-cycle exactly when two
vertex-disjoint edges `(a, b), (c, d) ∈ E` have either edges `ac, bd` or edges `ad, bc` in `E`.

The polynomial-time check on raw bit strings is built from the framed-list loops and binary
natural-number comparisons of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`,
and combined with the GRAPH COLORING verifier of
`CSLibExt.Complexity.NPComplete.GraphColoring.Membership` following the verifier-combination
pattern of `CSLibExt.Complexity.NPComplete.FixedKColorability`.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring (GraphColoringInstance)

/-! ### Edge-list checks for triangles and induced 4-cycles -/

private def hasEdge (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  es.any fun e =>
    (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

private theorem hasEdge_eq_true (es : List (ℕ × ℕ)) (u v : ℕ) :
    hasEdge es u v = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem adj_iff_hasEdge {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K)) (u v : Fin n) :
    (GraphColoring.Graph (n, es, K)).Adj u v ↔ hasEdge es u.val v.val = true := by
  rw [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    hasEdge_eq_true]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h
    · exact fun he => (hw.2 _ h).2.2.1 (congrArg Fin.val he)
    · exact fun he => (hw.2 _ h).2.2.1 (congrArg Fin.val he.symm)

private def hasTriangle (es : List (ℕ × ℕ)) : Bool :=
  es.any fun e₁ =>
    es.any fun e₂ =>
      (decide (e₁.2 = e₂.1) && hasEdge es e₁.1 e₂.2) ||
      (decide (e₁.2 = e₂.2) && hasEdge es e₁.1 e₂.1)

private theorem hasTriangle_eq_true_iff {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K)) :
    hasTriangle es = true ↔ ¬ (GraphColoring.Graph (n, es, K)).CliqueFree 3 := by
  set G := GraphColoring.Graph (n, es, K)
  constructor
  · intro h htf
    simp only [hasTriangle, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨e₁, he₁, e₂, he₂, ⟨heq, h3⟩ | ⟨heq, h3⟩⟩ := h
    · let a : Fin n := ⟨e₁.1, (hw.2 e₁ he₁).1⟩
      let b : Fin n := ⟨e₁.2, (hw.2 e₁ he₁).2.1⟩
      let c : Fin n := ⟨e₂.2, (hw.2 e₂ he₂).2.1⟩
      have hab : G.Adj a b := (adj_iff_hasEdge hw a b).2 ((hasEdge_eq_true ..).2 (Or.inl he₁))
      have hbc : G.Adj b c :=
        (adj_iff_hasEdge hw b c).2
          ((hasEdge_eq_true ..).2 (Or.inl (by simpa [b, c, heq] using he₂)))
      have hac : G.Adj a c := (adj_iff_hasEdge hw a c).2 h3
      exact htf {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)
    · let a : Fin n := ⟨e₁.1, (hw.2 e₁ he₁).1⟩
      let b : Fin n := ⟨e₁.2, (hw.2 e₁ he₁).2.1⟩
      let c : Fin n := ⟨e₂.1, (hw.2 e₂ he₂).1⟩
      have hab : G.Adj a b := (adj_iff_hasEdge hw a b).2 ((hasEdge_eq_true ..).2 (Or.inl he₁))
      have hbc : G.Adj b c :=
        (adj_iff_hasEdge hw b c).2
          ((hasEdge_eq_true ..).2 (Or.inr (by simpa [b, c, heq] using he₂)))
      have hac : G.Adj a c := (adj_iff_hasEdge hw a c).2 h3
      exact htf {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)
  · intro hntf
    rw [SimpleGraph.CliqueFree] at hntf
    push Not at hntf
    obtain ⟨t, ht⟩ := hntf
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 ht
    have heab := (hasEdge_eq_true ..).1 ((adj_iff_hasEdge hw a b).1 hab)
    have heac := (adj_iff_hasEdge hw a c).1 hac
    have hebc := (adj_iff_hasEdge hw b c).1 hbc
    simp only [hasTriangle, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases heab with hab₁ | hba₁
    · rcases (hasEdge_eq_true ..).1 hebc with hbc₁ | hcb₁
      · exact ⟨(a.val, b.val), hab₁, (b.val, c.val), hbc₁, Or.inl ⟨rfl, heac⟩⟩
      · exact ⟨(a.val, b.val), hab₁, (c.val, b.val), hcb₁, Or.inr ⟨rfl, heac⟩⟩
    · rcases (hasEdge_eq_true ..).1 heac with hac₁ | hca₁
      · exact ⟨(b.val, a.val), hba₁, (a.val, c.val), hac₁, Or.inl ⟨rfl, hebc⟩⟩
      · exact ⟨(b.val, a.val), hba₁, (c.val, a.val), hca₁, Or.inr ⟨rfl, hebc⟩⟩

private theorem hasTriangle_eq_false_iff {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K)) :
    hasTriangle es = false ↔ (GraphColoring.Graph (n, es, K)).CliqueFree 3 := by
  rw [Bool.eq_false_iff, ne_eq, hasTriangle_eq_true_iff hw, not_not]

private def hasC4 (es : List (ℕ × ℕ)) : Bool :=
  es.any fun e₁ =>
    es.any fun e₂ =>
      !decide (e₁.1 = e₂.1) && !decide (e₁.1 = e₂.2) &&
      !decide (e₁.2 = e₂.1) && !decide (e₁.2 = e₂.2) &&
      ((hasEdge es e₁.1 e₂.1 && hasEdge es e₁.2 e₂.2) ||
       (hasEdge es e₁.1 e₂.2 && hasEdge es e₁.2 e₂.1))

private theorem isIndContained_cycleGraph4_of_four {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : G.CliqueFree 3) {a b c d : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    (SimpleGraph.cycleGraph 4).IsIndContained G := by
  have hna : ¬ G.Adj a c := fun h =>
    htf {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, h, hbc⟩)
  have hna' : ¬ G.Adj c a := fun h => hna h.symm
  have hnb : ¬ G.Adj b d := fun h =>
    htf {a, b, d} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hda.symm, h⟩)
  have hnb' : ¬ G.Adj d b := fun h => hnb h.symm
  let f : Fin 4 → Fin n
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    fin_cases x <;> fin_cases y <;> dsimp [f] at hxy
    all_goals first
      | exact hne rfl
      | exact hab.ne hxy | exact hab.ne hxy.symm
      | exact hac hxy | exact hac hxy.symm
      | exact hda.ne hxy.symm | exact hda.ne hxy
      | exact hbc.ne hxy | exact hbc.ne hxy.symm
      | exact hbd hxy | exact hbd hxy.symm
      | exact hcd.ne hxy | exact hcd.ne hxy.symm
  refine ⟨⟨⟨f, hinj⟩, fun {x y} => ?_⟩⟩
  fin_cases x <;> fin_cases y <;> dsimp [f]
  all_goals first
    | exact iff_of_true hab (by decide)
    | exact iff_of_true hab.symm (by decide)
    | exact iff_of_true hbc (by decide)
    | exact iff_of_true hbc.symm (by decide)
    | exact iff_of_true hcd (by decide)
    | exact iff_of_true hcd.symm (by decide)
    | exact iff_of_true hda (by decide)
    | exact iff_of_true hda.symm (by decide)
    | exact iff_of_false G.irrefl (by decide)
    | exact iff_of_false hna (by decide)
    | exact iff_of_false hna' (by decide)
    | exact iff_of_false hnb (by decide)
    | exact iff_of_false hnb' (by decide)

private theorem hasC4_eq_true_iff {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K))
    (htf : (GraphColoring.Graph (n, es, K)).CliqueFree 3) :
    hasC4 es = true ↔
      (SimpleGraph.cycleGraph 4).IsIndContained (GraphColoring.Graph (n, es, K)) := by
  set G := GraphColoring.Graph (n, es, K)
  constructor
  · intro h
    simp only [hasC4, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    obtain ⟨e₁, he₁, e₂, he₂, ⟨⟨⟨⟨h11, h12⟩, h21⟩, h22⟩, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩⟩ := h
    · let a : Fin n := ⟨e₁.1, (hw.2 e₁ he₁).1⟩
      let b : Fin n := ⟨e₁.2, (hw.2 e₁ he₁).2.1⟩
      let c : Fin n := ⟨e₂.2, (hw.2 e₂ he₂).2.1⟩
      let d : Fin n := ⟨e₂.1, (hw.2 e₂ he₂).1⟩
      exact isIndContained_cycleGraph4_of_four htf
        ((adj_iff_hasEdge hw a b).2 ((hasEdge_eq_true ..).2 (Or.inl he₁)))
        ((adj_iff_hasEdge hw b c).2 hb)
        ((adj_iff_hasEdge hw c d).2 ((hasEdge_eq_true ..).2 (Or.inr he₂)))
        ((adj_iff_hasEdge hw d a).2 ((hasEdge_eq_true ..).2 ((hasEdge_eq_true ..).1 ha).symm))
        (fun h => h12 (congrArg Fin.val h))
        (fun h => h21 (congrArg Fin.val h))
    · let a : Fin n := ⟨e₁.1, (hw.2 e₁ he₁).1⟩
      let b : Fin n := ⟨e₁.2, (hw.2 e₁ he₁).2.1⟩
      let c : Fin n := ⟨e₂.1, (hw.2 e₂ he₂).1⟩
      let d : Fin n := ⟨e₂.2, (hw.2 e₂ he₂).2.1⟩
      exact isIndContained_cycleGraph4_of_four htf
        ((adj_iff_hasEdge hw a b).2 ((hasEdge_eq_true ..).2 (Or.inl he₁)))
        ((adj_iff_hasEdge hw b c).2 hb)
        ((adj_iff_hasEdge hw c d).2 ((hasEdge_eq_true ..).2 (Or.inl he₂)))
        ((adj_iff_hasEdge hw d a).2 ((hasEdge_eq_true ..).2 ((hasEdge_eq_true ..).1 ha).symm))
        (fun h => h11 (congrArg Fin.val h))
        (fun h => h22 (congrArg Fin.val h))
  · rintro ⟨emb⟩
    have h01 : G.Adj (emb 0) (emb 1) := emb.map_rel_iff.2 (by decide)
    have h12 : G.Adj (emb 1) (emb 2) := emb.map_rel_iff.2 (by decide)
    have h23 : G.Adj (emb 2) (emb 3) := emb.map_rel_iff.2 (by decide)
    have h03 : G.Adj (emb 0) (emb 3) := emb.map_rel_iff.2 (by decide)
    have hne : ∀ i j : Fin 4, i ≠ j → (emb i).val ≠ (emb j).val := fun i j hij h =>
      hij (emb.injective (Fin.ext h))
    have e01 := (hasEdge_eq_true ..).1 ((adj_iff_hasEdge hw _ _).1 h01)
    have e23 := (hasEdge_eq_true ..).1 ((adj_iff_hasEdge hw _ _).1 h23)
    have c12 := (adj_iff_hasEdge hw _ _).1 h12
    have c03 := (adj_iff_hasEdge hw _ _).1 h03
    simp only [hasC4, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rcases e01 with h01' | h10' <;> rcases e23 with h23' | h32'
    · exact ⟨_, h01', _, h23',
        ⟨⟨⟨⟨hne 0 2 (by decide), hne 0 3 (by decide)⟩, hne 1 2 (by decide)⟩,
          hne 1 3 (by decide)⟩, Or.inr ⟨c03, c12⟩⟩⟩
    · exact ⟨_, h01', _, h32',
        ⟨⟨⟨⟨hne 0 3 (by decide), hne 0 2 (by decide)⟩, hne 1 3 (by decide)⟩,
          hne 1 2 (by decide)⟩, Or.inl ⟨c03, c12⟩⟩⟩
    · exact ⟨_, h10', _, h23',
        ⟨⟨⟨⟨hne 1 2 (by decide), hne 1 3 (by decide)⟩, hne 0 2 (by decide)⟩,
          hne 0 3 (by decide)⟩, Or.inl ⟨c12, c03⟩⟩⟩
    · exact ⟨_, h10', _, h32',
        ⟨⟨⟨⟨hne 1 3 (by decide), hne 1 2 (by decide)⟩, hne 0 3 (by decide)⟩,
          hne 0 2 (by decide)⟩, Or.inr ⟨c12, c03⟩⟩⟩

private theorem hasC4_eq_false_iff {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K))
    (htf : (GraphColoring.Graph (n, es, K)).CliqueFree 3) :
    hasC4 es = false ↔
      ¬ (SimpleGraph.cycleGraph 4).IsIndContained (GraphColoring.Graph (n, es, K)) := by
  rw [Bool.eq_false_iff, ne_eq, hasC4_eq_true_iff hw htf]

/-! ### Raw bit-string checks and polynomial time -/

private def edgeMatchRaw (uv e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame uv))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame uv)))

private def hasEdgeRaw (esRaw u v : List Bool) : Bool :=
  anyF edgeMatchRaw (delimit u ++ v) esRaw

private def triPairRaw (esE1 e2 : List Bool) : Bool :=
  let es := firstFrame esE1
  let e1 := afterFrame esE1
  (decide (decodeNat (afterFrame e1) = decodeNat (firstFrame e2)) &&
    hasEdgeRaw es (firstFrame e1) (afterFrame e2)) ||
  (decide (decodeNat (afterFrame e1) = decodeNat (afterFrame e2)) &&
    hasEdgeRaw es (firstFrame e1) (firstFrame e2))

private def hasTriangleRaw (esRaw : List Bool) : Bool :=
  anyF (fun es e1 => anyF triPairRaw (delimit es ++ e1) es) esRaw esRaw

private def c4PairRaw (esE1 e2 : List Bool) : Bool :=
  let es := firstFrame esE1
  let e1 := afterFrame esE1
  !decide (decodeNat (firstFrame e1) = decodeNat (firstFrame e2)) &&
  !decide (decodeNat (firstFrame e1) = decodeNat (afterFrame e2)) &&
  !decide (decodeNat (afterFrame e1) = decodeNat (firstFrame e2)) &&
  !decide (decodeNat (afterFrame e1) = decodeNat (afterFrame e2)) &&
  ((hasEdgeRaw es (firstFrame e1) (firstFrame e2) &&
    hasEdgeRaw es (afterFrame e1) (afterFrame e2)) ||
   (hasEdgeRaw es (firstFrame e1) (afterFrame e2) &&
    hasEdgeRaw es (afterFrame e1) (firstFrame e2)))

private def hasC4Raw (esRaw : List Bool) : Bool :=
  anyF (fun es e1 => anyF c4PairRaw (delimit es ++ e1) es) esRaw esRaw

private def extraCheck (x : List Bool) : Bool :=
  let esRaw := firstFrame (afterFrame x)
  let kRaw := afterFrame (afterFrame x)
  !kRaw.isEmpty && !hasTriangleRaw esRaw && !hasC4Raw esRaw

private theorem hasEdgeRaw_decode {esRaw : List Bool} {es : List (ℕ × ℕ)}
    (hes : bitDecode (α := List (ℕ × ℕ)) esRaw = some es) (u v : List Bool) :
    hasEdgeRaw esRaw u v = hasEdge es (decodeNat u) (decodeNat v) := by
  rw [hasEdgeRaw, hasEdge]
  apply anyF_decode hes
  intro b e hbe
  obtain ⟨h1, h2⟩ := decode_pair_fields hbe
  have he1 : decodeNat (firstFrame b) = e.1 := Option.some.inj h1
  have he2 : decodeNat (afterFrame b) = e.2 := Option.some.inj h2
  simp [edgeMatchRaw, he1, he2]

private theorem hasTriangleRaw_decode {esRaw : List Bool} {es : List (ℕ × ℕ)}
    (hes : bitDecode (α := List (ℕ × ℕ)) esRaw = some es) :
    hasTriangleRaw esRaw = hasTriangle es := by
  rw [hasTriangleRaw, hasTriangle]
  apply anyF_decode hes
  intro b₁ e₁ hb₁
  obtain ⟨h11, h12⟩ := decode_pair_fields hb₁
  have he11 : decodeNat (firstFrame b₁) = e₁.1 := Option.some.inj h11
  have he12 : decodeNat (afterFrame b₁) = e₁.2 := Option.some.inj h12
  apply anyF_decode hes
  intro b₂ e₂ hb₂
  obtain ⟨h21, h22⟩ := decode_pair_fields hb₂
  have he21 : decodeNat (firstFrame b₂) = e₂.1 := Option.some.inj h21
  have he22 : decodeNat (afterFrame b₂) = e₂.2 := Option.some.inj h22
  simp [triPairRaw, hasEdgeRaw_decode hes, he11, he12, he21, he22]

private theorem hasC4Raw_decode {esRaw : List Bool} {es : List (ℕ × ℕ)}
    (hes : bitDecode (α := List (ℕ × ℕ)) esRaw = some es) :
    hasC4Raw esRaw = hasC4 es := by
  rw [hasC4Raw, hasC4]
  apply anyF_decode hes
  intro b₁ e₁ hb₁
  obtain ⟨h11, h12⟩ := decode_pair_fields hb₁
  have he11 : decodeNat (firstFrame b₁) = e₁.1 := Option.some.inj h11
  have he12 : decodeNat (afterFrame b₁) = e₁.2 := Option.some.inj h12
  apply anyF_decode hes
  intro b₂ e₂ hb₂
  obtain ⟨h21, h22⟩ := decode_pair_fields hb₂
  have he21 : decodeNat (firstFrame b₂) = e₂.1 := Option.some.inj h21
  have he22 : decodeNat (afterFrame b₂) = e₂.2 := Option.some.inj h22
  simp [c4PairRaw, hasEdgeRaw_decode hes, he11, he12, he21, he22]

private theorem polyEdgeMatchRaw :
    IsPolyTime fun s => edgeMatchRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))

private theorem polyHasEdgeRaw {es u v : List Bool → List Bool}
    (hes : IsPolyTime es) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => hasEdgeRaw (es s) (u s) (v s) :=
  polyAnyF polyEdgeMatchRaw (polyPack hu hv) hes

private theorem polyTriPairRaw :
    IsPolyTime fun s => triPairRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hes := hF.comp hF
  have he1 := hF.comp hA
  exact combine Bool.or
    (combine Bool.and (polyNatEq (he1.comp hA) (hA.comp hF))
      (polyHasEdgeRaw hes (he1.comp hF) (hA.comp hA)))
    (combine Bool.and (polyNatEq (he1.comp hA) (hA.comp hA))
      (polyHasEdgeRaw hes (he1.comp hF) (hA.comp hF)))

private theorem polyHasTriangleRaw {es : List Bool → List Bool} (hes : IsPolyTime es) :
    IsPolyTime fun s => hasTriangleRaw (es s) :=
  polyAnyF (P := fun es e1 => anyF triPairRaw (delimit es ++ e1) es)
    (polyAnyF polyTriPairRaw (polyPack polyFirstFrame polyAfterFrame) polyFirstFrame) hes hes

private theorem polyC4PairRaw :
    IsPolyTime fun s => c4PairRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hes := hF.comp hF
  have he1 := hF.comp hA
  have h11 := polyNotB (polyNatEq (he1.comp hF) (hA.comp hF))
  have h12 := polyNotB (polyNatEq (he1.comp hF) (hA.comp hA))
  have h21 := polyNotB (polyNatEq (he1.comp hA) (hA.comp hF))
  have h22 := polyNotB (polyNatEq (he1.comp hA) (hA.comp hA))
  have hEdges := combine Bool.or
    (combine Bool.and (polyHasEdgeRaw hes (he1.comp hF) (hA.comp hF))
      (polyHasEdgeRaw hes (he1.comp hA) (hA.comp hA)))
    (combine Bool.and (polyHasEdgeRaw hes (he1.comp hF) (hA.comp hA))
      (polyHasEdgeRaw hes (he1.comp hA) (hA.comp hF)))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h11 h12) h21) h22)
    hEdges

private theorem polyHasC4Raw {es : List Bool → List Bool} (hes : IsPolyTime es) :
    IsPolyTime fun s => hasC4Raw (es s) :=
  polyAnyF (P := fun es e1 => anyF c4PairRaw (delimit es ++ e1) es)
    (polyAnyF polyC4PairRaw (polyPack polyFirstFrame polyAfterFrame) polyFirstFrame) hes hes

private theorem isPolyTime_extraCheck : IsPolyTime extraCheck := by
  have hes := polyAfterFrame.comp polyFirstFrame
  have hk := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and
    (combine Bool.and (polyNotB (hk.comp polyIsEmpty)) (polyNotB (polyHasTriangleRaw hes)))
    (polyNotB (polyHasC4Raw hes))

/-! ### NP membership -/

private theorem kColorabilityC4TriangleFreeDec_eq (x : List Bool) :
    kColorabilityC4TriangleFreeDec x = (GraphColoring.graphColoringDec x && extraCheck x) := by
  classical
  delta kColorabilityC4TriangleFreeDec GraphColoring.graphColoringDec
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => rfl
  | some i =>
    obtain ⟨n, es, K⟩ := i
    obtain ⟨-, hr⟩ := decode_pair_fields hd
    obtain ⟨hes, hk⟩ := decode_pair_fields hr
    have hK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hk
    have hkPos : (afterFrame (afterFrame x)).isEmpty = false ↔ 0 < K := by
      simp [List.isEmpty_eq_false_iff, ← hK, Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    simp only [WellFormed, ChromaticNumberHFreeGraphs.WellFormed, extraCheck, Bool.and_eq_true,
      Bool.not_eq_true', hasTriangleRaw_decode hes, hasC4Raw_decode hes]
    constructor
    · rintro ⟨⟨⟨hw, hpos, hnc4⟩, htf⟩, hfeas⟩
      exact ⟨⟨hw, hfeas⟩, ⟨hkPos.2 hpos, (hasTriangle_eq_false_iff hw).2 htf⟩,
        (hasC4_eq_false_iff hw htf).2 hnc4⟩
    · rintro ⟨⟨hw, hfeas⟩, ⟨hkn, htri⟩, hc4⟩
      have htf := (hasTriangle_eq_false_iff hw).1 htri
      have hnc4 := (hasC4_eq_false_iff hw htf).1 hc4
      exact ⟨⟨⟨hw, hkPos.1 hkn, hnc4⟩, htf⟩, hfeas⟩

/-- **GRAPH K-COLORABILITY OF (C4,TRIANGLE)-FREE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem kColorabilityC4TriangleFree_mem_NP :
    kColorabilityC4TriangleFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := GraphColoring.Verification.graphColoringDec_mem_NP
  refine ⟨p, fun q => R q && extraCheck q.1,
    polyCombinePair hR (isPolyTime_fst.comp isPolyTime_extraCheck), fun x => ?_⟩
  rw [kColorabilityC4TriangleFreeDec_eq, Bool.and_eq_true, hiff x]
  constructor
  · rintro ⟨⟨w, hw, hRw⟩, hc⟩
    exact ⟨w, hw, by simp [hRw, hc]⟩
  · rintro ⟨w, hw, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨⟨w, hw, h.1⟩, h.2⟩

end MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree
