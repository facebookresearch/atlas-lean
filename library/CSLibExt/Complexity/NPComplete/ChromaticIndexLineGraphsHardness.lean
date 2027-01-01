/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticIndexLineGraphsMemNP
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Sigma
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# CHROMATIC INDEX on line graphs is NP-hard

SAT has a polynomial-time many-one reduction to the problem whether the edges of a line graph can
be colored with a given number of colors so that edges sharing an endpoint get different colors. It
preserves the answer on every bit string, including those that encode no formula.

The hardness result is due to L. Cai and J. A. Ellis, *NP-completeness of edge-colouring some
restricted graphs*, Discrete Applied Mathematics 30 (1991), 15-27,
doi:10.1016/0166-218X(91)90010-T. It is recorded in Table 1 and Section 3 of C. M. H. de Figueiredo,
A. A. de Melo, D. Sasaki and A. Silva, *Revising Johnson's table for the 21st century*, Discrete
Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021. This formalisation makes
no claim of independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgeColoring

open ChromaticNumberLineGraphs
open Cslib.Complexity.Karp (edgeGraph)

/-- For a well-formed instance `(n, es, K)` of EDGE COLORING, the edges can be colored with `K`
colors exactly when the line graph of the graph of `es` can be colored with `K` colors. -/
public theorem edgeColoringFeasible_iff_colorable {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (h : WellFormed (n, es, K)) :
    EdgeColoringFeasible (n, es, K) ↔ (edgeGraph n es).lineGraph.Colorable K := by
  rw [← linePairs_feasible_iff (K := K) h]
  constructor
  · rintro ⟨cs, hl, hK, hc⟩
    refine ⟨.mk (fun i => ⟨cs[i]'(i.isLt.trans_eq hl.symm), hK _ (List.getElem_mem _)⟩) ?_⟩
    intro i j hij
    obtain ⟨hne, hij⟩ := (linePairs_adj es i j).mp hij
    have := hc i i.isLt j j.isLt (Fin.val_ne_of_ne hne) (by simpa using hij)
    simpa [Fin.ext_iff, hl] using this
  · rintro ⟨C⟩
    refine ⟨List.ofFn fun i => (C i).val, by simp, by simp, fun a ha b hb hne hab => ?_⟩
    have := C.valid ((linePairs_adj es ⟨a, ha⟩ ⟨b, hb⟩).mpr
      ⟨by simpa using hne, by simpa [ha, hb] using hab⟩)
    simpa [ha, hb, Fin.ext_iff] using this

end MetaMathlibExt.Complexity.NPComplete.EdgeColoring

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexLineGraphs

open ChromaticNumberLineGraphs
open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding
open EdgeColoring (EdgeColoringFeasible edgeColoringFeasible_iff_colorable)

/-! ### Edge colorings after replacing every vertex by a triangle -/

section Truncation

variable {V : Type*} {G : SimpleGraph V}

-- An edge coloring is a function on unordered pairs that separates the edges at each vertex.
private theorem lineGraph_colorable_iff : G.lineGraph.Colorable 3 ↔
    ∃ c : Sym2 V → Fin 3, ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w) := by
  classical
  constructor
  · rintro ⟨C⟩
    refine ⟨fun e => if h : e ∈ G.edgeSet then C ⟨e, h⟩ else 0, fun u v w hv hw hne => ?_⟩
    simp only [SimpleGraph.mem_edgeSet, hv, hw, dite_true]
    exact C.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun h => hne (Sym2.congr_right.mp (congrArg Subtype.val h)), u, by simp⟩)
  · rintro ⟨c, hc⟩
    refine ⟨.mk (fun e => c e.val) ?_⟩
    rintro ⟨_, he⟩ ⟨_, hf⟩ h
    obtain ⟨hne, u, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
    exact hc u v w he hf fun h => hne (by simp only [h])

variable (G) in
-- The graph on the darts of `G` in which the two darts of an edge are adjacent, and so are any two
-- darts leaving the same vertex. If `G` is cubic, this replaces every vertex by a triangle.
private def truncation : SimpleGraph G.Dart where
  Adj p q := p ≠ q ∧ (p.fst = q.fst ∨ p.edge = q.edge)

-- Unless some vertex of `G` has exactly two neighbors, `G` has an edge coloring with three colors
-- exactly when its truncation has one.
private theorem truncation_colorable_iff
    (h : ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → ∃ x, G.Adj u x ∧ x ≠ v ∧ x ≠ w) :
    (truncation G).lineGraph.Colorable 3 ↔ G.lineGraph.Colorable 3 := by
  classical
  rw [lineGraph_colorable_iff, lineGraph_colorable_iff]
  constructor
  · rintro ⟨c, hc⟩
    -- An edge of `G` gets the color of the edge joining its two darts.
    let c' (u v : V) : Fin 3 := if h : G.Adj u v then c s(⟨(u, v), h⟩, ⟨(v, u), h.symm⟩) else 0
    have hs (u v : V) : c' u v = c' v u := by
      simp only [c', G.adj_comm u v]
      split <;> simp [Sym2.eq_swap]
    -- The three colors at a dart are different, so they add up to 0 modulo 3.
    have key (p q r : G.Dart) (hq : p.fst = q.fst) (hr : p.fst = r.fst) (hpq : p ≠ q)
        (hpr : p ≠ r) (hqr : q ≠ r) : c s(p, p.symm) = -(c s(p, q) + c s(p, r)) := by
      have hs : (truncation G).Adj p p.symm := ⟨p.symm_ne.symm, .inr p.edge_symm.symm⟩
      have hne {q : G.Dart} (h : p.fst = q.fst) : p.symm ≠ q :=
        fun e => p.fst_ne_snd (by rw [h, ← e]; rfl)
      have third : ∀ a b d : Fin 3, a ≠ b → a ≠ d → b ≠ d → a = -(b + d) := by decide
      exact third _ _ _ (hc _ _ _ hs ⟨hpq, .inl hq⟩ (hne hq)) (hc _ _ _ hs ⟨hpr, .inl hr⟩ (hne hr))
        (hc _ _ _ ⟨hpq, .inl hq⟩ ⟨hpr, .inl hr⟩ hqr)
    refine ⟨Sym2.lift ⟨c', hs⟩, fun u v w hv hw hne => ?_⟩
    obtain ⟨x, hx, hxv, hxw⟩ := h u v w hv hw hne
    let p : G.Dart := ⟨(u, v), hv⟩
    let q : G.Dart := ⟨(u, w), hw⟩
    let r : G.Dart := ⟨(u, x), hx⟩
    have hpq : p ≠ q := by simpa [p, q] using hne
    have hpr : p ≠ r := by simpa [p, r] using hxv.symm
    have hqr : q ≠ r := by simpa [q, r] using hxw.symm
    simp only [Sym2.lift_mk, c', hv, hw, dite_true]
    change c s(p, p.symm) ≠ c s(q, q.symm)
    rw [key p q r rfl rfl hpq hpr hqr, key q p r rfl rfl hpq.symm hqr hpr]
    simpa [Sym2.eq_swap] using hc r p q ⟨hpr.symm, .inl rfl⟩ ⟨hqr.symm, .inl rfl⟩ hpq
  · rintro ⟨c, hc⟩
    -- The edge joining two darts at a vertex gets the color that neither of them has.
    have hc' (p q : G.Dart) (h : p.fst = q.fst) (hne : p ≠ q) : c p.edge ≠ c q.edge := by
      obtain ⟨⟨u, v⟩, hv⟩ := p
      obtain ⟨⟨_, w⟩, hw⟩ := q
      subst h
      exact hc u v w hv hw (by simpa using hne)
    refine ⟨Sym2.lift ⟨fun p q => if p.edge = q.edge then c p.edge else -(c p.edge + c q.edge),
      by grind⟩, fun p q r hq hr hne => ?_⟩
    have key : ∀ a b : Fin 3, a ≠ b → a ≠ -(a + b) := by decide
    simp only [Sym2.lift_mk]
    split_ifs with h₁ h₂ h₂
    · grind [SimpleGraph.dart_edge_eq_iff, SimpleGraph.Dart.symm_symm]
    · exact key _ _ (hc' _ _ (hr.2.resolve_right h₂) hr.1)
    · exact (key _ _ (hc' _ _ (hq.2.resolve_right h₁) hq.1)).symm
    · simpa using hc' q r ((hq.2.resolve_right h₁).symm.trans (hr.2.resolve_right h₂)) hne

end Truncation

/-! ### The edge list of the subdivision -/

-- The edge list of the subdivision of a graph on `n` vertices: the entry at position `i` of its
-- edge list becomes a path through the new vertex `n + i`.
private def subdivision (i : ℕ × List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  i.2.zipIdx.map (fun e => (e.1.1, i.1 + e.2)) ++ i.2.zipIdx.map fun e => (e.1.2, i.1 + e.2)

variable {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}

private theorem subdivision_wellFormed (h : GraphColoring.WellFormed (n, es, K)) :
    GraphColoring.WellFormed (n + es.length, subdivision (n, es), K) := by
  have hp : es.zipIdx.Pairwise fun p q => p.2 ≠ q.2 :=
    List.pairwise_map.mp (List.nodup_zipIdx_map_snd es)
  have hb (i : ℕ) (hi : i < es.length) := h.2 _ (List.getElem_mem hi)
  refine ⟨List.nodup_append.mpr ⟨List.pairwise_map.mpr (hp.imp (by grind)),
    List.pairwise_map.mpr (hp.imp (by grind)), ?_⟩, ?_⟩
  · simp only [List.mem_map, List.exists_mem_zipIdx']
    grind
  · simp only [subdivision, List.mem_append, List.mem_map, List.exists_mem_zipIdx']
    grind

-- The line graph of the subdivision is the truncation: the two halves of an edge are its darts.
private theorem exists_truncation_iso (h : GraphColoring.WellFormed (n, es, K)) :
    Nonempty (edgeGraph (subdivision (n, es)).length (linePairs (subdivision (n, es))) ≃g
      truncation (edgeGraph n es)) := by
  obtain ⟨hd, he⟩ := h
  have hm (i : Fin es.length) := he _ (List.getElem_mem i.isLt)
  let d (i : Fin es.length) : (edgeGraph n es).Dart :=
    ⟨(⟨es[i].1, (hm i).1⟩, ⟨es[i].2, (hm i).2.1⟩), fun h => (hm i).2.2.1 (congrArg Fin.val h),
      .inl (List.getElem_mem i.isLt)⟩
  let f : Fin es.length ⊕ Fin es.length → (edgeGraph n es).Dart := Sum.elim d fun i => (d i).symm
  have hf : Function.Bijective f := by
    let v (p : (edgeGraph n es).Dart) : ℕ × ℕ := (p.fst, p.snd)
    have hd' : Function.Injective d := fun i j h =>
      Fin.ext (hd.getElem_inj_iff.mp (congrArg v h))
    constructor
    · refine hd'.sumElim (SimpleGraph.Dart.symm_involutive.injective.comp hd') fun i j h => ?_
      have hij : es[i] = (es[j].2, es[j].1) := congrArg v h
      exact (hm j).2.2.2 (hij ▸ List.getElem_mem i.isLt)
    · rintro ⟨⟨u, v⟩, hne, h | h⟩ <;> obtain ⟨i, hi, h⟩ := List.getElem_of_mem h
      · exact ⟨.inl ⟨i, hi⟩, by simp [f, d, h]⟩
      · exact ⟨.inr ⟨i, hi⟩, by simp [f, d, h]⟩
  -- The positions `i` and `es.length + i` hold the two halves of the entry at position `i`.
  let g : Fin es.length ⊕ Fin es.length ≃ Fin (subdivision (n, es)).length :=
    finSumFinEquiv.trans (finCongr (by simp [subdivision]))
  have hg (x) : (subdivision (n, es))[g x] =
      (((f x).fst : ℕ), n + (Sum.elim id id x : Fin es.length)) := by
    rcases x with i | i
    · change (subdivision (n, es))[(i : ℕ)]'_ = _
      simp [f, d, subdivision]
    · change (subdivision (n, es))[es.length + (i : ℕ)]'_ = _
      simp [f, d, subdivision]
  refine ⟨⟨g.symm.trans (.ofBijective f hf), fun {p q} => ?_⟩⟩
  obtain ⟨x, rfl⟩ := g.surjective p
  obtain ⟨y, rfl⟩ := g.surjective q
  have hs : (f y).symm = f y.swap := by cases y <;> simp [f]
  have he : (f x).edge = (f y).edge ↔
      (Sum.elim id id x : Fin es.length) = Sum.elim id id y := by
    rw [SimpleGraph.dart_edge_eq_iff, hs, hf.1.eq_iff, hf.1.eq_iff]
    cases x <;> cases y <;> simp
  simp only [linePairs_adj, hg, truncation, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.ofBijective_apply, hf.1.ne_iff, g.injective.ne_iff, he]
  exact and_congr_right fun _ => by omega

/-! ### The reduction -/

private theorem wellFormed_linePairs (h : GraphColoring.WellFormed (n, es, 0)) (hK : 0 < K) :
    WellFormed (es.length, linePairs es, K) :=
  let ⟨φ, _⟩ := exists_linePairs_iso h
  ⟨linePairs_wellFormed es K, hK, n, _, ⟨φ⟩⟩

private theorem feasible_iff (h : CubicChromaticIndex.WellFormed (n, es)) :
    EdgeColoringFeasible ((subdivision (n, es)).length, linePairs (subdivision (n, es)), 3) ↔
      (edgeGraph n es).lineGraph.Colorable 3 := by
  classical
  obtain ⟨φ⟩ := exists_truncation_iso (K := 0) h.1
  rw [edgeColoringFeasible_iff_colorable (linePairs_wellFormed _ _),
    ← truncation_colorable_iff (G := edgeGraph n es)]
  · exact ⟨fun h => h.of_hom φ.symm.lineGraph, fun h => h.of_hom φ.lineGraph⟩
  · intro u v w _ _ _
    have hu : (edgeGraph n es).degree u = 3 := h.2 u
    obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {v, w}) (t := (edgeGraph n es).neighborFinset u) (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hu]
        exact Finset.card_le_two.trans_lt (by decide))
    exact ⟨x, by simpa using hx, by simpa using hx'⟩

private theorem polyRaw_subdivision : PolyRaw subdivision := by
  have hi : PolyRaw fun a : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) × ℕ => a.1.1 + a.2.2 :=
    ((PolyRaw.fst.comp .fst).pair (PolyRaw.snd.comp .snd)).comp BinaryNatArith.natAdd_raw
  exact (PolyRaw.listMapIdx .snd (((PolyRaw.snd.comp .fst).comp .fst).pair hi)).append
    (PolyRaw.listMapIdx .snd (((PolyRaw.snd.comp .fst).comp .snd).pair hi))

/-- SAT reduces to every decision problem that accepts the encoding of each well-formed instance
of CHROMATIC INDEX on line graphs exactly when the edges of its graph can be colored with the given
number of colors. -/
public theorem satDec_polyManyOneRed_of_lineGraph
    {L : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (h : ∀ i, WellFormed i → (L (bitEncode i) = true ↔ EdgeColoringFeasible i)) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec L := by
  -- A path with two edges has an edge coloring with two colors, but none with one.
  let path := linePairs [(0, 1), (1, 2), (2, 3)]
  have hp (K : ℕ) (hK : 0 < K) : L (bitEncode (3, path, K)) = true ↔
      EdgeColoringFeasible (3, path, K) :=
    h _ (wellFormed_linePairs (n := 4) ⟨by decide, by decide⟩ hK)
  have hs := polyRaw_subdivision
  refine satDec_polyManyOneRed_of_cubic
    ((hs.comp .length).pair ((hs.comp polyRaw_linePairs).pair (.const 3)))
    (fun n es _ _ hw => (h _ (wellFormed_linePairs (subdivision_wellFormed hw.1)
      three_pos)).trans (feasible_iff hw)) (y := (3, path, 2)) (z := (3, path, 1)) ?_ ?_
  · exact (hp 2 two_pos).mpr ⟨[0, 1], by decide, by decide, by decide⟩
  · refine Bool.eq_false_iff.mpr fun hL => ?_
    obtain ⟨cs, hl, hK, hc⟩ := (hp 1 one_pos).mp hL
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    exact hc 0 (by decide) 1 (by decide) (by decide) (by decide)
      ((Nat.lt_one_iff.mp (hK a (by simp))).trans (Nat.lt_one_iff.mp (hK b (by simp))).symm)

/-- **SAT reduces to CHROMATIC INDEX on line graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Cai and Ellis (1991); de Figueiredo, de Melo, Sasaki and
Silva (2022), Table 1 and Section 3. -/
public theorem satDec_polyManyOneRed_chromaticIndexLineGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chromaticIndexLineGraphsDec :=
  satDec_polyManyOneRed_of_lineGraph fun i hi => by
    simp [chromaticIndexLineGraphsDec, bitDecode_bitEncode, hi]

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexLineGraphs
