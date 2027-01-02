/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoDirRecognitionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GridIntersectionGraphRecognitionHardness
import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RealSegments
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fintype.Order
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to recognition of 2-DIR graphs

INSTANCE: a finite simple undirected graph.
QUESTION: can every vertex be given a closed horizontal or vertical segment of positive length with
integer endpoints, so that two distinct vertices are adjacent exactly when their segments intersect?

Parallel segments may intersect, and segments of different vertices may coincide. Membership in NP
is proved in `TwoDirRecognitionMemNP`.

We reduce from GRID INTERSECTION GRAPH RECOGNITION. There the graph is bipartite, left vertices are
drawn horizontally and right vertices vertically, and parallel segments are disjoint. The reduction
replaces every vertex by two copies. Two copies are adjacent exactly when their original vertices
are, so the two copies of one vertex are not.

Given a grid drawing, double all coordinates, lengthen every segment by one unit and draw the
second copy of each segment one unit beside the first (`of_grid`).

Conversely, the copies of two adjacent vertices form an induced four-cycle, and in a 2-DIR drawing
of an induced four-cycle adjacent segments are perpendicular (`corner`). Keep the first copy of
each vertex. Some left vertices may be vertical and some right vertices horizontal. All neighbours
of such a vertex are again of this kind. So we can reflect the segments of these vertices in the
diagonal and move them to the right of all other segments, which gives a grid drawing (`to_grid`).

The copies are numbered by arithmetic, and vertices on no edge are never listed: the side sizes are
written in binary and can be exponentially larger than the edge list.

Sources for the result:
J. Kratochvíl and J. Matoušek, "NP-hardness results for intersection graphs", Commentationes
Mathematicae Universitatis Carolinae 30 (1989), 761-773, http://dml.cz/dmlcz/106799 (Theorem 1 and
Proposition 5, whose proof for 2-DIR is deferred to the next reference);
J. Kratochvíl, "A special planar satisfiability problem and a consequence of its
NP-completeness", Discrete Applied Mathematics 52 (1994), 233-252,
doi:10.1016/0166-218X(94)90143-0;
ISGCI, *Information System on Graph Classes and their Inclusions*, class "2-DIR" (gc_864),
problem Recognition: NP-complete.

This formalization makes no claim of independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition

open GeometricTravelingSalesman (point toInt)
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open GridIntersectionGraphRecognition (GridIntersectionGraphRecognitionInstance
  GridIntersectionGraphRecognitionFeasible)

/-! ### Segments by their ends -/

-- The lower left and the upper right end of a segment.
private abbrev Box := (ℕ × ℕ) × (ℕ × ℕ)

-- The segment is vertical or horizontal and not a single point.
private def Axial (A : Box) : Prop := A.1 < A.2 ∧ (A.1.1 = A.2.1 ∨ A.1.2 = A.2.2)

-- The segments overlap in both coordinates.
private def Meets (A B : Box) : Prop := A.1 ≤ B.2 ∧ B.1 ≤ A.2

private theorem isAxisSegment_iff {s : Seg} : IsAxisSegment s ↔ point s.1 ≠ point s.2 ∧
    ((point s.1).1 = (point s.2).1 ∨ (point s.1).2 = (point s.2).2) := by
  simp [IsAxisSegment, Prod.ext_iff, or_comm]

private theorem inter_nonempty_iff {s t : Seg} (hs : IsAxisSegment s) (ht : IsAxisSegment t) :
    (segPoints s ∩ segPoints t).Nonempty ↔
      point s.1 ⊓ point s.2 ≤ point t.1 ⊔ point t.2 ∧
        point t.1 ⊓ point t.2 ≤ point s.1 ⊔ point s.2 := by
  change (SimpleGraph.Segment (toPoint s.1) (toPoint s.2) ∩
    SimpleGraph.Segment (toPoint t.1) (toPoint t.2)).Nonempty ↔ _
  rw [RectilinearPlanarity.axis_segment hs.2.symm, RectilinearPlanarity.axis_segment ht.2.symm,
    Set.uIcc, Set.uIcc, Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff,
    and_iff_right inf_le_sup, and_iff_left inf_le_sup]
  simp [Prod.le_def]

-- A drawing can be given by the ends of its segments, with natural coordinates.
private theorem isTwoDir_iff {V : Type} {n : ℕ} (e : V ≃ Fin n) {G : SimpleGraph (Fin n)} :
    IsTwoDir G ↔ ∃ A : V → Box, (∀ v, Axial (A v)) ∧
      ∀ v w, v ≠ w → (G.Adj (e v) (e w) ↔ Meets (A v) (A w)) := by
  constructor
  · rintro ⟨rep, axis, adj⟩
    let lo (v) := point (rep (e v)).1 ⊓ point (rep (e v)).2
    let hi (v) := point (rep (e v)).1 ⊔ point (rep (e v)).2
    have := Finite.of_injective e e.injective
    obtain ⟨m, hl⟩ := Finite.exists_ge lo
    have hh (v) : m ≤ hi v := (hl v).trans inf_le_sup
    -- Move the drawing to the first quadrant.
    let f (z : ℤ × ℤ) : ℕ × ℕ := ((z.1 - m.1).toNat, (z.2 - m.2).toNat)
    have hf {z w} (hz : m ≤ z) (hw : m ≤ w) : f z ≤ f w ↔ z ≤ w := by
      simp only [f, Prod.le_def] at *
      omega
    refine ⟨fun v => (f (lo v), f (hi v)), fun v => ?_, fun v w h => ?_⟩
    · obtain ⟨hne, h⟩ := isAxisSegment_iff.mp (axis (e v))
      exact ⟨(lt_iff_lt_of_le_iff_le' (hf (hh v) (hl v)) (hf (hl v) (hh v))).mpr
        (inf_lt_sup.mpr hne), h.imp (fun h => by simp [f, lo, hi, h]) fun h => by
          simp [f, lo, hi, h]⟩
    · rw [adj _ _ (e.injective.ne h), inter_nonempty_iff (axis _) (axis _), Meets,
        hf (hl v) (hh w), hf (hl w) (hh v)]
  · rintro ⟨A, axis, adj⟩
    let g (z : ℕ × ℕ) : PlanarInterconnectionGrid.EncodedPoint := ((z.1, 0), (z.2, 0))
    have hg (z) : point (g z) = (↑z.1, ↑z.2) := by simp [point, toInt, g]
    have hs (v) : IsAxisSegment (g (A v).1, g (A v).2) := by
      simpa [isAxisSegment_iff, hg, Prod.ext_iff] using And.intro (axis v).1.ne (axis v).2
    refine ⟨fun x => (g (A (e.symm x)).1, g (A (e.symm x)).2), fun x => hs _, fun x y h => ?_⟩
    have := adj _ _ (e.symm.injective.ne h)
    rw [e.apply_symm_apply, e.apply_symm_apply] at this
    rw [this, inter_nonempty_iff (hs _) (hs _)]
    have hx := (axis (e.symm x)).1.le
    have hy := (axis (e.symm y)).1.le
    simp only [hg, Meets, Prod.le_def, Prod.fst_inf, Prod.snd_inf, Prod.fst_sup,
      Prod.snd_sup] at *
    omega

/-! ### Two copies of each vertex -/

-- The copies of the left vertex `u` are `2 * u` and `2 * u + 1`, those of the right vertex `w`
-- are `2 * (a + w)` and `2 * (a + w) + 1`, where `a` is the number of left vertices.
private def twins (i : GridIntersectionGraphRecognitionInstance) : TwoDirRecognitionInstance :=
  ((i.1 + i.2.1) * 2, i.2.2.flatMap fun e =>
    [(2 * e.1, 2 * (i.1 + e.2)), (2 * e.1, 2 * (i.1 + e.2) + 1),
      (2 * e.1 + 1, 2 * (i.1 + e.2)), (2 * e.1 + 1, 2 * (i.1 + e.2) + 1)])

variable {a b : ℕ} {E : List (ℕ × ℕ)}

private theorem mem_twins {x y : ℕ} :
    (x, y) ∈ (twins (a, b, E)).2 ↔ a ≤ y / 2 ∧ (x / 2, y / 2 - a) ∈ E := by
  simp only [twins, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u, w⟩, he, h⟩
    dsimp only at h
    obtain ⟨rfl, rfl⟩ : u = x / 2 ∧ w = y / 2 - a := by omega
    exact ⟨by omega, he⟩
  · rintro ⟨h, he⟩
    exact ⟨_, he, by dsimp only; omega⟩

private theorem twins_wellFormed (h : GridIntersectionGraphRecognition.WellFormed (a, b, E)) :
    WellFormed (twins (a, b, E)) := by
  obtain ⟨nd, lt⟩ := h
  constructor
  · refine List.nodup_flatMap.mpr ⟨fun e _ => by simp, nd.imp fun {e f} ne z he hf => ne ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at he hf
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨x, y⟩ h
    obtain ⟨h1, h2⟩ := mem_twins.mp h
    obtain ⟨h3, h4⟩ := lt _ h2
    have h5 (h : (y, x) ∈ (twins (a, b, E)).2) := (mem_twins.mp h).1
    dsimp only [twins] at h3 h4 h5 ⊢
    exact ⟨by omega, by omega, by omega, fun h => by have := h5 h; omega⟩

-- The vertices of `twins`: an old vertex and the number of its copy.
private def copy : (Fin a ⊕ Fin b) × Fin 2 ≃ Fin (twins (a, b, E)).1 :=
  (finSumFinEquiv.prodCongr (.refl _)).trans finProdFinEquiv

private theorem copy_div (p : (Fin a ⊕ Fin b) × Fin 2) :
    (copy (E := E) p).val / 2 = p.1.elim Fin.val fun w => a + w.val := by
  obtain ⟨u | w, t⟩ := p
  · change (t.val + 2 * u.val) / 2 = u.val
    omega
  · change (t.val + 2 * (a + w.val)) / 2 = a + w.val
    omega

-- Adjacency in the given bipartite graph.
private def Joined (E : List (ℕ × ℕ)) : Fin a ⊕ Fin b → Fin a ⊕ Fin b → Prop
  | .inl u, .inr w | .inr w, .inl u => (u.val, w.val) ∈ E
  | _, _ => False

private theorem adj_iff (hE : ∀ e ∈ E, e.1 < a ∧ e.2 < b) (p q : (Fin a ⊕ Fin b) × Fin 2) :
    (Graph (twins (a, b, E))).Adj (copy p) (copy q) ↔ Joined E p.1 q.1 := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_twins, mem_twins,
    copy_div, copy_div, copy.injective.ne_iff]
  obtain ⟨u | w, s⟩ := p <;> obtain ⟨u' | w', t⟩ := q <;>
    simp only [Joined, Sum.elim_inl, Sum.elim_inr] <;> grind

/-! ### From a grid drawing to a drawing of the copies -/

private theorem of_grid (hE : ∀ e ∈ E, e.1 < a ∧ e.2 < b)
    (hf : GridIntersectionGraphRecognitionFeasible (a, b, E)) :
    IsTwoDir (Graph (twins (a, b, E))) := by
  obtain ⟨h, v, oh, ov, dh, dv, cr⟩ := hf
  dsimp only at h v oh ov dh dv cr
  let A : (Fin a ⊕ Fin b) × Fin 2 → Box
    | (.inl u, t) => ((2 * (h u).2.1, 2 * (h u).1 + t), (2 * (h u).2.2 + 1, 2 * (h u).1 + t))
    | (.inr w, t) => ((2 * (v w).1 + t, 2 * (v w).2.1), (2 * (v w).1 + t, 2 * (v w).2.2 + 1))
  refine (isTwoDir_iff copy).mpr ⟨A, ?_, fun p q ne => ?_⟩
  · rintro ⟨u | w, t⟩
    · have := oh u
      exact ⟨Prod.mk_lt_mk.mpr (.inl ⟨by omega, le_rfl⟩), .inr rfl⟩
    · have := ov w
      exact ⟨Prod.mk_lt_mk.mpr (.inr ⟨le_rfl, by omega⟩), .inl rfl⟩
  · rw [adj_iff hE]
    obtain ⟨u | w, s⟩ := p <;> obtain ⟨u' | w', t⟩ := q <;>
      simp only [Joined, Meets, A, Prod.mk_le_mk] <;> grind

/-! ### From a drawing of the copies to a grid drawing -/

-- Four segments that form an induced four-cycle alternate between the two directions.
private theorem corner {A A' B B' : Box} (hA : Axial A) (hA' : Axial A') (hB : Axial B)
    (hB' : Axial B') (nA : ¬Meets A A') (nB : ¬Meets B B') (h₁ : Meets A B) (h₂ : Meets A B')
    (h₃ : Meets A' B) (h₄ : Meets A' B') : A.1.2 = A.2.2 ↔ B.1.1 = B.2.1 := by
  simp only [Axial, Meets, Prod.lt_iff, Prod.le_def] at *
  omega

-- Ordinate and ends of the segment of a left vertex in the grid drawing. A horizontal segment is
-- kept, a vertical one is reflected and moved beyond the abscissa `N`.
private def row (N : ℕ) (A : Box) : ℕ × ℕ × ℕ :=
  if A.1.2 = A.2.2 then (A.1.2, A.1.1, A.2.1) else (A.1.1, N + 1 + A.1.2, N + 1 + A.2.2)

-- Abscissa and ends of the segment of a right vertex. A vertical segment is kept, a horizontal one
-- is reflected and moved beyond the abscissa `N`.
private def col (N : ℕ) (A : Box) : ℕ × ℕ × ℕ :=
  if A.1.1 = A.2.1 then (A.1.1, A.1.2, A.2.2) else (N + 1 + A.1.2, A.1.1, A.2.1)

private theorem to_grid (hE : ∀ e ∈ E, e.1 < a ∧ e.2 < b)
    (hG : IsTwoDir (Graph (twins (a, b, E)))) :
    GridIntersectionGraphRecognitionFeasible (a, b, E) := by
  obtain ⟨A, axis, adj⟩ := (isTwoDir_iff copy).mp hG
  obtain ⟨N, hN⟩ := Finite.exists_le fun p => (A p).2.1
  have adj (p q) (h : p ≠ q) := (adj_iff hE p q).symm.trans (adj p q h)
  have cross (u w s t) : (u.val, w.val) ∈ E ↔ Meets (A (.inl u, s)) (A (.inr w, t)) :=
    adj (.inl u, s) (.inr w, t) (by simp)
  have left {u u' s t} (h : (u, s) ≠ (u', t)) : ¬Meets (A (.inl u, s)) (A (.inl u', t)) :=
    (adj _ _ (by simpa using h)).not.mp id
  have right {w w' s t} (h : (w, s) ≠ (w', t)) : ¬Meets (A (.inr w, s)) (A (.inr w', t)) :=
    (adj _ _ (by simpa using h)).not.mp id
  refine ⟨fun u => row N (A (.inl u, 0)), fun w => col N (A (.inr w, 0)), fun u => ?_, fun w => ?_,
    fun u u' h => ?_, fun w w' h => ?_, fun u w => ?_⟩
  · grind [Axial, row, Prod.lt_iff]
  · grind [Axial, col, Prod.lt_iff]
  · have := left (s := 0) (t := 0) fun e => h (congrArg Prod.fst e)
    grind [Axial, Meets, row, Prod.lt_iff, Prod.le_def]
  · have := right (s := 0) (t := 0) fun e => h (congrArg Prod.fst e)
    grind [Axial, Meets, col, Prod.lt_iff, Prod.le_def]
  · have turn (h) := corner (axis (.inl u, 0)) (axis (.inl u, 1)) (axis (.inr w, 0))
      (axis (.inr w, 1)) (left (by simp)) (right (by simp)) ((cross u w _ _).mp h)
      ((cross u w _ _).mp h) ((cross u w _ _).mp h) ((cross u w _ _).mp h)
    rw [cross u w 0 0] at turn ⊢
    grind [Axial, Meets, row, col, Prod.lt_iff, Prod.le_def]

/-! ### The reduction -/

-- Malformed instances are sent to a malformed instance.
private def convert (i : GridIntersectionGraphRecognitionInstance) : TwoDirRecognitionInstance :=
  if decide (i.2.2.dedup = i.2.2) && i.2.2.all fun e => decide (e.1 < i.1) && decide (e.2 < i.2.1)
  then twins i else (0, [(0, 0)])

private theorem polyConvert : PolyRaw convert := by
  unfold convert twins
  fun_prop

private theorem convert_iff (i : GridIntersectionGraphRecognitionInstance) :
    (GridIntersectionGraphRecognition.WellFormed i ∧ GridIntersectionGraphRecognitionFeasible i) ↔
      WellFormed (convert i) ∧ TwoDirRecognitionFeasible (convert i) := by
  obtain ⟨a, b, E⟩ := i
  have hw : GridIntersectionGraphRecognition.WellFormed (a, b, E) ↔
      (decide (E.dedup = E) && E.all fun e => decide (e.1 < a) && decide (e.2 < b)) = true := by
    simp [GridIntersectionGraphRecognition.WellFormed, List.dedup_eq_self]
  rw [convert, hw]
  split_ifs with h
  · rw [and_iff_right h, and_iff_right (twins_wellFormed (hw.mpr h))]
    exact ⟨of_grid (hw.mpr h).2, to_grid (hw.mpr h).2⟩
  · exact iff_of_false (fun h' => h h'.1) fun h' =>
      Nat.not_lt_zero _ (h'.1.2 _ List.mem_cons_self).1

/-- **SAT reduces to RECOGNITION OF 2-DIR GRAPHS.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Kratochvíl and Matoušek (1989), Theorem 1; Kratochvíl
(1994); ISGCI, class "2-DIR". -/
public theorem satDec_polyManyOneRed_twoDirRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoDirRecognitionDec := by
  open FrameLoop in
  have hd : PolyDecodable GridIntersectionGraphRecognitionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hc : PolyCanonical GridIntersectionGraphRecognitionInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
  refine .trans
    GridIntersectionGraphRecognition.satDec_polyManyOneRed_gridIntersectionGraphRecognition
    ⟨fun x => bitEncode ((bitDecode (α := GridIntersectionGraphRecognitionInstance) x).elim
      (0, [(0, 0)]) convert),
      (PolyRaw.decodeElim hc hd polyConvert _).comp KeyTheorems.PHCollapse.polyEncode,
      fun x => ?_⟩
  cases hx : bitDecode (α := GridIntersectionGraphRecognitionInstance) x with
  | none =>
    simp [GridIntersectionGraphRecognition.gridIntersectionGraphRecognitionDec,
      twoDirRecognitionDec, hx, WellFormed]
  | some i =>
    simp only [GridIntersectionGraphRecognition.gridIntersectionGraphRecognitionDec,
      twoDirRecognitionDec, hx, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (convert_iff i)

end MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition
