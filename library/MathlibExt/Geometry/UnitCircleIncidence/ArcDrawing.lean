/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.UnitCircleIncidence.QuarterArc
public import MathlibExt.Geometry.SzemerediTrotter.CrossingLemma
import Mathlib.Analysis.Convex.Segment
import MathlibExt.Geometry.SzemerediTrotter.IncidenceCounting

/-!
# The quarter-arc drawing of points and unit circles

Fix finite sets `S` of points and `Q` of centres in `ℝ × ℝ` and a quadrant `k`. On each `k`-th
quarter arc of a unit circle centred in `Q`, join the points of `S` that are consecutive in the
order of their abscissae. The resulting simple graph `arcGraph S Q k` on `S` has a drawing by these
arcs in which each edge is the graph of a continuous function, the two edges at every crossing are
disjoint, and there are at most `|Q| ^ 2` crossings, because same-quadrant quarter arcs of two
distinct unit circles meet at most once. Summed over the four quadrants, the graphs have at least
half as many edges as there are incidences between `S` and the circles, up to `4 * |Q|`.

## Main definitions

* `UnitCircleIncidence.IsQuarterStep S Q k a b`: `a` and `b` lie on a `k`-th quarter arc of a unit
  circle centred in `Q`, with `a` to the left of `b` and no point of `S` on the arc strictly
  between them in the x-coordinate.
* `UnitCircleIncidence.arcGraph S Q k`: the graph on `S` of these consecutive pairs.

## Main results

* `UnitCircleIncidence.exists_quarterArcDrawing`
* `UnitCircleIncidence.incidences_le_arcEdges`

## Implementation notes

Each edge is drawn on the quarter arc of one centre, chosen with `Classical.epsilon` from a
predicate symmetric in the two endpoints, so that both orientations of an edge use the same arc.
The finite set of recorded crossings is built as in
`MathlibExt/Geometry/SzemerediTrotter/PlaneIncidenceDrawing.lean` (adapted from there). The
incidence count applies `incidence_card_le_edge_card_add` from
`MathlibExt/Geometry/SzemerediTrotter/IncidenceCounting.lean` to the points of `S` in lexicographic
order, with the centres of `Q` playing the role of lines.
-/

@[expose] public section

namespace MathlibExt.Geometry.UnitCircleIncidence

open Set Function MathlibExt.Geometry.SzemerediTrotter

variable (S Q : Finset (ℝ × ℝ)) (k : Fin 4)

/-- **Consecutive points on a quarter arc.** The points `a` and `b` lie on the `k`-th quarter arc of
the unit circle centred at some `c ∈ Q`, `a.1 < b.1`, and no point of `S` on that quarter arc has
abscissa strictly between `a.1` and `b.1`. -/
def IsQuarterStep (a b : ℝ × ℝ) : Prop :=
  ∃ c ∈ Q, InQuarter k c a ∧ InQuarter k c b ∧ a.1 < b.1 ∧
    ∀ r ∈ S, InQuarter k c r → ¬ (a.1 < r.1 ∧ r.1 < b.1)

/-- **Quarter-arc graph.** The simple graph on the points of `S` in which two points are adjacent
when they are consecutive (`IsQuarterStep`) on a `k`-th quarter arc of a unit circle centred in
`Q`. -/
def arcGraph : SimpleGraph S :=
  SimpleGraph.fromRel fun a b => IsQuarterStep S Q k (a : ℝ × ℝ) (b : ℝ × ℝ)

section Drawing

/-- `c ∈ Q` witnesses that `a` and `b` lie on the `k`-th quarter arc of the unit circle
centred at `c`, with `a` to the left of `b` and no point of `S` on that arc strictly between
them in the x-coordinate. -/
private def StepAt (c a b : ℝ × ℝ) : Prop :=
  c ∈ Q ∧ InQuarter k c a ∧ InQuarter k c b ∧ a.1 < b.1 ∧
    ∀ r ∈ S, InQuarter k c r → ¬ (a.1 < r.1 ∧ r.1 < b.1)

/-- The centre on whose quarter arc the edge between `a` and `b` is drawn. -/
private noncomputable def arcCentre (a b : ℝ × ℝ) : ℝ × ℝ :=
  Classical.epsilon fun c => StepAt S Q k c a b ∨ StepAt S Q k c b a

private theorem arcCentre_comm (a b : ℝ × ℝ) : arcCentre S Q k a b = arcCentre S Q k b a := by
  unfold arcCentre
  congr 1
  funext c
  exact propext or_comm

/-- The graph of `quarterHeight k c` between the endpoint abscissae (a unit-circle subarc when both
lie in `quarterInterval k c`), followed from `a` to `b` at constant horizontal speed. -/
private noncomputable def arcPath (c a b : ℝ × ℝ) (ha : a.2 = quarterHeight k c a.1)
    (hb : b.2 = quarterHeight k c b.1) : Path a b where
  toFun t := (a.1 + (t : ℝ) * (b.1 - a.1), quarterHeight k c (a.1 + (t : ℝ) * (b.1 - a.1)))
  continuous_toFun := by
    have h : Continuous fun t : unitInterval => a.1 + (t : ℝ) * (b.1 - a.1) := by fun_prop
    exact h.prodMk ((continuous_quarterHeight k c).comp h)
  source' := by ext <;> simp [ha]
  target' := by ext <;> simp [hb]

variable {S Q k}

private theorem range_arcPath (c a b : ℝ × ℝ) (ha : a.2 = quarterHeight k c a.1)
    (hb : b.2 = quarterHeight k c b.1) :
    range (arcPath k c a b ha hb).toFun =
      (fun x => (x, quarterHeight k c x)) '' uIcc a.1 b.1 := by
  rw [← segment_eq_uIcc, segment_eq_image']
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, t.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨⟨θ, hθ⟩, rfl⟩

private theorem mem_range_arcPath {c a b p : ℝ × ℝ} {ha : a.2 = quarterHeight k c a.1}
    {hb : b.2 = quarterHeight k c b.1} :
    p ∈ range (arcPath k c a b ha hb).toFun ↔
      p.1 ∈ uIcc a.1 b.1 ∧ p.2 = quarterHeight k c p.1 := by
  rw [range_arcPath]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, h⟩
    exact ⟨p.1, hx, Prod.ext rfl h.symm⟩

private theorem arcPath_injective {c a b : ℝ × ℝ} {ha : a.2 = quarterHeight k c a.1}
    {hb : b.2 = quarterHeight k c b.1} (hab : a.1 ≠ b.1) :
    Injective (arcPath k c a b ha hb).toFun := by
  intro s t hst
  have h : a.1 + (s : ℝ) * (b.1 - a.1) = a.1 + (t : ℝ) * (b.1 - a.1) := congrArg Prod.fst hst
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hab.symm) (add_left_cancel h))

private theorem arcCentre_spec {u v : S} (h : (arcGraph S Q k).Adj u v) :
    StepAt S Q k (arcCentre S Q k u v) u v ∨ StepAt S Q k (arcCentre S Q k u v) v u := by
  apply Classical.epsilon_spec (p := fun c => StepAt S Q k c u v ∨ StepAt S Q k c v u)
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with ⟨c, hc, hs⟩ | ⟨c, hc, hs⟩
  · exact ⟨c, Or.inl ⟨hc, hs⟩⟩
  · exact ⟨c, Or.inr ⟨hc, hs⟩⟩

private theorem inQuarter_of_adj {u v : S} (h : (arcGraph S Q k).Adj u v) :
    arcCentre S Q k u v ∈ Q ∧ InQuarter k (arcCentre S Q k u v) u ∧
      InQuarter k (arcCentre S Q k u v) v := by
  rcases arcCentre_spec h with hs | hs
  · exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  · exact ⟨hs.1, hs.2.2.1, hs.2.1⟩

private theorem fst_ne_of_adj {u v : S} (h : (arcGraph S Q k).Adj u v) :
    (u : ℝ × ℝ).1 ≠ (v : ℝ × ℝ).1 := by
  rcases arcCentre_spec h with hs | hs
  · exact hs.2.2.2.1.ne
  · exact hs.2.2.2.1.ne'

private theorem exists_stepAt {u v : S} (h : (arcGraph S Q k).Adj u v) :
    ∃ a b : S, StepAt S Q k (arcCentre S Q k u v) a b ∧ ({u, v} : Set S) = {a, b} ∧
      uIcc (u : ℝ × ℝ).1 (v : ℝ × ℝ).1 = Icc (a : ℝ × ℝ).1 (b : ℝ × ℝ).1 := by
  rcases arcCentre_spec h with hs | hs
  · exact ⟨u, v, hs, rfl, uIcc_of_le hs.2.2.2.1.le⟩
  · exact ⟨v, u, hs, pair_comm u v, uIcc_of_ge hs.2.2.2.1.le⟩

private theorem height_of_adj {u v : S} (h : (arcGraph S Q k).Adj u v) :
    (u : ℝ × ℝ).2 = quarterHeight k (arcCentre S Q k u v) (u : ℝ × ℝ).1 ∧
      (v : ℝ × ℝ).2 = quarterHeight k (arcCentre S Q k u v) (v : ℝ × ℝ).1 :=
  ⟨(inQuarter_iff.mp (inQuarter_of_adj h).2.1).2, (inQuarter_iff.mp (inQuarter_of_adj h).2.2).2⟩

/-- The arc drawn for the edge from `u` to `v`. -/
private noncomputable def edgePath {u v : S} (h : (arcGraph S Q k).Adj u v) :
    Path (u : ℝ × ℝ) (v : ℝ × ℝ) :=
  arcPath k (arcCentre S Q k u v) u v (height_of_adj h).1 (height_of_adj h).2

private theorem range_edgePath {u v : S} (h : (arcGraph S Q k).Adj u v) :
    range (edgePath h).toFun =
      (fun x => (x, quarterHeight k (arcCentre S Q k u v) x)) ''
        uIcc (u : ℝ × ℝ).1 (v : ℝ × ℝ).1 :=
  range_arcPath _ _ _ _ _

private theorem mem_range_edgePath {u v : S} {h : (arcGraph S Q k).Adj u v} {p : ℝ × ℝ} :
    p ∈ range (edgePath h).toFun ↔
      p.1 ∈ uIcc (u : ℝ × ℝ).1 (v : ℝ × ℝ).1 ∧ p.2 = quarterHeight k (arcCentre S Q k u v) p.1 :=
  mem_range_arcPath

private theorem range_edgePath_symm {u v : S} (h : (arcGraph S Q k).Adj u v) :
    range (edgePath h).toFun = range (edgePath h.symm).toFun := by
  rw [range_edgePath, range_edgePath, arcCentre_comm, uIcc_comm]

private theorem inQuarter_of_mem_edge {u v : S} {h : (arcGraph S Q k).Adj u v} {p : ℝ × ℝ}
    (hp : p ∈ range (edgePath h).toFun) : InQuarter k (arcCentre S Q k u v) p := by
  obtain ⟨hx, hy⟩ := mem_range_edgePath.mp hp
  obtain ⟨-, hu, hv⟩ := inQuarter_of_adj h
  have hu' := (inQuarter_iff.mp hu).1
  have hv' := (inQuarter_iff.mp hv).1
  refine inQuarter_iff.mpr ⟨?_, hy⟩
  rcases le_total (u : ℝ × ℝ).1 (v : ℝ × ℝ).1 with huv | huv
  · rw [uIcc_of_le huv] at hx
    exact Icc_subset_quarterInterval hu' hv' hx
  · rw [uIcc_of_ge huv] at hx
    exact Icc_subset_quarterInterval hv' hu' hx

/-- Two consecutive pairs `a, b` and `a', b'` of `S` on the same quarter arc whose abscissa
intervals share the abscissa of a point `p` of the arc other than the four endpoints are equal. -/
private theorem stepAt_eq {c a b a' b' p : ℝ × ℝ} (h : StepAt S Q k c a b)
    (h' : StepAt S Q k c a' b') (ha : a ∈ S) (hb : b ∈ S) (ha' : a' ∈ S) (hb' : b' ∈ S)
    (hp : InQuarter k c p) (hpa : p ≠ a) (hpb : p ≠ b) (hpa' : p ≠ a') (hpb' : p ≠ b')
    (hx : p.1 ∈ Icc a.1 b.1) (hx' : p.1 ∈ Icc a'.1 b'.1) : a = a' ∧ b = b' := by
  obtain ⟨-, hac, hbc, -, hno⟩ := h
  obtain ⟨-, hac', hbc', -, hno'⟩ := h'
  have h₁ : a.1 < p.1 := lt_of_le_of_ne hx.1 fun e => hpa (hp.eq_of_fst_eq hac e.symm)
  have h₂ : p.1 < b.1 := lt_of_le_of_ne hx.2 fun e => hpb (hp.eq_of_fst_eq hbc e)
  have h₁' : a'.1 < p.1 := lt_of_le_of_ne hx'.1 fun e => hpa' (hp.eq_of_fst_eq hac' e.symm)
  have h₂' : p.1 < b'.1 := lt_of_le_of_ne hx'.2 fun e => hpb' (hp.eq_of_fst_eq hbc' e)
  have ea : a.1 = a'.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hno a' ha' hac' ⟨hlt, by linarith⟩
    · exact hno' a ha hac ⟨hlt, by linarith⟩
  have eb : b.1 = b'.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hno' b hb hbc ⟨by linarith, hlt⟩
    · exact hno b' hb' hbc' ⟨by linarith, hlt⟩
  exact ⟨hac.eq_of_fst_eq hac' ea, hbc.eq_of_fst_eq hbc' eb⟩

/-- Two edges drawn on the quarter arc of the same centre that share a point other than a vertex
have the same endpoints. -/
private theorem pair_eq_of_arcCentre_eq {u₁ v₁ u₂ v₂ : S} {h₁ : (arcGraph S Q k).Adj u₁ v₁}
    {h₂ : (arcGraph S Q k).Adj u₂ v₂} (hc : arcCentre S Q k u₁ v₁ = arcCentre S Q k u₂ v₂)
    {p : ℝ × ℝ} (hp₁ : p ∈ range (edgePath h₁).toFun) (hp₂ : p ∈ range (edgePath h₂).toFun)
    (hpv : p ∉ range (Subtype.val : S → ℝ × ℝ)) : ({u₁, v₁} : Set S) = {u₂, v₂} := by
  obtain ⟨a₁, b₁, hs₁, he₁, hI₁⟩ := exists_stepAt h₁
  obtain ⟨a₂, b₂, hs₂, he₂, hI₂⟩ := exists_stepAt h₂
  rw [← hc] at hs₂
  have hne (w : S) : p ≠ w := fun e => hpv ⟨w, e.symm⟩
  have hx₁ := (mem_range_edgePath.mp hp₁).1
  have hx₂ := (mem_range_edgePath.mp hp₂).1
  rw [hI₁] at hx₁
  rw [hI₂] at hx₂
  obtain ⟨ea, eb⟩ := stepAt_eq hs₁ hs₂ a₁.2 b₁.2 a₂.2 b₂.2 (inQuarter_of_mem_edge hp₁)
    (hne a₁) (hne b₁) (hne a₂) (hne b₂) hx₁ hx₂
  rw [he₁, he₂, Subtype.ext ea, Subtype.ext eb]

private theorem arcCentre_ne {u₁ v₁ u₂ v₂ : S} {h₁ : (arcGraph S Q k).Adj u₁ v₁}
    {h₂ : (arcGraph S Q k).Adj u₂ v₂} (hne : ({u₁, v₁} : Set S) ≠ {u₂, v₂}) {p : ℝ × ℝ}
    (hp₁ : p ∈ range (edgePath h₁).toFun) (hp₂ : p ∈ range (edgePath h₂).toFun)
    (hpv : p ∉ range (Subtype.val : S → ℝ × ℝ)) :
    arcCentre S Q k u₁ v₁ ≠ arcCentre S Q k u₂ v₂ :=
  fun hc => hne (pair_eq_of_arcCentre_eq hc hp₁ hp₂ hpv)

/-- A vertex on the arc of an edge is one of its endpoints. -/
private theorem eq_of_vertex_mem_edge {u v w : S} {h : (arcGraph S Q k).Adj u v}
    (hw : (w : ℝ × ℝ) ∈ range (edgePath h).toFun) : w = u ∨ w = v := by
  obtain ⟨a, b, hs, he, hI⟩ := exists_stepAt h
  have hx := (mem_range_edgePath.mp hw).1
  rw [hI] at hx
  have hq := inQuarter_of_mem_edge hw
  have hab : w = a ∨ w = b := by
    by_contra hne
    obtain ⟨hna, hnb⟩ := not_or.mp hne
    have h₁ : (a : ℝ × ℝ).1 < (w : ℝ × ℝ).1 :=
      lt_of_le_of_ne hx.1 fun e => hna (Subtype.ext (hq.eq_of_fst_eq hs.2.1 e.symm))
    have h₂ : (w : ℝ × ℝ).1 < (b : ℝ × ℝ).1 :=
      lt_of_le_of_ne hx.2 fun e => hnb (Subtype.ext (hq.eq_of_fst_eq hs.2.2.1 e))
    exact hs.2.2.2.2 w w.2 hq ⟨h₁, h₂⟩
  have hmem : w ∈ ({u, v} : Set S) := by
    rw [he]
    rcases hab with rfl | rfl <;> simp
  simpa using hmem

/-- The arcs of two edges with different endpoints meet in finitely many points. -/
private theorem finite_inter {u₁ v₁ u₂ v₂ : S} (h₁ : (arcGraph S Q k).Adj u₁ v₁)
    (h₂ : (arcGraph S Q k).Adj u₂ v₂) (hne : ({u₁, v₁} : Set S) ≠ {u₂, v₂}) :
    (range (edgePath h₁).toFun ∩ range (edgePath h₂).toFun).Finite := by
  by_cases hc : arcCentre S Q k u₁ v₁ = arcCentre S Q k u₂ v₂
  · refine (finite_range (Subtype.val : S → ℝ × ℝ)).subset ?_
    rintro p ⟨hp₁, hp₂⟩
    by_contra hpv
    exact hne (pair_eq_of_arcCentre_eq hc hp₁ hp₂ hpv)
  · exact (inQuarter_inter_subsingleton hc).finite.subset fun p hp =>
      ⟨inQuarter_of_mem_edge hp.1, inQuarter_of_mem_edge hp.2⟩

/-- Two edges meeting at a point other than a vertex have no common endpoint. -/
private theorem crossing_disjoint {u₁ v₁ u₂ v₂ : S} {h₁ : (arcGraph S Q k).Adj u₁ v₁}
    {h₂ : (arcGraph S Q k).Adj u₂ v₂} (hne : ({u₁, v₁} : Set S) ≠ {u₂, v₂}) {p : ℝ × ℝ}
    (hp₁ : p ∈ range (edgePath h₁).toFun) (hp₂ : p ∈ range (edgePath h₂).toFun)
    (hpv : p ∉ range (Subtype.val : S → ℝ × ℝ)) {w : S} (hw₁ : w = u₁ ∨ w = v₁)
    (hw₂ : w = u₂ ∨ w = v₂) : False := by
  have hc := arcCentre_ne hne hp₁ hp₂ hpv
  have hq₁ : InQuarter k (arcCentre S Q k u₁ v₁) w := by
    rcases hw₁ with rfl | rfl
    · exact (inQuarter_of_adj h₁).2.1
    · exact (inQuarter_of_adj h₁).2.2
  have hq₂ : InQuarter k (arcCentre S Q k u₂ v₂) w := by
    rcases hw₂ with rfl | rfl
    · exact (inQuarter_of_adj h₂).2.1
    · exact (inQuarter_of_adj h₂).2.2
  exact hpv ⟨w, inQuarter_inter_subsingleton hc ⟨hq₁, hq₂⟩
    ⟨inQuarter_of_mem_edge hp₁, inQuarter_of_mem_edge hp₂⟩⟩

/-- An injective numbering of the points of `S`. -/
private noncomputable def arcInd (v : S) : ℕ := (Fintype.equivFin S v : ℕ)

private theorem arcInd_injective : Injective (arcInd : S → ℕ) :=
  Fin.val_injective.comp (Fintype.equivFin S).injective

private theorem eq_of_pair_eq {a b a' b' : S} (he : ({a, b} : Set S) = {a', b'})
    (h : arcInd a < arcInd b) (h' : arcInd a' < arcInd b') : a = a' ∧ b = b' := by
  rcases pair_eq_pair_iff.mp he with hab | ⟨rfl, rfl⟩
  · exact hab
  · omega

variable (S Q k) in
/-- The crossings of the quarter-arc drawing, in the format of `GraphDrawing.crossings_spec`. -/
private def arcCrossings : Set ((ℝ × ℝ) × S × S × S × S) :=
  {x | ∃ (h₁ : (arcGraph S Q k).Adj x.2.1 x.2.2.1)
      (h₂ : (arcGraph S Q k).Adj x.2.2.2.1 x.2.2.2.2),
    arcInd x.2.1 < arcInd x.2.2.1 ∧ arcInd x.2.2.2.1 < arcInd x.2.2.2.2 ∧
    (arcInd x.2.1 < arcInd x.2.2.2.1 ∨
      (arcInd x.2.1 = arcInd x.2.2.2.1 ∧ arcInd x.2.2.1 < arcInd x.2.2.2.2)) ∧
    ({x.2.1, x.2.2.1} : Set S) ≠ {x.2.2.2.1, x.2.2.2.2} ∧
    x.1 ∈ range (edgePath h₁).toFun ∧ x.1 ∈ range (edgePath h₂).toFun ∧
    x.1 ∉ range (Subtype.val : S → ℝ × ℝ)}

variable (S Q k) in
private theorem arcCrossings_finite : (arcCrossings S Q k).Finite := by
  let Edges := {e : S × S × S × S // (arcGraph S Q k).Adj e.1 e.2.1 ∧
    (arcGraph S Q k).Adj e.2.2.1 e.2.2.2 ∧ ({e.1, e.2.1} : Set S) ≠ {e.2.2.1, e.2.2.2}}
  let fiber (e : Edges) : Set ((ℝ × ℝ) × S × S × S × S) :=
    (fun x => (x, e.val)) '' (range (edgePath e.property.1).toFun ∩
      range (edgePath e.property.2.1).toFun)
  have hfiber (e : Edges) : (fiber e).Finite :=
    (finite_inter e.property.1 e.property.2.1 e.property.2.2).image _
  refine (finite_iUnion hfiber).subset ?_
  rintro ⟨x, p, q, r, s⟩ ⟨h₁, h₂, -, -, -, hne, hx₁, hx₂, -⟩
  exact mem_iUnion.mpr ⟨⟨(p, q, r, s), h₁, h₂, hne⟩, x, ⟨hx₁, hx₂⟩, rfl⟩

variable (S Q k) in
/-- Each crossing is determined by the ordered pair of centres of the arcs of its two edges. -/
private theorem arcCrossings_card_le : (arcCrossings_finite S Q k).toFinset.card ≤ Q.card ^ 2 := by
  rw [sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun z => (arcCentre S Q k z.2.1 z.2.2.1, arcCentre S Q k z.2.2.2.1 z.2.2.2.2)) ?_ ?_
  · rintro ⟨p, u₁, v₁, u₂, v₂⟩ hz
    obtain ⟨h₁, h₂, -⟩ := (Finite.mem_toFinset _).mp (Finset.mem_coe.mp hz)
    exact Finset.mem_coe.mpr
      (Finset.mem_product.mpr ⟨(inQuarter_of_adj h₁).1, (inQuarter_of_adj h₂).1⟩)
  · rintro ⟨p, u₁, v₁, u₂, v₂⟩ hz ⟨p', u₁', v₁', u₂', v₂'⟩ hz' hf
    obtain ⟨h₁, h₂, hi₁, hi₂, -, hne, hp₁, hp₂, hpv⟩ :=
      (Finite.mem_toFinset _).mp (Finset.mem_coe.mp hz)
    obtain ⟨h₁', h₂', hi₁', hi₂', -, -, hp₁', hp₂', -⟩ :=
      (Finite.mem_toFinset _).mp (Finset.mem_coe.mp hz')
    obtain ⟨hc₁, hc₂⟩ := Prod.mk.inj hf
    have hcc := arcCentre_ne hne hp₁ hp₂ hpv
    have hq₁ : InQuarter k (arcCentre S Q k u₁ v₁) p' := by
      rw [hc₁]
      exact inQuarter_of_mem_edge hp₁'
    have hq₂ : InQuarter k (arcCentre S Q k u₂ v₂) p' := by
      rw [hc₂]
      exact inQuarter_of_mem_edge hp₂'
    have hpp : p = p' := inQuarter_inter_subsingleton hcc
      ⟨inQuarter_of_mem_edge hp₁, inQuarter_of_mem_edge hp₂⟩ ⟨hq₁, hq₂⟩
    subst hpp
    obtain ⟨rfl, rfl⟩ := eq_of_pair_eq (pair_eq_of_arcCentre_eq hc₁ hp₁ hp₁' hpv) hi₁ hi₁'
    obtain ⟨rfl, rfl⟩ := eq_of_pair_eq (pair_eq_of_arcCentre_eq hc₂ hp₂ hp₂' hpv) hi₂ hi₂'
    rfl

end Drawing

/-- **The quarter-arc drawing.** The graph `arcGraph S Q k` has a drawing that places each point at
itself, draws each edge as the graph of a continuous function over the interval between the
abscissae of its endpoints, has vertex-disjoint edges at every crossing, and has at most `|Q| ^ 2`
crossings. -/
theorem exists_quarterArcDrawing :
    ∃ D : GraphDrawing (arcGraph S Q k),
      (∀ v, D.vertexMap v = (v : ℝ × ℝ)) ∧
      (∀ u v : S, ∀ h : (arcGraph S Q k).Adj u v, (D.vertexMap u).1 < (D.vertexMap v).1 →
        ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc (D.vertexMap u).1 (D.vertexMap v).1) ∧
          range (D.edgeArc h).toFun =
            (fun x => (x, φ x)) '' Icc (D.vertexMap u).1 (D.vertexMap v).1) ∧
      (∀ x ∈ D.crossings, Disjoint (CrossingDeletion.firstEdge x).toFinset
        (CrossingDeletion.secondEdge x).toFinset) ∧
      D.numCrossings ≤ Q.card ^ 2 := by
  classical
  refine ⟨{ ind := arcInd
            ind_injective := arcInd_injective
            vertexMap := Subtype.val
            vertexMap_injective := Subtype.coe_injective
            edgeArc := fun {_ _} h => edgePath h
            no_self_cross := fun _ _ h => arcPath_injective (fst_ne_of_adj h)
            no_vertex_on_edge := fun _ _ _ _ hwu hwv hw => (eq_of_vertex_mem_edge hw).elim hwu hwv
            no_double_edge := fun _ _ h => range_edgePath_symm h
            finite_crossings := fun _ _ _ _ h₁ h₂ hne => finite_inter h₁ h₂ hne
            crossings := (arcCrossings_finite S Q k).toFinset
            crossings_spec := fun _ _ _ _ _ => (Finite.mem_toFinset _).trans Iff.rfl },
    fun _ => rfl, ?_, ?_, arcCrossings_card_le S Q k⟩
  · intro u v h huv
    refine ⟨quarterHeight k (arcCentre S Q k u v), (continuous_quarterHeight k _).continuousOn, ?_⟩
    have hr := range_edgePath h
    rw [uIcc_of_le huv.le] at hr
    exact hr
  · rintro ⟨p, u₁, v₁, u₂, v₂⟩ hx
    obtain ⟨h₁, h₂, -, -, -, hne, hp₁, hp₂, hpv⟩ := (Finite.mem_toFinset _).mp hx
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    simp only [CrossingDeletion.firstEdge, CrossingDeletion.secondEdge, Sym2.mem_toFinset,
      Sym2.mem_iff] at hw₁ hw₂
    exact crossing_disjoint hne hp₁ hp₂ hpv hw₁ hw₂

section Incidences

/-- The lexicographic order on the points of `S`. -/
private noncomputable abbrev lexOrder : LinearOrder S :=
  LinearOrder.lift' (fun p : S => toLex (p : ℝ × ℝ)) (toLex.injective.comp Subtype.coe_injective)

/-- The strict order of `lexOrder S`. -/
private noncomputable abbrev lexLT : LT S := (lexOrder S).toLT
/-- The non-strict order of `lexOrder S`. -/
private noncomputable abbrev lexLE : LE S := (lexOrder S).toLE
/-- The partial order underlying `lexOrder S`. -/
private noncomputable abbrev lexPartialOrder : PartialOrder S := (lexOrder S).toPartialOrder
/-- The preorder underlying `lexOrder S`. -/
private noncomputable abbrev lexPreorder : Preorder S := (lexOrder S).toPartialOrder.toPreorder

attribute [local instance 2000] lexOrder lexLT lexLE lexPartialOrder lexPreorder

variable {S Q k}

private theorem lt_iff_toLex {p q : S} : p < q ↔ toLex (p : ℝ × ℝ) < toLex (q : ℝ × ℝ) :=
  Iff.rfl

private theorem fst_lt_of_lt {c : ℝ × ℝ} {p q : S} (hp : InQuarter k c p)
    (hq : InQuarter k c q) (hpq : p < q) : (p : ℝ × ℝ).1 < (q : ℝ × ℝ).1 := by
  rcases Prod.Lex.toLex_lt_toLex.mp (lt_iff_toLex.mp hpq) with h | ⟨h, h₂⟩
  · exact h
  · rw [hp.eq_of_fst_eq hq h] at h₂
    exact (lt_irrefl _ h₂).elim

open Classical in
/-- The graph of consecutive points of `S` (in lexicographic order) on the `k`-th quarter arcs of
the circles centred in `Q` is a subgraph of `arcGraph S Q k`. -/
private theorem incidenceGraph_le_arcGraph :
    IncidenceAlgebra.incidenceGraph (Finset.univ : Finset S) Q
        (fun (p : S) (c : ℝ × ℝ) => InQuarter k c p) ≤ arcGraph S Q k := by
  have key {a b : S} (hab : a < b)
      (hadj : (IncidenceAlgebra.incidenceGraph (Finset.univ : Finset S) Q
        (fun (p : S) (c : ℝ × ℝ) => InQuarter k c p)).Adj a b) :
      IsQuarterStep S Q k a b := by
    obtain ⟨c, hc, hpair⟩ := IncidenceAlgebra.incidenceGraph_adj_ordered _ _ _ hab hadj
    obtain ⟨ha, hb⟩ := List.of_mem_zip hpair
    have ha' : InQuarter k c a := by simpa [IncidenceAlgebra.pointsOn] using ha
    have hb' : InQuarter k c b := by
      simpa [IncidenceAlgebra.pointsOn] using List.mem_of_mem_drop hb
    refine ⟨c, hc, ha', hb', fst_lt_of_lt ha' hb' hab, fun r hr hrc hbetween => ?_⟩
    have hlisted : (⟨r, hr⟩ : S) ∈ IncidenceAlgebra.pointsOn (Finset.univ : Finset S)
        (fun (p : S) (c : ℝ × ℝ) => InQuarter k c p) c := by
      simpa [IncidenceAlgebra.pointsOn] using hrc
    exact IncidenceAlgebra.consecutivePairs_no_between lt_asymm (Finset.sortedLT_sort _).pairwise
      hpair hlisted ⟨lt_iff_toLex.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hbetween.1)),
        lt_iff_toLex.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hbetween.2))⟩
  intro p q hpq
  rw [arcGraph, SimpleGraph.fromRel_adj]
  refine ⟨hpq.ne, ?_⟩
  rcases lt_or_gt_of_ne hpq.ne with h | h
  · exact Or.inl (key h hpq)
  · exact Or.inr (key h hpq.symm)

open Classical in
/-- The incidences between `S` and the `k`-th quarter arcs of the circles centred in `Q` number at
most the edges of `arcGraph S Q k` plus `|Q|`: distinct same-quadrant quarter arcs share at most
one point, so no consecutive pair is counted twice. -/
private theorem quarter_incidences_le :
    ((S ×ˢ Q).filter fun x => InQuarter k x.2 x.1).card ≤
      (arcGraph S Q k).edgeFinset.card + Q.card := by
  have hmeets : ∀ ℓ ∈ Q, ∀ m ∈ Q, ℓ ≠ m → ∀ p q : S, InQuarter k ℓ p → InQuarter k ℓ q →
      InQuarter k m p → InQuarter k m q → p = q :=
    fun ℓ _ m _ hne p q hpℓ hqℓ hpm hqm =>
      Subtype.ext (inQuarter_inter_subsingleton hne ⟨hpℓ, hpm⟩ ⟨hqℓ, hqm⟩)
  have hinc := IncidenceAlgebra.incidence_card_le_edge_card_add (Finset.univ : Finset S) Q
    (fun (p : S) (c : ℝ × ℝ) => InQuarter k c p) hmeets
  have hgraph := Finset.card_le_card
    (SimpleGraph.edgeFinset_subset_edgeFinset.mpr (incidenceGraph_le_arcGraph (S := S) (Q := Q)
      (k := k)))
  have hsub : ((S ×ˢ Q).filter fun x => InQuarter k x.2 x.1) ⊆
      (((Finset.univ : Finset S).product Q).filter
        fun x => InQuarter k x.2 (x.1 : ℝ × ℝ)).image fun x => ((x.1 : ℝ × ℝ), x.2) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_product] at hx
    exact Finset.mem_image.mpr ⟨(⟨x.1, hx.1.1⟩, x.2),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hx.1.2⟩, hx.2⟩, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ ≤ _ := hinc
    _ ≤ _ := by omega

end Incidences

open Classical in
/-- **Incidences against arc edges.** The number of pairs `(p, c) ∈ S × Q` with `p` on the unit
circle centred at `c` is at most `4 * |Q|` plus twice the total number of edges of the four
quarter-arc graphs. -/
theorem incidences_le_arcEdges :
    ((S ×ˢ Q).filter fun x => OnUnitCircle x.2 x.1).card ≤
      4 * Q.card + 2 * ∑ k : Fin 4, (arcGraph S Q k).edgeFinset.card := by
  have hcover : ((S ×ˢ Q).filter fun x => OnUnitCircle x.2 x.1) ⊆
      Finset.univ.biUnion fun k : Fin 4 => (S ×ˢ Q).filter fun x => InQuarter k x.2 x.1 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨k, hk⟩ := exists_inQuarter hx.2
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx.1, hk⟩⟩
  calc _ ≤ _ := Finset.card_le_card hcover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ k : Fin 4, ((arcGraph S Q k).edgeFinset.card + Q.card) :=
      Finset.sum_le_sum fun k _ => quarter_incidences_le
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      omega

end MathlibExt.Geometry.UnitCircleIncidence
