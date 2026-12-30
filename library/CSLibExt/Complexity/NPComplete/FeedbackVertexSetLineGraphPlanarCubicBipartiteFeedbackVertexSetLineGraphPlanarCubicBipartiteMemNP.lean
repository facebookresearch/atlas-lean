/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Order.FixedPoints
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feedback vertex set on line graphs of planar cubic bipartite graphs belongs to NP

`feedbackVertexSetLineGraphPlanarCubicBipartite_mem_NP` proves membership using a quadratic
certificate. One row per input vertex records the endpoints of a root edge, its rank in a
vertical sweep, and a depth in the surviving forest. The certificate also lists the two-coloring
of the root graph and the vertices to delete.

The verifier checks the endpoint incidences, the line graph adjacency relation and the two
orders. A monotone fixed point reconstructs a crossing-free drawing from consistent orders.
Conversely, a drawing supplies the orders by sorting overlapping edges by height. Forest depths
certify acyclicity because a deepest vertex on a cycle would have two shallower neighbors.

## Attribution
Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET;
A. Munaro, "On line graphs of subcubic triangle-free graphs", Discrete Mathematics 340(6)
(2017), 1210-1226, doi:10.1016/j.disc.2017.01.006, Theorem 24.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetLineGraphPlanarCubicBipartite

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

@[expose] public section

open Classical in
/-- `G` is the line graph of a planar cubic bipartite graph: some planar, bipartite, 3-regular
graph `H` on `Fin m` has a line graph isomorphic to `G`. -/
def IsLineGraphOfPlanarCubicBipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
    H.IsPlanar ∧ H.IsBipartite ∧ H.IsRegularOfDegree 3 ∧ Nonempty (G ≃g H.lineGraph)

/-- Well-formedness of an instance: a well-formed FEEDBACK VERTEX SET instance whose graph is the
line graph of a planar cubic bipartite graph. -/
def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  FeedbackVertexSet.WellFormed i ∧ IsLineGraphOfPlanarCubicBipartite (Graph i)

open Classical in
/-- FEEDBACK VERTEX SET on line graphs of planar cubic bipartite graphs as a decision problem
over bitstrings. -/
noncomputable def feedbackVertexSetLineGraphPlanarCubicBipartiteDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSetFeasible i)
  | none => false

end

open SimpleGraph MetaMathlibExt
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open FeedbackVertexSetBipartite (forest_depth)

/-! ### Recovering a drawing from two orders -/

private structure Sweep (V E : Type) where
  x : V → ℝ
  inj : Function.Injective x
  a : E → V
  b : E → V
  span : ∀ e, x (a e) < x (b e)
  simple : ∀ e f, a e = a f → b e = b f → e = f
  r : E → ℕ
  distinct : Function.Injective r
  consistent : ∀ e f g v, (v = a e ∨ v = b e) → (v = a g ∨ v = b g) →
    x (a f) < x v → x v < x (b f) → (r e < r f ↔ r g < r f)

namespace Sweep

variable {V E : Type} (D : Sweep V E)

private def inside (e : E) (t : ℝ) := D.x (D.a e) < t ∧ t < D.x (D.b e)

private def tip (e : E) (v : V) := v = D.a e ∨ v = D.b e

private def below (v : V) (e : E) :=
  D.inside e (D.x v) ∧ ∃ g, D.tip g v ∧ D.r e < D.r g

private def above (v : V) (e : E) :=
  D.inside e (D.x v) ∧ ∃ g, D.tip g v ∧ D.r g < D.r e

private noncomputable def h (y : V → ℝ) (e : E) (t : ℝ) : ℝ :=
  y (D.a e) + (t - D.x (D.a e)) * ((y (D.b e) - y (D.a e)) /
    (D.x (D.b e) - D.x (D.a e)))

private theorem atTip (y : V → ℝ) {e : E} {v : V} (hv : D.tip e v) :
    D.h y e (D.x v) = y v := by
  rcases hv with rfl | rfl
  · simp [h]
  · simp [h, mul_div_assoc', sub_ne_zero.mpr (D.span e).ne']

private theorem tip_ne {e : E} {v : V} (hv : D.tip e v) (hi : D.inside e (D.x v)) :
    False := by
  rcases hv with rfl | rfl
  · exact lt_irrefl _ hi.1
  · exact lt_irrefl _ hi.2

private theorem hmono {e : E} {v : V} (hi : D.inside e (D.x v))
    {y z : V → ℝ} (hy : y ≤ z) : D.h y e (D.x v) ≤ D.h z e (D.x v) := by
  have hp := sub_pos.mpr (D.span e)
  have ha := mul_nonneg (sub_nonneg.mpr hi.1.le) (sub_nonneg.mpr (hy (D.b e)))
  have hb := mul_nonneg (sub_nonneg.mpr hi.2.le) (sub_nonneg.mpr (hy (D.a e)))
  unfold h
  rw [← mul_div_assoc, ← mul_div_assoc, add_div' _ _ _ hp.ne', add_div' _ _ _ hp.ne',
    div_le_div_iff_of_pos_right hp]
  linarith

variable [Finite E]

private structure Balance (y L U : V → ℝ) : Prop where
  mid : ∀ v, 2 * y v = L v + U v
  lower : ∀ v e, D.below v e → D.h y e (D.x v) ≤ L v
  upper : ∀ v e, D.above v e → U v ≤ D.h y e (D.x v)
  low : ∀ v, L v = 0 ∨ ∃ e, D.below v e ∧ D.h y e (D.x v) = L v
  high : ∀ v, U v = 1 ∨ ∃ e, D.above v e ∧ D.h y e (D.x v) = U v
  bounds : ∀ v, 0 ≤ y v ∧ y v ≤ 1

private theorem balance : ∃ y L U, D.Balance y L U := by
  classical
  let edgeType := Fintype.ofFinite E
  let I := Set.Icc (0 : ℝ) 1
  let Y (p : V → ↥I) (v : V) : ℝ := (p v).val
  let S (p : V → ↥I) (v : V) := insert (0 : ℝ)
    ((Finset.univ.filter (D.below v)).image fun e => D.h (Y p) e (D.x v))
  let T (p : V → ↥I) (v : V) := insert (1 : ℝ)
    ((Finset.univ.filter (D.above v)).image fun e => D.h (Y p) e (D.x v))
  let L (p : V → ↥I) (v : V) := (S p v).max' (Finset.insert_nonempty ..)
  let U (p : V → ↥I) (v : V) := (T p v).min' (Finset.insert_nonempty ..)
  have low (p v) : L p v = 0 ∨ ∃ e, D.below v e ∧ D.h (Y p) e (D.x v) = L p v := by
    simpa only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] using (S p v).max'_mem (Finset.insert_nonempty ..)
  have high (p v) : U p v = 1 ∨ ∃ e, D.above v e ∧ D.h (Y p) e (D.x v) = U p v := by
    simpa only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] using (T p v).min'_mem (Finset.insert_nonempty ..)
  have lower (p v e) (he : D.below v e) : D.h (Y p) e (D.x v) ≤ L p v :=
    Finset.le_max' (S p v) _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩))
  have upper (p v e) (he : D.above v e) : U p v ≤ D.h (Y p) e (D.x v) :=
    Finset.min'_le (T p v) _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩))
  have l0 (p v) : 0 ≤ L p v := Finset.le_max' (S p v) _ (Finset.mem_insert_self ..)
  have u1 (p v) : U p v ≤ 1 := Finset.min'_le (T p v) _ (Finset.mem_insert_self ..)
  have maps (p v) : (L p v + U p v) / 2 ∈ I := by
    have l1 : L p v ≤ 1 := by
      rcases low p v with h | ⟨e, he, h⟩
      · exact h.le.trans zero_le_one
      rw [← h]
      simpa [Sweep.h] using D.hmono he.1 (y := Y p) (z := fun _ => 1)
        (fun i => (p i).property.2)
    have u0 : 0 ≤ U p v := by
      rcases high p v with h | ⟨e, he, h⟩
      · exact zero_le_one.trans h.ge
      rw [← h]
      simpa [Sweep.h] using D.hmono he.1 (y := fun _ => 0) (z := Y p)
        (fun i => (p i).property.1)
    exact ⟨by linarith [l0 p v], by linarith [u1 p v]⟩
  let F : (V → ↥I) →o (V → ↥I) := {
    toFun := fun p v => ⟨_, maps p v⟩
    monotone' := by
      intro p q hp v
      have hy : Y p ≤ Y q := fun i => hp i
      have hl : L p v ≤ L q v := by
        rcases low p v with h | ⟨e, he, h⟩
        · exact h.le.trans (l0 q v)
        exact h.ge.trans ((D.hmono he.1 hy).trans (lower q v e he))
      have hu : U p v ≤ U q v := by
        rcases high q v with h | ⟨e, he, h⟩
        · exact (u1 p v).trans h.ge
        exact (upper p v e he).trans ((D.hmono he.1 hy).trans h.le)
      exact div_le_div_of_nonneg_right (add_le_add hl hu) (by norm_num : (0 : ℝ) ≤ 2)
  }
  let unitInterval : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  let p := OrderHom.lfp (α := V → ↥I) F
  refine ⟨Y p, L p, U p, ?_, lower p, upper p, low p, high p, fun v => (p v).property⟩
  intro v
  have h : (L p v + U p v) / 2 = Y p v :=
    congrArg Subtype.val (congrFun F.map_lfp v)
  linarith

omit [Finite E] in
private theorem endpoint {e f : E} {t : ℝ} (y : V → ℝ)
    (he : D.inside e t) (hf : D.inside f t) (hne : e ≠ f)
    (hbad : D.h y f t ≤ D.h y e t) :
    ∃ v, ((D.tip e v ∧ D.inside f (D.x v)) ∨ (D.tip f v ∧ D.inside e (D.x v))) ∧
      D.h y e t - D.h y f t ≤ D.h y e (D.x v) - D.h y f (D.x v) := by
  let u := if D.x (D.a e) < D.x (D.a f) then D.a f else D.a e
  let v := if D.x (D.b e) < D.x (D.b f) then D.b e else D.b f
  have hu : D.x u < t := by unfold u; split <;> grind [inside]
  have hv : t < D.x v := by unfold v; split <;> grind [inside]
  let P (w : V) := (D.tip e w ∧ D.inside f (D.x w)) ∨ (D.tip f w ∧ D.inside e (D.x w))
  have left : P u ∨ D.a e = D.a f := by
    have : D.x (D.a e) = D.x (D.a f) ↔ D.a e = D.a f := D.inj.eq_iff
    unfold P u tip inside
    split <;> grind [inside]
  have right : P v ∨ D.b e = D.b f := by
    have : D.x (D.b e) = D.x (D.b f) ↔ D.b e = D.b f := D.inj.eq_iff
    unfold P v tip inside
    split <;> grind [inside]
  let d (z : ℝ) := D.h y e z - D.h y f z
  have rel : (D.x v - t) * (d (D.x u) - d t) +
      (t - D.x u) * (d (D.x v) - d t) = 0 := by unfold d h; ring
  have hl : 0 < D.x v - t := sub_pos.mpr hv
  have hr : 0 < t - D.x u := sub_pos.mpr hu
  have dt : 0 ≤ d t := sub_nonneg.mpr hbad
  by_contra! hn
  have lu : d (D.x u) ≤ d t := by
    rcases left with h | h
    · exact (hn u h).le
    have hue : D.tip e u := Or.inl (by simp [u, h])
    have huf : D.tip f u := Or.inl (by simp [u, h])
    unfold d
    rw [D.atTip y hue, D.atTip y huf, sub_self]
    exact dt
  have rv : d (D.x v) ≤ d t := by
    rcases right with h | h
    · exact (hn v h).le
    have hve : D.tip e v := Or.inr (by simp [v, h])
    have hvf : D.tip f v := Or.inr (by simp [v, h])
    unfold d
    rw [D.atTip y hve, D.atTip y hvf, sub_self]
    exact dt
  have eq₁ : D.a e = D.a f := left.resolve_left fun h => by
    have hlt : d (D.x u) < d t := hn u h
    linarith only [rel, mul_neg_of_pos_of_neg hl (sub_neg.mpr hlt),
      mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr rv)]
  apply hne (D.simple e f eq₁ (right.resolve_left fun h => ?_))
  have hlt : d (D.x v) < d t := hn v h
  linarith only [rel, mul_neg_of_pos_of_neg hr (sub_neg.mpr hlt),
    mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr lu)]

variable [Finite V] {D} {y L U : V → ℝ}

omit [Finite E] in
private theorem interior (B : D.Balance y L U) (v : V) : 0 < y v ∧ y v < 1 := by
  let R (a b : V) := D.x a < D.x b
  have : IsTrans V R := ⟨fun _ _ _ => lt_trans⟩
  have : Std.Irrefl R := ⟨fun _ => lt_irrefl _⟩
  have wf : WellFounded (fun a b => D.x a < D.x b) :=
    Finite.wellFounded_of_trans_of_irrefl R
  induction v using wf.induction with
  | h v ih =>
    have strict (e) (he : D.inside e (D.x v)) :
        0 < D.h y e (D.x v) ∧ D.h y e (D.x v) < 1 := by
      have ha := ih (D.a e) he.1
      have hb := B.bounds (D.b e)
      have hp := sub_pos.mpr (D.span e)
      unfold Sweep.h
      rw [← mul_div_assoc, add_div' _ _ _ hp.ne', lt_div_iff₀ hp, div_lt_iff₀ hp]
      constructor
      · linarith only [mul_pos (sub_pos.mpr he.2) ha.1,
          mul_nonneg (sub_pos.mpr he.1).le hb.1]
      · linarith only [mul_pos (sub_pos.mpr he.2) (sub_pos.mpr ha.2),
          mul_nonneg (sub_pos.mpr he.1).le (sub_nonneg.mpr hb.2)]
    have hl : 0 ≤ L v ∧ L v < 1 := by
      rcases B.low v with h | ⟨e, he, h⟩
      · rw [h]; norm_num
      rw [← h]
      exact ⟨(strict e he.1).1.le, (strict e he.1).2⟩
    have hu : 0 < U v ∧ U v ≤ 1 := by
      rcases B.high v with h | ⟨e, he, h⟩
      · rw [h]; norm_num
      rw [← h]
      exact ⟨(strict e he.1).1, (strict e he.1).2.le⟩
    constructor <;> linarith [B.mid v]

omit [Finite E] [Finite V] in
private theorem less {e f : E} {v : V} (h : D.below v e) (ht : D.tip f v) :
    D.r e < D.r f := by
  obtain ⟨hi, g, hg, hr⟩ := h
  have ne : D.r f ≠ D.r e := D.distinct.ne (by
    rintro rfl
    exact D.tip_ne ht hi)
  have := D.consistent f e g v ht hg hi.1 hi.2
  omega

private theorem separated (B : D.Balance y L U) (v : V) : L v < U v := by
  classical
  let edgeType := Fintype.ofFinite E
  let bad (q : E × E) := D.r q.1 < D.r q.2 ∧ ∃ t, D.inside q.1 t ∧ D.inside q.2 t ∧
    D.h y q.2 t ≤ D.h y q.1 t
  let A := Finset.univ.filter bad
  have blow (w) (hw : y w ≤ L w) :
      ∃ e, D.below w e ∧ D.h y e (D.x w) = L w :=
    (B.low w).resolve_left (by linarith [(interior B w).1])
  have bhigh (w) (hw : U w ≤ y w) :
      ∃ e, D.above w e ∧ D.h y e (D.x w) = U w :=
    (B.high w).resolve_left (by linarith [(interior B w).2])
  by_contra! hn
  have ha : A.Nonempty := by
    obtain ⟨e, he, h⟩ := blow v (by linarith [B.mid v])
    obtain ⟨f, hf, h'⟩ := bhigh v (by linarith [B.mid v])
    obtain ⟨g, hg, hg'⟩ := hf.2
    exact ⟨(e, f), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (less he hg).trans hg', D.x v, he.1, hf.1, by dsimp; linarith⟩⟩
  obtain ⟨⟨e, f⟩, hm, mx⟩ := A.exists_max_image (fun q => D.r q.2 - D.r q.1) ha
  obtain ⟨hr, t, he, hf, ht⟩ := (Finset.mem_filter.mp hm).2
  dsimp only at hr he hf ht mx
  have larger (i j : E) (hij : D.r i < D.r j) (w : V)
      (hi : D.inside i (D.x w)) (hj : D.inside j (D.x w))
      (hh : D.h y j (D.x w) ≤ D.h y i (D.x w)) :
      D.r j - D.r i ≤ D.r f - D.r e :=
    mx (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, D.x w, hi, hj, hh⟩)
  obtain ⟨w, hw, hd⟩ := D.endpoint y he hf (fun eq => hr.ne (congrArg D.r eq)) ht
  rcases hw with ⟨hw, hi⟩ | ⟨hw, hi⟩
  · rw [D.atTip y hw] at hd
    have hu := B.upper w f ⟨hi, e, hw, hr⟩
    obtain ⟨g, hg, eq⟩ := blow w (by linarith [B.mid w])
    have hg' := less hg hw
    have := larger g f (hg'.trans hr) w hg.1 hi (by linarith [B.mid w])
    omega
  · rw [D.atTip y hw] at hd
    have hl := B.lower w e ⟨hi, f, hw, hr⟩
    obtain ⟨g, hg, eq⟩ := bhigh w (by linarith [B.mid w])
    obtain ⟨k, hk, hk'⟩ := hg.2
    have hg' := (D.consistent k g f w hk hw hg.1.1 hg.1.2).mp hk'
    have := larger e g (hr.trans hg') w hi hg.1 (by linarith [B.mid w])
    omega

omit [Finite V] [Finite E] in
private theorem onEdge (p : ℝ × ℝ) (e : E) {a b : V}
    (hab : s(a, b) = s(D.a e, D.b e))
    (hp : p ∈ Segment (D.x a, y a) (D.x b, y b)) :
    p.2 = D.h y e p.1 ∧
      ((p ∈ ({(D.x a, y a), (D.x b, y b)} : Set (ℝ × ℝ)) ∧
        ∃ w, D.tip e w ∧ D.x w = p.1) ∨ D.inside e p.1) := by
  obtain ⟨t, ht, ht', hx, hy⟩ := hp
  dsimp only at hx hy
  obtain ⟨u, hu, hu', hx', hy'⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
      p.1 = D.x (D.a e) + u * (D.x (D.b e) - D.x (D.a e)) ∧
      p.2 = y (D.a e) + u * (y (D.b e) - y (D.a e)) := by
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨t, ht, ht', hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by linarith, by linarith⟩
  constructor
  · rw [h, hx', hy', add_sub_cancel_left, mul_assoc, mul_div_assoc',
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr (D.span e).ne')]
  have hp' : 0 < D.x (D.b e) - D.x (D.a e) := sub_pos.mpr (D.span e)
  rcases hu.eq_or_lt with hu | hu
  · left
    rw [← hu, zero_mul, add_zero] at hx' hy'
    refine ⟨?_, D.a e, Or.inl rfl, hx'.symm⟩
    rw [show p = (D.x (D.a e), y (D.a e)) from Prod.ext hx' hy']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rcases hu'.eq_or_lt with hu' | hu'
  · left
    rw [hu', one_mul, add_sub_cancel] at hx' hy'
    refine ⟨?_, D.b e, Or.inr rfl, hx'.symm⟩
    rw [show p = (D.x (D.b e), y (D.b e)) from Prod.ext hx' hy']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  exact Or.inr ⟨by linarith [mul_pos hu hp'], by linarith [mul_lt_mul_of_pos_right hu' hp']⟩

private theorem noMeet (B : D.Balance y L U) {e f : E} (hr : D.r e < D.r f)
    {t : ℝ} (he : D.inside e t)
    (hf : (∃ w, D.tip f w ∧ D.x w = t) ∨ D.inside f t)
    (eq : D.h y e t = D.h y f t) : False := by
  rcases hf with ⟨w, hw, rfl⟩ | hf
  · rw [D.atTip y hw] at eq
    linarith [B.lower w e ⟨he, f, hw, hr⟩, separated B w, B.mid w]
  obtain ⟨w, hw, hd⟩ := D.endpoint y he hf (fun h => hr.ne (congrArg D.r h)) eq.ge
  rcases hw with ⟨hw, hi⟩ | ⟨hw, hi⟩
  · rw [D.atTip y hw] at hd
    linarith [B.upper w f ⟨hi, e, hw, hr⟩, separated B w, B.mid w]
  · rw [D.atTip y hw] at hd
    linarith [B.lower w e ⟨hi, f, hw, hr⟩, separated B w, B.mid w]

private theorem planar (D : Sweep V E) (H : SimpleGraph V)
    (edges : ∀ a b, H.Adj a b → ∃ e, s(a, b) = s(D.a e, D.b e)) : H.IsPlanar := by
  obtain ⟨y, L, U, B⟩ := D.balance
  let P v := (D.x v, y v)
  have hinj : Function.Injective P := fun _ _ h => D.inj (congrArg Prod.fst h)
  refine Or.inr ⟨P, hinj, fun _ _ h => hinj.ne h.ne, ?_⟩
  have part (a b c d : V) (hab : H.Adj a b) (hcd : H.Adj c d)
      (hne : ({a,b} : Set V) ≠ {c,d}) (p : ℝ × ℝ)
      (hp : p ∈ Segment (P a) (P b)) (hq : p ∈ Segment (P c) (P d)) :
      p ∈ ({P a, P b} : Set _) := by
    obtain ⟨e, he⟩ := edges a b hab
    obtain ⟨f, hf⟩ := edges c d hcd
    have ne : D.r e ≠ D.r f := by
      intro h
      rw [D.distinct h, ← hf] at he
      apply hne
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      exact Set.pair_comm ..
    obtain ⟨h₁, h₂⟩ := onEdge (D := D) p e he (y := y) hp
    obtain ⟨h₃, h₄⟩ := onEdge (D := D) p f hf (y := y) hq
    rcases h₂ with h | hi
    · exact h.1
    exfalso
    rcases ne.lt_or_gt with h | h
    · exact noMeet B h hi (h₄.imp And.right id) (h₁.symm.trans h₃)
    rcases h₄ with ⟨_, w, hw, hw'⟩ | hj
    · rw [← hw'] at hi h₁ h₃
      rw [D.atTip y hw] at h₃
      linarith [B.upper w e ⟨hi, f, hw, h⟩, separated B w, B.mid w]
    exact noMeet B h hj (.inr hi) (h₃.symm.trans h₁)
  intro a b c d hab hcd hn p hp
  exact ⟨part a b c d hab hcd hn p hp.1 hp.2, part c d a b hcd hab hn.symm p hp.2 hp.1⟩

end Sweep

/-! ### Reading the two orders from a drawing -/

private theorem rankOf {α β : Type} [Fintype α] [LinearOrder β] (f : α → β)
    (hf : Function.Injective f) :
    ∃ r : α → ℕ, (∀ i, r i < Fintype.card α) ∧ Function.Injective r ∧
      ∀ i j, r i < r j ↔ f i < f j := by
  classical
  let A i := Finset.univ.filter fun j => f j < f i
  have lt {i j} (h : f i < f j) : (A i).card < (A j).card := by
    apply Finset.card_lt_card
    exact ⟨fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hx).2.trans h⟩, fun hs =>
      (lt_irrefl (f i)) (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, h⟩))).2⟩
  refine ⟨fun i => (A i).card, fun i => Finset.card_lt_card ?_, ?_, ?_⟩
  · exact ⟨Finset.subset_univ _, fun hs => lt_irrefl _ (Finset.mem_filter.mp
      (hs (Finset.mem_univ i))).2⟩
  · intro i j he
    exact hf (le_antisymm (le_of_not_gt fun h => (lt h).ne he.symm)
      (le_of_not_gt fun h => (lt h).ne he))
  · intro i j
    refine ⟨fun h => ?_, lt⟩
    rcases lt_trichotomy (f i) (f j) with hl | hl | hl
    · exact hl
    · exact (h.ne (congrArg (fun z => (A z).card) (hf hl))).elim
    · exact (lt_asymm h (lt hl)).elim

-- Remove the first edge to end. All its remaining neighbours in the interval graph
-- overlap just before that end, so the lower ones precede all the upper ones.
private theorem sortIntervals {E : Type} (b : E → ℝ) (R : E → E → Prop)
    (irr : ∀ e, ¬ R e e)
    (chain : ∀ i j k, R i j → R j k → b j ≤ b i → b j ≤ b k → R i k)
    (S : Finset E) :
    ∃ r : E → ℕ, Set.InjOn r S ∧ ∀ i ∈ S, ∀ j ∈ S, R i j → r i < r j := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨e, he, first⟩ := S.exists_min_image b hs
    obtain ⟨r, inj, ord⟩ := ih (S.erase e) (Finset.erase_ssubset he)
    let A := (S.erase e).filter fun i => R i e
    let m := A.sup fun i => r i + 1
    let q (i : E) := if i = e then 2 * m else 2 * r i + 1
    refine ⟨q, ?_, ?_⟩
    · intro i hi j hj eq
      change i ∈ S at hi
      change j ∈ S at hj
      unfold q at eq
      split at eq <;> split at eq
      · exact ‹i = e›.trans ‹j = e›.symm
      · omega
      · omega
      · exact inj (Finset.mem_erase.mpr ⟨‹i ≠ e›, hi⟩)
          (Finset.mem_erase.mpr ⟨‹j ≠ e›, hj⟩) (by omega)
    intro i hi j hj hij
    unfold q
    split
    · subst i
      rw [ite_eq_right (show j ≠ e by rintro rfl; exact irr _ hij)]
      have hm : m ≤ r j := by
        apply Finset.sup_le
        intro k hk
        obtain ⟨hk, hr⟩ := Finset.mem_filter.mp hk
        have hks := Finset.mem_of_mem_erase hk
        exact ord k hk j (Finset.mem_erase.mpr
          ⟨by rintro rfl; exact irr _ hij, hj⟩) (chain k e j hr hij (first k hks) (first j hj))
      omega
    · rename_i hi'
      split
      · subst j
        have hm : r i + 1 ≤ m := Finset.le_sup (f := fun k => r k + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi', hi⟩, hij⟩)
        omega
      · rename_i hj'
        have := ord i (Finset.mem_erase.mpr ⟨hi', hi⟩) j (Finset.mem_erase.mpr ⟨hj', hj⟩) hij
        omega

private theorem sweepRanks {V E : Type} [Fintype E] {H : SimpleGraph V}
    (D : FiveColor.Drawing H) (a b : E → V) (edge : ∀ i, H.Adj (a i) (b i))
    (span : ∀ i, D.x (a i) < D.x (b i)) :
    ∃ r : E → ℕ, (∀ i, r i < Fintype.card E) ∧ Function.Injective r ∧
      ∀ i j k v, (v = a i ∨ v = b i) → (v = a k ∨ v = b k) →
        D.x (a j) < D.x v → D.x v < D.x (b j) → (r i < r j ↔ r k < r j) := by
  classical
  let A i := D.x (a i)
  let B i := D.x (b i)
  let F i := D.height (a i) (b i)
  let R i j := A i < B j ∧ A j < B i ∧
    ∃ s, A i ≤ s ∧ s ≤ B i ∧ A j ≤ s ∧ s ≤ B j ∧ F i s < F j s
  have transport {i j} (h : R i j) {t : ℝ} (hi : A i < t ∧ t < B i)
      (hj : A j < t ∧ t < B j) : F i t < F j t := by
    obtain ⟨_, _, s, hs, hs', hu, hu', lt⟩ := h
    have ne : a i ≠ a j ∨ b i ≠ b j := by
      by_contra! eq
      simp [F, eq.1, eq.2] at lt
    have diff (z) (hz : s ≤ z ∧ z ≤ t ∨ t ≤ z ∧ z ≤ s) : F i z ≠ F j z := by
      by_cases eq : z = s
      · exact eq ▸ lt.ne
      have h₁ : A i < z := by grind
      have h₂ : z < B i := by grind
      intro he
      obtain ⟨w, hw, _, hw'⟩ := D.height_eq_imp_shared (edge i) (edge j) (span i) (span j)
        ne h₁.le h₂.le (show A j ≤ z by grind)
          (show z ≤ B j by grind) he
      rcases hw with rfl | rfl
      · exact h₁.ne hw'
      · exact h₂.ne hw'.symm
    rcases le_total s t with h | h
    · exact (D.height_lt_iff h (fun z p q => diff z (.inl ⟨p,q⟩))).mp lt
    exact (D.height_lt_iff h (fun z p q => diff z (.inr ⟨p,q⟩))).mpr lt
  have step (i j k) (h : R i j) (g : R j k) (h₁ : B j ≤ B i) (h₂ : B j ≤ B k) :
      R i k := by
    obtain ⟨t, ht, ht'⟩ := exists_between
      (max_lt (max_lt h.1 (span j)) g.2.1)
    rw [max_lt_iff, max_lt_iff] at ht
    obtain ⟨⟨i', j'⟩, k'⟩ := ht
    have ti := ht'.trans_le h₁
    have tk := ht'.trans_le h₂
    exact ⟨i'.trans tk, k'.trans ti, t, i'.le, ti.le, k'.le, tk.le,
      (transport h ⟨i', ti⟩ ⟨j', ht'⟩).trans (transport g ⟨j', ht'⟩ ⟨k', tk⟩)⟩
  obtain ⟨q, hq, hlt⟩ := sortIntervals B R
    (fun i ⟨_, _, _, _, _, _, _, h⟩ => lt_irrefl _ h) step Finset.univ
  obtain ⟨r, rb, ri, ro⟩ := rankOf q (fun _ _ => hq (Finset.mem_univ _) (Finset.mem_univ _))
  have ord {i j} (h : R i j) : r i < r j :=
    (ro i j).mpr (hlt _ (Finset.mem_univ _) _ (Finset.mem_univ _) h)
  have atVertex {i j v} (hv : v = a i ∨ v = b i) (l : A j < D.x v) (u : D.x v < B j) :
      r i < r j ↔ D.y v < F j (D.x v) := by
    have h₁ : A i ≤ D.x v ∧ D.x v ≤ B i ∧ F i (D.x v) = D.y v := by
      rcases hv with rfl | rfl
      · exact ⟨le_rfl, (span i).le, D.height_left ..⟩
      · exact ⟨(span i).le, le_rfl, D.height_right (edge i).ne⟩
    obtain ⟨ha, hb, eq⟩ := h₁
    rw [← eq]
    have hx := ha.trans_lt u
    have hy := l.trans_le hb
    refine ⟨fun hr => ?_, fun h => ord ⟨hx, hy, _, ha, hb, l.le, u.le, h⟩⟩
    rcases lt_trichotomy (F i (D.x v)) (F j (D.x v)) with h | h | h
    · exact h
    · have ne : a i ≠ a j ∨ b i ≠ b j := by
        rcases hv with rfl | rfl
        · exact Or.inl fun e => l.ne (congrArg D.x e.symm)
        · exact Or.inr fun e => u.ne (congrArg D.x e)
      obtain ⟨w, _, hw, hw'⟩ := D.height_eq_imp_shared (edge i) (edge j) (span i) (span j)
        ne ha hb l.le u.le h
      rcases hw with rfl | rfl
      · exact (l.ne hw').elim
      · exact (u.ne hw'.symm).elim
    exact (lt_asymm hr (ord ⟨hy, hx, _, l.le, u.le, ha, hb, h⟩)).elim
  exact ⟨r, rb, ri, fun _ _ _ _ h g l u => (atVertex h l u).trans (atVertex g l u).symm⟩

/-! ### The certificate -/

private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Edges := List (ℕ × ℕ)
private abbrev Cert := List Row × List ℕ × List ℕ

private def readAt {α : Type} [Inhabited α] (l : List α) (i : ℕ) := l.getD i default

private def every (n : ℕ) (P : ℕ → Prop) := ∀ i : Fin n, P i.val

open scoped Classical in
private noncomputable def count (n : ℕ) (P : ℕ → Prop) :=
  (Finset.univ.filter fun i : Fin n => P i.val).card

private def joins (es : Edges) (i j : ℕ) := i ≠ j ∧ ((i, j) ∈ es ∨ (j, i) ∈ es)

private def ends (e : Row) (v : ℕ) := v = e.1 ∨ v = e.2.1

private def orderOK (e f g : Row) (v : ℕ) :=
  ends g v → f.1 < v → v < f.2.1 → (e.2.2.1 < f.2.2.1 ↔ g.2.2.1 < f.2.2.1)

private def layout (n m : ℕ) (es : Edges) (t : ℕ → Row) (c : ℕ → ℕ) :=
  every m (fun v => c v < 2 ∧ count n (fun i => ends (t i) v) = 3) ∧
  every n (fun i => (t i).1 < (t i).2.1 ∧ (t i).2.1 < m ∧ c (t i).1 ≠ c (t i).2.1) ∧
  every n (fun i => every n fun j =>
    ((t i).2.2.1 = (t j).2.2.1 → i = j) ∧
    ((t i).1 = (t j).1 → (t i).2.1 = (t j).2.1 → i = j) ∧
    (joins es i j ↔ i ≠ j ∧ (ends (t j) (t i).1 ∨ ends (t j) (t i).2.1)) ∧
    every n (fun k => orderOK (t i) (t j) (t k) (t i).1 ∧
      orderOK (t i) (t j) (t k) (t i).2.1))

private def peel (n : ℕ) (es : Edges) (t : ℕ → Row) (ds : List ℕ) :=
  every n fun i => every n fun j => i ∉ ds → j ∉ ds → joins es i j →
    (t i).2.2.2 ≠ (t j).2.2.2 ∧
      every n fun k => k ∉ ds → joins es i k → (t j).2.2.2 < (t i).2.2.2 →
        (t k).2.2.2 < (t i).2.2.2 → j = k

private def valid (z : FeedbackVertexSetInstance × Cert) :=
  FeedbackVertexSet.WellFormed z.1 ∧ z.1.1 = z.2.1.length ∧ z.2.2.2.length ≤ z.1.2.2 ∧
    layout z.2.1.length z.2.2.1.length z.1.2.1 (readAt z.2.1) (readAt z.2.2.1) ∧
    peel z.2.1.length z.1.2.1 (readAt z.2.1) z.2.2.2

variable {n m K : ℕ} {es : Edges} {t : ℕ → Row} {c : ℕ → ℕ}

private theorem adj (i j : Fin n) :
    (Graph (n, es, K)).Adj i j ↔ joins es i j := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, joins, Fin.ext_iff]

open Classical in
private theorem incidences {H : SimpleGraph (Fin m)} (e : Fin n ≃ H.edgeSet)
    (v : Fin m) (P : ℕ → Prop) (hp : ∀ i : Fin n, P i.val ↔ v ∈ (e i).val)
    : count n P = H.degree v := by
  classical
  rw [count, ← H.card_incidenceFinset_eq_degree]
  apply Finset.card_bij (fun i _ => (e i).val)
  · intro i hi
    exact mem_incidenceFinset.mpr ⟨(e i).property, (hp i).mp (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact e.injective (Subtype.ext h)
  · intro d hd
    obtain ⟨hd, hv⟩ := mem_incidenceFinset.mp hd
    obtain ⟨i, hi⟩ := e.surjective ⟨d, hd⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp i).mpr (by rw [hi]; exact hv)⟩,
      congrArg Subtype.val hi⟩

private theorem shared {V : Type} {a b c d : V} :
    (∃ v ∈ s(a, b), v ∈ s(c, d)) ↔ (a = c ∨ a = d) ∨ (b = c ∨ b = d) := by
  simp only [Sym2.mem_iff]
  constructor
  · rintro ⟨v, rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨a, Or.inl rfl, h⟩
    · exact ⟨b, Or.inr rfl, h⟩

private theorem recover (h : layout n m es t c) :
    IsLineGraphOfPlanarCubicBipartite (Graph (n, es, K)) := by
  classical
  obtain ⟨vertices, rows, pairs⟩ := h
  let a (i : Fin n) : Fin m := ⟨(t i).1, (rows i).1.trans (rows i).2.1⟩
  let b (i : Fin n) : Fin m := ⟨(t i).2.1, (rows i).2.1⟩
  have span (i) : a i < b i := (rows i).1
  let d (i : Fin n) := s(a i, b i)
  let H := fromEdgeSet (Set.range d)
  have cover (x y : Fin m) (hxy : H.Adj x y) : ∃ i, s(x, y) = d i := by
    obtain ⟨i, hi⟩ := ((fromEdgeSet_adj _).mp hxy).1
    exact ⟨i, hi.symm⟩
  have unique (i j) (ha : a i = a j) (hb : b i = b j) : i = j :=
    Fin.ext ((pairs i j).2.1 (congrArg Fin.val ha) (congrArg Fin.val hb))
  let e (i : Fin n) : H.edgeSet := ⟨d i, (fromEdgeSet_adj _).mpr ⟨⟨i, rfl⟩, (span i).ne⟩⟩
  have bij : Function.Bijective e := by
    constructor
    · intro i j h
      have eq : s(a i, b i) = s(a j, b j) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp eq with hh | ⟨h₁, h₂⟩
      · exact unique i j hh.1 hh.2
      exact (lt_asymm (span j) (by rw [← h₁, ← h₂]; exact span i)).elim
    · rintro ⟨⟨x, y⟩, hxy⟩
      obtain ⟨i, hi⟩ := cover x y hxy
      exact ⟨i, Subtype.ext hi.symm⟩
  let D : Sweep (Fin m) (Fin n) := {
    x := fun v => v.val
    inj := fun _ _ h => Fin.ext (Nat.cast_injective h)
    a := a
    b := b
    span := fun i => Nat.cast_lt.mpr (span i)
    simple := unique
    r := fun i => (t i).2.2.1
    distinct := fun i j h => Fin.ext ((pairs i j).1 h)
    consistent := by
      intro i j k v hi hk hl hu
      have hkv : ends (t k) v := hk.imp (congrArg Fin.val) (congrArg Fin.val)
      have h := (pairs i j).2.2.2 k
      rcases hi with rfl | rfl
      · exact h.1 hkv (Nat.cast_lt.mp hl) (Nat.cast_lt.mp hu)
      · exact h.2 hkv (Nat.cast_lt.mp hl) (Nat.cast_lt.mp hu)
  }
  refine ⟨m, H, D.planar H cover, ?_, ?_, ?_⟩
  · let col (v : Fin m) : Fin 2 := ⟨c v, (vertices v).1⟩
    refine ⟨Coloring.mk col ?_⟩
    intro x y hxy h
    obtain ⟨i, hi⟩ := cover x y hxy
    rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (rows i).2.2 (congrArg Fin.val h)
    · exact (rows i).2.2 (congrArg Fin.val h.symm)
  · intro v
    rw [← (vertices v).2]
    symm
    refine incidences (H := H) (Equiv.ofBijective e bij) v _ ?_
    intro i
    change ends (t i) v ↔ v ∈ s(a i, b i)
    simp [ends, Sym2.mem_iff, a, b, Fin.ext_iff]
  · refine ⟨{ toEquiv := Equiv.ofBijective e bij, map_rel_iff' := ?_ }⟩
    intro i j
    change H.lineGraph.Adj (e i) (e j) ↔ (Graph (n, es, K)).Adj i j
    rw [lineGraph_adj_iff_exists, adj, (pairs i j).2.2.1]
    change (e i ≠ e j ∧ ∃ v ∈ s(a i, b i), v ∈ s(a j, b j)) ↔ _
    rw [shared]
    simp only [ne_eq, bij.1.eq_iff, ends, Fin.ext_iff, a, b]

private theorem forest {ds : List ℕ} (hp : peel n es t ds) (hd : ds.length ≤ K) :
    FeedbackVertexSetFeasible (n, es, K) := by
  let S := Finset.univ.filter fun i : Fin n => i.val ∈ ds
  have hcard : S.card ≤ ds.toFinset.card := by
    apply Finset.card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    exact fun _ hi => List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
  refine ⟨S, hcard.trans ((List.toFinset_card_le _).trans hd), ?_⟩
  let V := ↥(↑Sᶜ : Set (Fin n))
  have stay (i : V) : i.val.val ∉ ds := by simpa [S] using i.property
  let d (i : V) := (t i.val).2.2.2
  intro v p cycle
  obtain ⟨u, hu, hmax⟩ := p.support.toFinset.exists_max_image d
    ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  let q := p.rotate u (List.mem_toFinset.mp hu)
  have hq : q.IsCycle := cycle.rotate _
  have below (w : V) (hw : w ∈ q.support) (h : (Graph (n, es, K)).Adj u.val w.val) :
      d w < d u := by
    have le := hmax w (List.mem_toFinset.mpr ((p.mem_support_rotate_iff u _).mp hw))
    exact lt_of_le_of_ne le (hp u.val w.val (stay u) (stay w) ((adj _ _).mp h)).1.symm
  have h₁ : (Graph (n, es, K)).Adj u.val q.snd.val := q.adj_snd hq.not_nil
  have h₂ : (Graph (n, es, K)).Adj u.val q.penultimate.val := (q.adj_penultimate hq.not_nil).symm
  exact hq.snd_ne_penultimate (Subtype.ext (Fin.ext
    ((hp u.val q.snd.val (stay u) (stay _) ((adj _ _).mp h₁)).2 q.penultimate.val
      (stay _) ((adj _ _).mp h₂) (below _ (q.getVert_mem_support _) h₁)
        (below _ (q.getVert_mem_support _) h₂))))

private theorem sound {i : FeedbackVertexSetInstance} {w : Cert} (h : valid (i, w)) :
    WellFormed i ∧ FeedbackVertexSetFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨R, C, ds⟩ := w
  obtain ⟨hw, hn, hd, hl, hp⟩ := h
  change n = R.length at hn
  subst n
  exact ⟨⟨hw, recover hl⟩, forest hp hd⟩

/-! ### Constructing a certificate -/

private theorem tab {α : Type} [Inhabited α] (f : Fin n → α) (i : Fin n) :
    readAt (List.ofFn f) i = f i := by
  rw [readAt, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem draw {H : SimpleGraph (Fin m)} (hp : H.IsPlanar) :
    Nonempty (FiveColor.Drawing H) := by
  cases isEmpty_or_nonempty (Fin m) with
  | inl h =>
    exact ⟨⟨fun _ => (0, 0), fun i => isEmptyElim i, fun {i} => isEmptyElim i⟩⟩
  | inr h => exact FiveColor.drawing_of_planar hp

private theorem makeRows (hg : IsLineGraphOfPlanarCubicBipartite (Graph (n, es, K)))
    (d : Fin n → ℕ) :
    ∃ (R : List Row) (C : List ℕ), R.length = n ∧
      layout n C.length es (readAt R) (readAt C) ∧
      ∀ i : Fin n, (readAt R i).2.2.1 < n ∧ (readAt R i).2.2.2 = d i := by
  classical
  obtain ⟨m, H, hp, ⟨color⟩, reg, ⟨iso⟩⟩ := hg
  obtain ⟨D⟩ := draw hp
  obtain ⟨x, xb, xi, xo⟩ := rankOf D.x D.xinj
  simp only [Fintype.card_fin] at xb
  let u : Fin m ≃ Fin m := Equiv.ofBijective (fun v => ⟨x v, xb v⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => xi (congrArg Fin.val h), rfl⟩)
  have orient (i : Fin n) : ∃ a b, (iso i).val = s(a, b) ∧ D.x a < D.x b := by
    obtain ⟨⟨v, w⟩, h⟩ := iso i
    have ne : D.x v ≠ D.x w := D.xinj.ne (show H.Adj v w from h).ne
    rcases ne.lt_or_gt with h' | h'
    · exact ⟨v, w, rfl, h'⟩
    · exact ⟨w, v, Sym2.eq_swap, h'⟩
  choose a b edge span using orient
  have ha (i) : H.Adj (a i) (b i) := by
    rw [← mem_edgeSet, ← edge i]
    exact (iso i).property
  obtain ⟨r, rb, ri, ro⟩ := sweepRanks D a b ha span
  simp only [Fintype.card_fin] at rb
  let R := List.ofFn fun i => (x (a i), x (b i), r i, d i)
  let C := List.ofFn fun v => (color (u.symm v)).val
  have row (i : Fin n) : readAt R i = (x (a i), x (b i), r i, d i) := tab _ _
  have col (v) : readAt C (x v) = (color v).val := by
    change readAt C (u v).val = _
    unfold C
    rw [tab, Equiv.symm_apply_apply]
  have endAt (i : Fin n) (v) : ends (readAt R i) (x v) ↔ v = a i ∨ v = b i := by
    simp only [ends, row, xi.eq_iff]
  refine ⟨R, C, List.length_ofFn, ?_, fun i => by rw [row]; exact ⟨rb i, rfl⟩⟩
  rw [show C.length = m from List.length_ofFn]
  refine ⟨?_, ?_, ?_⟩
  · intro w
    obtain ⟨v, rfl⟩ := u.surjective w
    change readAt C (x v) < 2 ∧ count n (fun i => ends (readAt R i) (x v)) = 3
    rw [col, ← reg v]
    refine ⟨(color v).isLt, incidences (H := H) iso.toEquiv v _ ?_⟩
    intro i
    change _ ↔ v ∈ (iso i).val
    rw [edge, Sym2.mem_iff, endAt]
  · intro i
    rw [row]
    exact ⟨(xo _ _).mpr (span i), xb _, by
      dsimp only
      rw [col, col]
      exact fun h => color.valid (ha i) (Fin.ext h)⟩
  intro i j
  have ok (k : Fin n) (v) (hv : v = a i ∨ v = b i) :
      orderOK (readAt R i) (readAt R j) (readAt R k) (x v) := by
    unfold orderOK
    rw [endAt, row, row, row]
    exact fun hk hl hu => ro i j k v hv hk ((xo _ _).mp hl) ((xo _ _).mp hu)
  refine ⟨?_, ?_, ?_, fun k => ?_⟩
  · rw [row, row]
    exact fun h => congrArg Fin.val (ri h)
  · rw [row, row]
    intro h g
    apply congrArg Fin.val
    apply iso.injective
    apply Subtype.ext
    rw [edge, edge, xi h, xi g]
  · rw [← adj (K := K) i j, ← iso.map_adj_iff, lineGraph_adj_iff_exists, edge, edge, shared]
    simp only [ne_eq, iso.injective.eq_iff, ends, row, xi.eq_iff, Fin.val_inj]
  · have h := And.intro (ok k (a i) (.inl rfl)) (ok k (b i) (.inr rfl))
    rw [row] at h ⊢
    exact h

-- Every root vertex occurs in a row, and every row meets a distinct row.
-- Thus both orders are short even when the input vertex count is in binary.
private theorem ordersBound (h : layout n m es t c) :
    m ≤ 2 * n ∧ n ≤ 2 * es.length := by
  classical
  have many (v : Fin m) :
      1 < (Finset.univ.filter fun i : Fin n => ends (t i) v).card := by
    change 1 < count n (fun i => ends (t i) v)
    rw [(h.1 v).2]
    decide
  constructor
  · let A := Finset.univ.image (fun i : Fin n => (t i).1)
    let B := Finset.univ.image (fun i : Fin n => (t i).2.1)
    have le : (Finset.univ : Finset (Fin m)).card ≤ (A ∪ B).card := by
      apply Finset.card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
      intro v _
      obtain ⟨i, hi, _⟩ := Finset.one_lt_card.mp (many v)
      apply Finset.mem_union.mpr
      rcases (Finset.mem_filter.mp hi).2 with he | he
      · exact .inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩)
      · exact .inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩)
    have b := le.trans ((Finset.card_union_le A B).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    simpa [two_mul] using b
  · let L := es.map Prod.fst ++ es.map Prod.snd
    have le : (Finset.univ : Finset (Fin n)).card ≤ L.toFinset.card := by
      apply Finset.card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
      intro i _
      have hi := h.2.1 i
      let v : Fin m := ⟨(t i).1, hi.1.trans hi.2.1⟩
      obtain ⟨j, hj, ne⟩ := Finset.exists_mem_ne (many v) i
      have hh := (h.2.2 i j).2.2.1.mpr ⟨fun e => ne (Fin.ext e.symm),
        .inl (Finset.mem_filter.mp hj).2⟩
      apply List.mem_toFinset.mpr
      apply List.mem_append.mpr
      rcases hh.2 with e | e
      · exact .inl (List.mem_map.mpr ⟨_, e, rfl⟩)
      · exact .inr (List.mem_map.mpr ⟨_, e, rfl⟩)
    simpa [L, two_mul] using le.trans (List.toFinset_card_le L)

private theorem depths (h : FeedbackVertexSetFeasible (n, es, K)) :
    ∃ (ds : List ℕ) (d : Fin n → ℕ), ds.length ≤ K ∧ ds.length ≤ n ∧
      (∀ v ∈ ds, v < n) ∧ (∀ i, d i < n) ∧
      ∀ t : ℕ → Row, (∀ i : Fin n, (t i).2.2.2 = d i) → peel n es t ds := by
  classical
  obtain ⟨S, hs, hf⟩ := h
  let V := ↥(↑Sᶜ : Set (Fin n))
  obtain ⟨f, bound, diff, uniq⟩ := forest_depth hf
  let ds := S.toList.map Fin.val
  have mem (i : Fin n) : i.val ∈ ds ↔ i ∈ S := by simp [ds, Fin.val_inj]
  let d (i : Fin n) := if h : i ∈ (↑Sᶜ : Set (Fin n)) then f ⟨i, h⟩ else 0
  have get (i : Fin n) (hi : i.val ∉ ds) : i ∈ (↑Sᶜ : Set (Fin n)) :=
    Finset.mem_compl.mpr (mt (mem i).mpr hi)
  have len : ds.length = S.card := by simp [ds]
  refine ⟨ds, d, len.le.trans hs, len.le.trans ?_, ?_, ?_, ?_⟩
  · simpa using Finset.card_le_univ S
  · intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact i.isLt
  · intro i
    unfold d
    split
    · rename_i hi
      have le : Fintype.card V ≤ n := by
        simpa using Fintype.card_le_of_injective (fun v : V => v.val) Subtype.val_injective
      exact (bound ⟨i, hi⟩).trans_le le
    · exact Nat.zero_lt_of_lt i.isLt
  intro t ht i j hi hj hij
  have eq (v : Fin n) (hv : v.val ∉ ds) : (t v).2.2.2 = f ⟨v, get v hv⟩ := by
    simp only [ht, d, dite_eq_left (get v hv)]
  rw [eq i hi, eq j hj]
  have e := (adj (K := K) i j).mpr hij
  refine ⟨diff _ _ e, ?_⟩
  intro k hk hik
  rw [eq k hk]
  intro h₁ h₂
  exact congrArg (fun v : V => v.val.val)
    (uniq ⟨i, get i hi⟩ ⟨j, get j hj⟩ ⟨k, get k hk⟩ e ((adj _ _).mpr hik) h₁ h₂)

private theorem readMem {α : Type} [Inhabited α] {L : List α} {a : α} (h : a ∈ L) :
    ∃ i : Fin L.length, readAt L i = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i, hi⟩, List.getD_eq_getElem _ _ hi⟩

private theorem rowsSize (R : List Row) (b : ℕ)
    (h : ∀ a ∈ R, a.1 < b ∧ a.2.1 < b ∧ a.2.2.1 < b ∧ a.2.2.2 < b) :
    (bitEncode R).length ≤ R.length * (14 * b + 7) := by
  have sz (v : ℕ) (h : v < b) : v.size ≤ b :=
    Nat.size_le.mpr (h.trans Nat.lt_two_pow_self)
  induction R with
  | nil => simp [PolyRaw.encode_nil]
  | cons a R ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h a (by simp)
    have le := ih fun v hv => h v (by simp [hv])
    simp only [PolyRaw.encode_cons, PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, List.length_cons, Nat.add_mul]
    have := sz _ h₁
    have := sz _ h₂
    have := sz _ h₃
    have := sz _ h₄
    omega

private theorem complete {x : List Bool} {i : FeedbackVertexSetInstance}
    (hx : bitDecode x = some i) (h : WellFormed i ∧ FeedbackVertexSetFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 1024 * (x.length + 1) ^ 2 ∧ valid (i, w) := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨⟨hw, hg⟩, hf⟩ := h
  obtain ⟨ds, d, dk, dn, dsb, db, pe⟩ := depths hf
  obtain ⟨R, C, len, hl, hr⟩ := makeRows hg d
  subst n
  refine ⟨(R, C, ds), ?_, hw, rfl, dk, hl, pe _ (fun i => (hr i).2)⟩
  obtain ⟨cm, rn⟩ := ordersBound hl
  have ex := decoded_middle_list_length_le hx
  let b := 4 * (x.length + 1)
  have rb : R.length ≤ b := by unfold b; omega
  have cb : C.length ≤ b := by unfold b; omega
  have ls := bounded_nat_list_encode_length_le ds b (dn.trans rb)
    (fun v hv => (dsb v hv).trans_le rb)
  have lc := bounded_nat_list_encode_length_le C b cb fun v hv => by
    obtain ⟨i, rfl⟩ := readMem hv
    exact (hl.1 i).1.trans_le (by unfold b; omega)
  have lr := (rowsSize R b fun v hv => by
    obtain ⟨i, rfl⟩ := readMem hv
    have h := hl.2.1 i
    exact ⟨(h.1.trans h.2.1).trans_le cb, h.2.1.trans_le cb, (hr i).1.trans_le rb,
      (hr i).2 ▸ (db i).trans_le rb⟩).trans (Nat.mul_le_mul_right _ rb)
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
  unfold b at ls lc lr
  nlinarith

/-! ### Polynomial-time tests on decoded data -/

section Tests

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

open Classical in
private noncomputable def truth (p : Prop) : Bool := decide p

@[simp] private theorem truth_iff {p : Prop} : truth p = true ↔ p := by
  simp [truth]

private def Checks (P : α → Prop) := PolyRaw (fun a => truth (P a))

variable {P Q : α → Prop} {f g : α → ℕ} {l : α → List β}

private theorem checksOf {b : α → Bool} (hb : PolyRaw b) (h : ∀ a, b a = true ↔ P a) :
    Checks P := by
  apply hb.congr
  intro a
  exact Bool.eq_iff_iff.mpr ((h a).trans truth_iff.symm)

private theorem ckAnd (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ∧ Q a) :=
  checksOf (PolyRaw.boolOp Bool.and hp hq) fun _ => by simp

private theorem ckOr (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ∨ Q a) :=
  checksOf (PolyRaw.boolOp Bool.or hp hq) fun _ => by simp

private theorem ckNot (hp : Checks P) : Checks (fun a => ¬ P a) :=
  checksOf (PolyRaw.ite hp (PolyRaw.const false) (PolyRaw.const true)) fun a => by
    by_cases h : P a <;> simp [truth, h]

private theorem ckImp (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using ckOr (ckNot hp) hq

private theorem ckIff (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ↔ Q a) := by
  simp only [iff_iff_implies_and_implies]
  exact ckAnd (ckImp hp hq) (ckImp hq hp)

private theorem ckEq (hf : PolyRaw f) (hg : PolyRaw g) : Checks (fun a => f a = g a) :=
  checksOf ((hf.pair hg).comp PolyRaw.natEq) fun _ => by simp

private theorem ckLt (hf : PolyRaw f) (hg : PolyRaw g) : Checks (fun a => f a < g a) :=
  checksOf ((hf.pair hg).comp PolyRaw.natLt) fun _ => by simp

private theorem select {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Checks (fun z : α × β => p z.1 z.2)) :
    PolyRaw (fun a => (l a).filter fun i => truth (p a i)) := by
  let step (a : α) (i : β) := if truth (p a i) then [i] else []
  refine (hl.listFlatMap (f := step)
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr ?_
  intro a
  induction l a with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, List.filter_cons, ih]
    by_cases h : p a v <;> simp [step, h]

private theorem ckAll {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Checks (fun z : α × β => p z.1 z.2)) :
    Checks (fun a => ∀ v ∈ l a, p a v) := by
  have bad := select (p := fun a i => ¬p a i) hl (ckNot hp)
  apply checksOf (((bad.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq)
  intro a
  simp [List.filter_eq_nil_iff]

private theorem ckEvery {p : α → ℕ → Prop} (hl : PolyRaw l)
    (hp : Checks (fun z : α × ℕ => p z.1 z.2)) :
    Checks (fun a => every (l a).length (p a)) := by
  simpa only [List.mem_range, every, Fin.forall_iff] using
    ckAll (p := p) (hl.comp PolyRaw.rangeLength) hp

private theorem rawCount {p : α → ℕ → Prop} (hl : PolyRaw l)
    (hp : Checks (fun z : α × ℕ => p z.1 z.2)) :
    PolyRaw (fun a => count (l a).length (p a)) := by
  classical
  refine ((select (p := p) (hl.comp PolyRaw.rangeLength) hp).comp PolyRaw.length).congr ?_
  intro a
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range, count]
  symm
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
      truth_iff.mpr (Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    obtain ⟨lt, h⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨i, Finset.mem_range.mp lt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, truth_iff.mp h⟩, rfl⟩

-- Take a singleton slice, append a fallback, and read the first frame.
private theorem rawRead [Inhabited β] (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw (fun a => readAt (l a) (f a)) := by
  have head : PolyRaw (fun xs : List β => xs.headD default) := by
    refine ⟨_, (StreamScan.polyAppend polyId
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
        (bitEncode [(default : β)]))).comp polyFirstFrame, ?_⟩
    intro xs
    simp only [Function.comp_apply, ← PolyRaw.encode_append]
    cases xs <;> simp [PolyRaw.encode_cons, firstFrame_delimit]
  refine (((hl.pair hf).comp PolyRaw.dropTakeOne).comp head).congr ?_
  intro a
  by_cases h : f a < (l a).length
  · rw [List.drop_eq_getElem_cons h, readAt, List.getD_eq_getElem _ _ h]
    rfl
  · simp [List.drop_eq_nil_of_le (le_of_not_gt h), readAt, h]

private theorem ckMem {l : α → List ℕ} (hf : PolyRaw f) (hl : PolyRaw l) :
    Checks (fun a => f a ∈ l a) := by
  have h := ckAll (p := fun a i => ¬ f a = i) hl
    (ckNot (ckEq (PolyRaw.fst.comp hf) PolyRaw.snd))
  simpa using ckNot h

private theorem ckEdge {es : α → Edges} (hf : PolyRaw f) (hg : PolyRaw g) (he : PolyRaw es) :
    Checks (fun a => (f a, g a) ∈ es a) := by
  have h := ckAll (p := fun a e => ¬ (f a = e.1 ∧ g a = e.2)) he
    (ckNot (ckAnd (ckEq (PolyRaw.fst.comp hf) (PolyRaw.snd.comp PolyRaw.fst))
      (ckEq (PolyRaw.fst.comp hg) (PolyRaw.snd.comp PolyRaw.snd))))
  simpa [← Prod.ext_iff] using ckNot h

private theorem ckJoins {es : α → Edges} (he : PolyRaw es) (hf : PolyRaw f) (hg : PolyRaw g) :
    Checks (fun a => joins (es a) (f a) (g a)) :=
  ckAnd (ckNot (ckEq hf hg)) (ckOr (ckEdge hf hg he) (ckEdge hg hf he))

private theorem ckEnds {r : α → Row} (hr : PolyRaw r) (hf : PolyRaw f) :
    Checks (fun a => ends (r a) (f a)) :=
  ckOr (ckEq hf (hr.comp PolyRaw.fst)) (ckEq hf ((hr.comp PolyRaw.snd).comp PolyRaw.fst))

open PolyRaw in
private theorem ckOrder {r s t : α → Row} (hr : PolyRaw r) (hs : PolyRaw s)
    (ht : PolyRaw t) (hf : PolyRaw f) :
    Checks (fun a => orderOK (r a) (s a) (t a) (f a)) := by
  have rank {u : α → Row} (h : PolyRaw u) := ((h.comp snd).comp snd).comp fst
  exact ckImp (ckEnds ht hf) (ckImp (ckLt (hs.comp fst) hf)
    (ckImp (ckLt hf ((hs.comp snd).comp fst))
      (ckIff (ckLt (rank hr) (rank hs)) (ckLt (rank ht) (rank hs)))))

open PolyRaw in
private theorem ckNodup {es : α → Edges} (he : PolyRaw es) :
    Checks (fun a => (es a).Nodup) := by
  have eq (L : Edges) : L.Nodup ↔ every L.length (fun i => every L.length fun j =>
      (readAt L i).1 = (readAt L j).1 → (readAt L i).2 = (readAt L j).2 → i = j) := by
    have e (i : Fin L.length) : readAt L i = L.get i := List.getD_eq_getElem _ _ i.isLt
    rw [List.nodup_iff_injective_get]
    constructor
    · intro h i j
      rw [e, e]
      exact fun h₁ h₂ => congrArg Fin.val (h (Prod.ext h₁ h₂))
    · intro h i j hij
      apply Fin.ext
      have hh := h i j
      rw [e, e, hij] at hh
      exact hh rfl rfl
  simp only [eq]
  apply ckEvery he
  apply ckEvery (fst.comp he)
  have L : PolyRaw (fun z : (α × ℕ) × ℕ => es z.1.1) := fst.comp (fst.comp he)
  have i := rawRead L (fst.comp snd)
  have j := rawRead L snd
  exact ckImp (ckEq (i.comp fst) (j.comp fst)) (ckImp (ckEq (i.comp snd) (j.comp snd))
    (ckEq (fst.comp snd) snd))

open PolyRaw in
private theorem ckFormed {u : α → FeedbackVertexSetInstance} (hu : PolyRaw u) :
    Checks (fun a => FeedbackVertexSet.WellFormed (u a)) := by
  have E := (hu.comp snd).comp fst
  unfold FeedbackVertexSet.WellFormed
  refine ckAnd (ckNodup E) ?_
  apply ckAll E
  have X : PolyRaw (fun z : α × (ℕ × ℕ) => z.2.1) := snd.comp fst
  have Y : PolyRaw (fun z : α × (ℕ × ℕ) => z.2.2) := snd.comp snd
  have N : PolyRaw (fun z : α × (ℕ × ℕ) => (u z.1).1) := fst.comp (hu.comp fst)
  exact ckAnd (ckLt X N) (ckAnd (ckLt Y N) (ckAnd (ckNot (ckEq X Y))
    (ckNot (ckEdge Y X (fst.comp E)))))

open PolyRaw in
private theorem ckLayout {R : α → List Row} {C : α → List ℕ} {es : α → Edges}
    (hr : PolyRaw R) (hc : PolyRaw C) (he : PolyRaw es) :
    Checks (fun a => layout (R a).length (C a).length (es a) (readAt (R a)) (readAt (C a))) := by
  have row : PolyRaw (fun z : α × ℕ => readAt (R z.1) z.2) := rawRead (fst.comp hr) snd
  unfold layout
  refine ckAnd ?_ (ckAnd ?_ ?_)
  · apply ckEvery hc
    refine ckAnd (ckLt (rawRead (fst.comp hc) snd) (const 2)) (ckEq ?_ (const 3))
    apply rawCount (fst.comp hr)
    exact ckEnds (rawRead (fst.comp (fst.comp hr)) snd) (fst.comp snd)
  · apply ckEvery hr
    have A := row.comp fst
    have B := (row.comp snd).comp fst
    exact ckAnd (ckLt A B) (ckAnd (ckLt B (fst.comp (hc.comp PolyRaw.length)))
      (ckNot (ckEq (rawRead (fst.comp hc) A) (rawRead (fst.comp hc) B))))
  apply ckEvery hr
  apply ckEvery (fst.comp hr)
  have L : PolyRaw (fun z : (α × ℕ) × ℕ => R z.1.1) := fst.comp (fst.comp hr)
  have i := rawRead L (fst.comp snd)
  have j := rawRead L snd
  have ij : Checks (fun z : (α × ℕ) × ℕ => z.1.2 = z.2) := ckEq (fst.comp snd) snd
  refine ckAnd (ckImp (ckEq (((i.comp snd).comp snd).comp fst)
    (((j.comp snd).comp snd).comp fst)) ij) ?_
  refine ckAnd (ckImp (ckEq (i.comp fst) (j.comp fst))
    (ckImp (ckEq ((i.comp snd).comp fst) ((j.comp snd).comp fst)) ij)) ?_
  refine ckAnd (ckIff (ckJoins (fst.comp (fst.comp he)) (fst.comp snd) snd)
    (ckAnd (ckNot ij) (ckOr (ckEnds j (i.comp fst)) (ckEnds j ((i.comp snd).comp fst))))) ?_
  apply ckEvery L
  have k : PolyRaw (fun z : ((α × ℕ) × ℕ) × ℕ => readAt (R z.1.1.1) z.2) :=
    rawRead (fst.comp L) snd
  exact ckAnd (ckOrder (fst.comp i) (fst.comp j) k (fst.comp (i.comp fst)))
    (ckOrder (fst.comp i) (fst.comp j) k (fst.comp ((i.comp snd).comp fst)))

end Tests

open PolyRaw in
private theorem ckPeel {α : Type} [BitstringEncoding α]
    {R : α → List Row} {es : α → Edges} {ds : α → List ℕ}
    (hr : PolyRaw R) (he : PolyRaw es) (hd : PolyRaw ds) :
    Checks (fun a => peel (R a).length (es a) (readAt (R a)) (ds a)) := by
  unfold peel
  apply ckEvery hr
  apply ckEvery (fst.comp hr)
  have L : PolyRaw (fun z : (α × ℕ) × ℕ => R z.1.1) := fst.comp (fst.comp hr)
  have E : PolyRaw (fun z : (α × ℕ) × ℕ => es z.1.1) := fst.comp (fst.comp he)
  have D : PolyRaw (fun z : (α × ℕ) × ℕ => ds z.1.1) := fst.comp (fst.comp hd)
  have i : PolyRaw (fun z : (α × ℕ) × ℕ => z.1.2) := fst.comp snd
  have j : PolyRaw (fun z : (α × ℕ) × ℕ => z.2) := snd
  have di := (((rawRead L i).comp snd).comp snd).comp snd
  have dj := (((rawRead L j).comp snd).comp snd).comp snd
  refine ckImp (ckNot (ckMem i D)) (ckImp (ckNot (ckMem j D))
    (ckImp (ckJoins E i j) (ckAnd (ckNot (ckEq di dj)) ?_)))
  apply ckEvery L
  have k : PolyRaw (fun z : ((α × ℕ) × ℕ) × ℕ => z.2) := snd
  have dk := (((rawRead (fst.comp L) k).comp snd).comp snd).comp snd
  exact ckImp (ckNot (ckMem k (fst.comp D))) (ckImp (ckJoins (fst.comp E) (fst.comp i) k)
    (ckImp (ckLt (fst.comp dj) (fst.comp di))
      (ckImp (ckLt dk (fst.comp di)) (ckEq (fst.comp j) k))))

private abbrev Input := FeedbackVertexSetInstance × Cert

open PolyRaw in
private theorem ckValid : Checks valid := by
  have I : PolyRaw (fun z : Input => z.1) := fst
  have R : PolyRaw (fun z : Input => z.2.1) := snd.comp fst
  have C : PolyRaw (fun z : Input => z.2.2.1) := (snd.comp snd).comp fst
  have D : PolyRaw (fun z : Input => z.2.2.2) := (snd.comp snd).comp snd
  have E := (I.comp snd).comp fst
  have budget : Checks (fun z : Input => z.2.2.2.length ≤ z.1.2.2) := by
    simpa only [not_lt] using ckNot (ckLt ((I.comp snd).comp snd) (D.comp PolyRaw.length))
  exact ckAnd (ckFormed I) (ckAnd (ckEq (I.comp fst) (R.comp PolyRaw.length))
    (ckAnd budget (ckAnd (ckLayout R C E) (ckPeel R E D))))

/-! ### Decoding both bitstrings and proving membership -/

private noncomputable def verify (z : List Bool × List Bool) :=
  (bitDecode (α := Input) (delimit z.1 ++ z.2)).elim false fun a => truth (valid a)

private theorem polyVerify : IsPolyTime verify := by
  have canon : PolyCanonical Input := by
    repeat' first | exact polyCanonical_nat | apply polyCanonical_list | apply polyCanonical_prod
  have dec : PolyDecodable Input := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  have run := PolyRaw.decodeElim canon dec (g := fun a => truth (valid a)) ckValid false
  have raw : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have pack := polyPack (polyFirstFrame.comp raw) (polyAfterFrame.comp raw)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw (pack.comp run)
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private theorem verify_iff (x w : List Bool) : verify (x, w) = true ↔
    ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ valid (i, c) := by
  change (bitDecode (α := FeedbackVertexSetInstance × Cert) (delimit x ++ w)).elim
    false (fun a => truth (valid a)) = true ↔ _
  cases h : bitDecode (α := FeedbackVertexSetInstance × Cert) (delimit x ++ w) with
  | none =>
    have bad := decode_pair_isSome (α := FeedbackVertexSetInstance) (β := Cert) (delimit x ++ w)
    rw [h, undelimit_delimit, firstFrame_delimit, afterFrame_delimit] at bad
    constructor
    · simp
    · rintro ⟨i, c, hi, hc, _⟩
      simp [hi, hc] at bad
  | some a =>
    obtain ⟨i, c⟩ := a
    obtain ⟨hi, hc⟩ := decode_pair_fields h
    rw [firstFrame_delimit] at hi
    rw [afterFrame_delimit] at hc
    simp [hi, hc]

/-- **FEEDBACK VERTEX SET on line graphs of planar cubic bipartite graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetLineGraphPlanarCubicBipartite_mem_NP :
    feedbackVertexSetLineGraphPlanarCubicBipartiteDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 1024 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro h
    unfold feedbackVertexSetLineGraphPlanarCubicBipartiteDec at h
    cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [hx] at h
    | some i =>
      simp only [hx, decide_eq_true_eq] at h
      obtain ⟨w, hw, hv⟩ := complete hx h
      exact ⟨bitEncode w, by simpa using hw,
        (verify_iff _ _).mpr ⟨i, w, hx, bitDecode_bitEncode _, hv⟩⟩
  · rintro ⟨w, _, hw⟩
    obtain ⟨i, c, hi, _, hv⟩ := (verify_iff _ _).mp hw
    simpa [feedbackVertexSetLineGraphPlanarCubicBipartiteDec, hi] using sound hv

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetLineGraphPlanarCubicBipartite
