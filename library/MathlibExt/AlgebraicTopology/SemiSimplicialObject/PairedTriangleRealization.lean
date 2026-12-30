/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.PairedTriangleLabels
public import Mathlib.AlgebraicTopology.TopologicalSimplex

/-! # Realizing the branching on the given triangle quotient -/

public noncomputable section

open Convexity Function

universe u

namespace PairedTriangles.Pairing

variable {T : Type u} (P : Pairing T) (r : T → Equiv.Perm (Fin 3))
local notation "Δ" k:arg => StdSimplex ℝ (Fin (k + 1))
local notation "Emb" k:arg => Fin (k + 1) ↪o Fin 3
local notation "revAt" d:arg => !(forward (r (Prod.fst d)) (Prod.snd d))

-- The original quotient uses cyclic coordinates and is independent of any branching.
inductive Gluing : (Σ _ : T, Δ 2) → (Σ _ : T, Δ 2) → Prop
  | edge (d : T × Fin 3) (w : Δ 1) :
    Gluing ⟨d.1, w.map (side d.2)⟩ ⟨(P.mate d).1, (w.map (turn (P.flip d))).map (side (P.mate d).2)⟩

abbrev Space := Quot P.Gluing

def point (t : T) : C(Δ 2, P.Space) :=
  ⟨fun w ↦ Quot.mk _ ⟨t, w⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

lemma edge_points (d : T × Fin 3) (w : Δ 1) :
    P.point d.1 (w.map (side d.2)) = P.point (P.mate d).1
      ((w.map (turn (P.flip d))).map (side (P.mate d).2)) := Quot.sound (.edge d w)

private lemma unrank_side (p : Equiv.Perm (Fin 3)) (i : Fin 3) (w : Δ 1) :
    (w.map (orderedSide p i)).map p.symm = (w.map (turn (!(forward p i)))).map (side i) := by
  rw [StdSimplex.map_map, StdSimplex.map_map]
  apply congrArg (fun f ↦ w.map f); funext j; exact p.symm_apply_apply _

private lemma rank_side (p : Equiv.Perm (Fin 3)) (i : Fin 3) (w : Δ 1) :
    (w.map (side i)).map p = (w.map (turn (!(forward p i)))).map (orderedSide p i) := by
  rw [StdSimplex.map_map, StdSimplex.map_map]
  exact congrArg (fun f ↦ w.map f) (funext (fun j ↦ (side_in_rank p i j).symm))

private lemma ordered_gluing (h : P.Compatible r) (d : T × Fin 3) (w : Δ 1) :
    P.point d.1 ((w.map (orderedSide (r d.1) d.2)).map (r d.1).symm) =
      P.point (P.mate d).1 ((w.map (orderedSide (r (P.mate d).1) (P.mate d).2)).map
        (r (P.mate d).1).symm) := by
  rw [unrank_side, unrank_side, edge_points]
  apply congrArg (fun z : Δ 1 ↦ P.point (P.mate d).1 (z.map (side (P.mate d).2)))
  rw [StdSimplex.map_map]; exact congrArg (fun f ↦ w.map f) (funext (fun j ↦
    (P.matched_parameter r h d j).symm))

private def rawChart {k : ℕ} (t : T) (e : Emb k) : C(Δ k, P.Space) :=
  (P.point t).comp ⟨fun w ↦ (w.map e).map (r t).symm,
    (StdSimplex.continuous_map ℝ _).comp (StdSimplex.continuous_map ℝ _)⟩

def chart (h : P.Compatible r) {k : ℕ} (c : P.Cell r k) : C(Δ k, P.Space) :=
  Quot.lift (r := P.Incidence r k) (fun v : T × Emb k ↦ P.rawChart r v.1 v.2) (by
    rintro _ _ ⟨d, f⟩; apply ContinuousMap.ext; intro w
    change P.point d.1 ((w.map (f.trans (orderedSide (r d.1) d.2))).map (r d.1).symm) =
      P.point (P.mate d).1 ((w.map (f.trans (orderedSide (r (P.mate d).1) (P.mate d).2))).map
        (r (P.mate d).1).symm)
    simpa only [StdSimplex.map_map, RelEmbedding.trans_apply] using
      P.ordered_gluing r h d (w.map f)) c

lemma chart_label (h : P.Compatible r) {k : ℕ} (t : T) (e : Emb k) (w : Δ k) :
    P.chart r h (P.label r t e) w = P.point t ((w.map e).map (r t).symm) := by
  unfold chart label rawChart; rfl

lemma chart_restrict (h : P.Compatible r) {k l : ℕ} (c : P.Cell r l)
    (e : Fin (k + 1) ↪o Fin (l + 1)) (w : Δ k) :
    P.chart r h (P.restrict r e c) w = P.chart r h c (w.map e) := by
  obtain ⟨t, f, rfl⟩ := P.reps r c
  rw [restrict_label, chart_label, chart_label, StdSimplex.map_map]
  simp only [StdSimplex.map_map]; rfl

local notation "Pieces" => Σ k : ℕ, Σ _ : P.Cell r k, Δ k
inductive Boundary : Pieces → Pieces → Prop
  | face {k l : ℕ} (c : P.Cell r l) (e : Fin (k + 1) ↪o Fin (l + 1)) (w : Δ k) :
    Boundary ⟨k, P.restrict r e c, w⟩ ⟨l, c, w.map e⟩

abbrev Realization := Quot (P.Boundary r)

@[expose]
def piece {k : ℕ} (c : P.Cell r k) : C(Δ k, P.Realization r) :=
  ⟨fun w ↦ Quot.mk _ ⟨k, c, w⟩,
    continuous_quot_mk.comp (continuous_sigmaMk.comp continuous_sigmaMk)⟩

lemma piece_face {k l : ℕ} (c : P.Cell r l) (e : Fin (k + 1) ↪o Fin (l + 1)) (w : Δ k) :
    P.piece r (P.restrict r e c) w = P.piece r c (w.map e) := Quot.sound (.face c e w)

private def read (h : P.Compatible r) : C(P.Realization r, P.Space) := by
  let f (x : Pieces) := P.chart r h x.2.1 x.2.2
  have ok {x y : Pieces} (rel : P.Boundary r x y) : f x = f y := by
    cases rel with | face c e w => exact P.chart_restrict r h c e w
  exact ⟨Quot.lift f (fun _ _ ↦ ok), continuous_quot_lift _
    (continuous_sigma (fun _ ↦ continuous_sigma (fun c ↦ (P.chart r h c).continuous)))⟩

private lemma in_face (d : T × Fin 3) (w : Δ 1) :
    P.piece r (P.triangle r d.1) ((w.map (side d.2)).map (r d.1)) =
      P.piece r (P.label r d.1 (orderedSide (r d.1) d.2)) (w.map (turn (revAt d))) := by
  rw [rank_side, ← piece_face, triangle_subface]

private def fromTriangles (h : P.Compatible r) : C(P.Space, P.Realization r) := by
  let f (x : Σ _ : T, Δ 2) := P.piece r (P.triangle r x.1) (x.2.map (r x.1))
  have ok {x y} (rel : P.Gluing x y) : f x = f y := by
    cases rel with | edge d w =>
      change P.piece r _ ((w.map (side d.2)).map (r d.1)) =
        P.piece r _ (((w.map (turn (P.flip d))).map (side (P.mate d).2)).map (r (P.mate d).1))
      rw [in_face, in_face, paired_edges, StdSimplex.map_map]
      apply congrArg (fun z : Δ 1 ↦ P.piece r _ z)
      apply congrArg (fun f ↦ w.map f); funext j
      rw [P.matched_parameter r h d]
      exact (show ∀ b c : Bool, ∀ j : Fin 2, turn c j = turn b (turn c (turn b j)) by decide) _ _ _
  exact ⟨Quot.lift f (fun _ _ ↦ ok), continuous_quot_lift _ (continuous_sigma (fun t ↦
    (P.piece r (P.triangle r t)).continuous.comp (StdSimplex.continuous_map ℝ (r t))))⟩

/-- **The homeomorphism from the ordered triangle realization to the original edge quotient.**

Start with the disjoint union of closed real standard triangles, and identify their
sides by the specified affine endpoint maps. Fix compatible ranks on the corners of each
triangle: each gluing carries the lower-ranked endpoint of a side to the lower-ranked
endpoint of its partner. Glue the resulting ordered simplex labels along their face
inclusions. This homeomorphism from that realization to the original topological quotient
sends the point with barycentric coordinates $w$ in the simplex labelled by triangle $t$
and an increasing face $e$ of its ranked corners to the point of triangle $t$ that puts
weight $w_i$ on the corner of rank $e(i)$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(b), printed p. 131. -/
def realizationHomeo (h : P.Compatible r) : P.Realization r ≃ₜ P.Space where
  toFun := P.read r h
  invFun := P.fromTriangles r h
  left_inv x := by
    induction x using Quot.inductionOn with | _ x =>
      obtain ⟨k, c, w⟩ := x; obtain ⟨t, e, rfl⟩ := P.reps r c
      change P.fromTriangles r h (P.chart r h (P.label r t e) w) = _
      rw [chart_label]; change P.piece r (P.triangle r t) _ = P.piece r (P.label r t e) w
      change P.piece r (P.triangle r t) (((w.map e).map (r t).symm).map (r t)) = _
      rw [StdSimplex.map_map]; simp only [Equiv.apply_symm_apply]
      change P.piece r (P.triangle r t) ((w.map e).map id) = _
      rw [StdSimplex.map_id]
      rw [← piece_face, triangle_subface]
  right_inv x := by
    induction x using Quot.inductionOn with | _ x =>
      obtain ⟨t, w⟩ := x
      change P.chart r h (P.label r t (.refl _)) (w.map (r t)) = P.point t w
      rw [chart_label]
      simp only [StdSimplex.map_map, RelEmbedding.refl_apply, Equiv.symm_apply_apply]
      change P.point t (w.map id) = P.point t w; rw [StdSimplex.map_id]
  continuous_toFun := (P.read r h).continuous
  continuous_invFun := (P.fromTriangles r h).continuous

lemma marked_chart (h : P.Compatible r) {k : ℕ} (c : P.Cell r k) (w : Δ k) :
    P.realizationHomeo r h (P.piece r c w) = P.chart r h c w := by
  unfold realizationHomeo read piece; rfl

lemma exists_delta_structure [Finite T] : ∃ ranks : T → Equiv.Perm (Fin 3),
    P.Compatible ranks ∧ Nonempty (P.Realization ranks ≃ₜ P.Space) := by
  obtain ⟨r, h⟩ := P.branching; exact ⟨r, h, ⟨P.realizationHomeo r h⟩⟩

end PairedTriangles.Pairing
