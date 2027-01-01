/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Constructions.PairedTriangleSurface

/-! # Ordinary-import checks for marked surface charts -/

noncomputable section

open TriangleSurface Convexity Function Set Topology
open scoped unitInterval

universe u

variable {T : Type u} (P : AffinePairing T)
local notation "Δ" => StdSimplex ℝ (Fin 3)
local notation "Perm" => Equiv.Perm (Fin 3)

example (d : T × Fin 3) : P.extendSide d d.2 = (P.partner d).2 := P.extend_omitted d
example (d : T × Fin 3) (i : Fin 2) : P.extendSide d (d.2.succAbove i) =
    (P.partner d).2.succAbove (P.endpoints d i) := P.extend_endpoint d i
example (d : T × Fin 3) (w : StdSimplex ℝ (Fin 2)) : P.point d.1 (w.map d.2.succAbove) =
    P.point (P.partner d).1 ((w.map (P.endpoints d)).map (P.partner d).2.succAbove) :=
  P.paired_parameter d w
example (t : T) (p : Perm) : P.chambers.across 2 (t, p) =
    ((P.partner (t, p 2)).1, p.trans (P.extendSide (t, p 2))) := (P.chamber_sides t p).2.2
example (t : T) (p : Perm) : P.chambers.across 0 (t, p) = (t, (Equiv.swap 0 1).trans p) :=
  (P.chamber_sides t p).1
example (p : Perm) (w : Δ) (j : Fin 3) : (SortedTriangle.raw p w).weights (p j) =
    ![w.weights 0 + w.weights 1 / 2 + w.weights 2 / 3, w.weights 1 / 2 + w.weights 2 / 3,
      w.weights 2 / 3] j := SortedTriangle.raw_apply p w j
example (w : Δ) : ∃ p u, SortedTriangle.raw p u = w := SortedTriangle.covering w
example (w : Δ) (i : Fin 3) (h : w.weights i = 0) :
    ∃ p u, SortedTriangle.raw p u = w ∧ p 2 = i ∧ u.weights 2 = 0 :=
  SortedTriangle.covered_side w i h
example (s : Affine.Simplex ℝ (Fin 3 → ℝ) 2) (p : Perm) (w : Δ) :
    ∑ j, w.weights j • (MathlibExt.Analysis.Convex.BarycentricSimplexMesh.child s p).points j =
      ∑ i, (SortedTriangle.raw p w).weights i • s.points i := SortedTriangle.child_coordinates s p w
example : P.chambers.Space ≃ₜ P.Space := P.chamberHomeo
example (t : T) (p : Perm) (w : Δ) :
    P.chamberHomeo (P.chambers.point (t, p) w) = P.point t (SortedTriangle.raw p w) :=
  P.chamber_triangle t p w
example [Finite T] : CompactSpace P.Space := inferInstance
example [Finite T] : T2Space P.Space := inferInstance
example [Finite T] : SecondCountableTopology P.Space := inferInstance
example [Finite T] (x : P.Space) : ∃ e : OpenPartialHomeomorph P.Space (ℝ × ℝ), x ∈ e.source :=
  P.local_plane x
example [Finite T] : ChartedSpace (ℝ × ℝ) P.Space := P.surfaceAtlas

section Marked

variable {D : Type*} (C : Chambers D) (p : Perm) {d : D} (q : (C.ends p).Tour d)
example (e : D) : C.Walk (fun i ↦ i ≠ p 0) d e ↔ ∃ i b, C.row p q i b = e := C.in_rows p q e
example (i : Fin q.length) : C.across (p 2) (q.odd i) = q.even (finRotate q.length i) :=
  C.row_left p q i
example (i : Fin q.length) (b : Bool) : C.across (p 1) (C.row p q i b) = C.row p q i (!b) :=
  C.row_right p q i b
example (i j : Fin q.length) (b c : Bool) (r s t u : I) :
    C.fanPoint p q i b r t = C.fanPoint p q j c s u ↔
      r = s ∧ (r = 0 ∨ Angle.coord i b t = Angle.coord j c u) := C.fan_fibers p q i j b c r s t u
example [Finite D] : IsClosedEmbedding (C.discMap p q) := C.disc_embedding p q
example [Finite D] : Circle ≃ₜ {x : C.Space // C.test {p 0} d x = 1 / 4} := C.linkCircle p q
example [Finite D] : (C.chart p q).source = {x | 1 / 4 < C.test {p 0} d x} := C.chart_source p q
example (i : Fin q.length) (b : Bool) (r t : I) : ∃ z : Metric.closedBall (0 : ℂ) 1,
    C.discMap p q z = C.point (C.row p q i b) (capWeights p r t) := by
  obtain ⟨z, _, h⟩ := C.disk_sector p q i b r t; exact ⟨z, h⟩

end Marked

-- In each of two triangles, sides 0 and 1 pair internally; the remaining two sides pair
-- across the triangles. Both a preserving and a reversing endpoint map occur.
private def mate (d : Bool × Fin 3) : Bool × Fin 3 :=
  if d.2 = 2 then (!d.1, 2) else (d.1, if d.2 = 0 then 1 else 0)
private def ends (d : Bool × Fin 3) : Equiv.Perm (Fin 2) :=
  if d.1 && decide (d.2 ≠ 2) then Equiv.swap 0 1 else Equiv.refl _
private def folded : AffinePairing Bool where
  partner := mate
  invol := (by decide : ∀ d, mate (mate d) = d)
  distinct := by decide
  endpoints := ends
  reverse := by decide

example : folded.partner (false, 0) = (false, 1) := rfl
example : folded.extendSide (false, 0) 2 = 2 := folded.extend_endpoint (false, 0) 1
example : folded.extendSide (true, 0) 2 = 0 := folded.extend_endpoint (true, 0) 1
-- At corner 2 of the false triangle the two incident sides are partners and fix that
-- corner. Its two barycentric half-sectors therefore meet each other across both rays.
example : let p : Perm := Equiv.swap 0 2
    folded.chambers.across 1 (false, p) = folded.chambers.across 2 (false, p) := by
  dsimp only; rw [(folded.chamber_sides ..).2.1, (folded.chamber_sides ..).2.2]
  refine Prod.ext rfl ?_; apply Equiv.ext; intro i
  fin_cases i
  · exact (folded.extend_endpoint (false, 0) 1).symm
  · exact (folded.extend_endpoint (false, 0) 0).symm
  · exact (folded.extend_omitted (false, 0)).symm
example : Nonempty (ChartedSpace (ℝ × ℝ) folded.Space) := folded.is_surface.2.2.2
example : ∃ e : OpenPartialHomeomorph folded.Space (ℝ × ℝ),
    folded.point false (StdSimplex.single 2) ∈ e.source := folded.local_plane _
