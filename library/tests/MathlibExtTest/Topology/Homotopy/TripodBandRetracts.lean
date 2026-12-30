/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.TripodBandRetracts

noncomputable section
open Topology Set Function TripodBands
namespace TripodBandTest
local notation "I" => unitInterval
local notation "T" => UnitAddCircle
local notation "Side" => Set.Icc (-1 : ℝ) 1

example : MappingTorus ≃ₜ Space := torusModel
example (r t : I) : torusModel (Quot.mk Ends (arm 2 r, t)) = point 2 r t := torus_point ..
example (r : I) : monodromy (arm 1 r) = arm 2 r := by rw [monodromy_arm, flip_cases.2.1]
example (r : I) : point 0 r 1 = point 0 r 0 := by rw [twist, flip_cases.1]
example (r : I) : point 1 r 1 = point 2 r 0 := by rw [twist, flip_cases.2.1]
example (j : Fin 3) (t : I) : point j 0 t = core (t.val : T) := at_arm_zero j t
example : (T × I) ≃ₜ surface true := annulus
example : Mobius ≃ₜ surface false := mobius
example (a : Side) : rectangle a 1 = rectangle (negS a) 0 := rectangle_seam a
example (a : Side) : (negS a).val = -a.val := neg_value a
example : surface true ∪ surface false = univ := all_surfaces
example : surface true ∩ surface false = range core := intersection
example : IsEmbedding core := core_embedding
example (t : T) : (annulus (t, 0)).val = core t := annulus_core t
example (t : I) : (mobius (rectangle ⟨0, by norm_num, by norm_num⟩ t)).val = core (clock t) :=
  mobius_core t
example (b : Bool) (x : surface b) : retract b x.val = x := retracts b x
example (b : Bool) (x : surface b) (s : I) : deformation b (s, x.val) = x.val := relative b s x
example (r t : I) (h : r ≠ 0) : point 2 r t ∉ surface true := by
  rw [annulus_arms]; simp [h]
example (r t : I) (h : r ≠ 0) : point 0 r t ∉ surface false := by
  rw [band_arms]; simp [h]
example : letI := Cells.decomposition; CWComplex.Finite (univ : Set Space) := Cells.finite_cells
example : letI := Cells.decomposition
    Nat.card (Topology.CWComplex.cell (univ : Set Space) 1) = 7 :=
  Cells.cell_counts.2.1
example : letI := Cells.decomposition; IsEmpty (Topology.CWComplex.cell (univ : Set Space) 3) :=
  Cells.cell_counts.2.2.2 0

example (s r t : I) : deformation true (s, point 1 r t) =
    point 1 (Set.Icc.convexComb r 0 s) t := move_at true 1 r t s
example (s r t : I) : deformation false (s, point 1 r t) = point 1 r t := move_at false 1 r t s
example (r : I) : (arm 2 r).val = (0, -r.val) := (arm_coordinates r).2.2

end TripodBandTest
