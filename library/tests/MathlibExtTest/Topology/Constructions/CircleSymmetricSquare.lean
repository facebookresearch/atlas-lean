/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Constructions.CircleSymmetricSquare
import Mathlib.Tactic

noncomputable section

open CircleSymmetricSquare
open scoped unitInterval

namespace CircleSymmetricSquareTest

local notation "J" => Set.Icc (-1 : ℝ) 1
local notation "turn" => Real.fourierChar
private abbrev mid : J := ⟨0, by norm_num, by norm_num⟩
private abbrev rightEnd : J := ⟨1, by norm_num, by norm_num⟩
private abbrev third : J := ⟨1 / 3, by norm_num, by norm_num⟩
private abbrev quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
private abbrev half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev threeQuarters : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

-- Over 1 the two collision endpoints are distinct, while the middle is the antipodal pair.
example : packet 1 rightEnd = Sym2.diag 1 ∧ packet (-1) rightEnd = Sym2.diag (-1) ∧
    packet 1 rightEnd ≠ packet (-1) rightEnd := by
  rw [packet_top, packet_top]
  refine ⟨rfl, rfl, fun h ↦ ?_⟩
  have e := congrArg (fun z : Circle ↦ (z : ℂ)) (Sym2.diag_injective h)
  norm_num at e

example (z : Circle) : product s(z, -z) = -(z ^ 2) ∧ core (-(z ^ 2)) = s(z, -z) := by
  exact ⟨by rw [← antipodal_core, product_core], antipodal_core z⟩

-- Noncentral interior coordinates: both the normalized trace and the reflected readout.
example (c : Circle) :
    (trace (bandHomeomorph (mark c third)) / (2 * (c : ℂ))).re = 1 / 3 ∧
    bandHomeomorph (mark (-c) (reflect third)) = bandHomeomorph (mark c third) ∧
    ¬ (bandHomeomorph (mark c third)).IsDiag := by
  rw [band_at, band_at, sheet_transition, packet_read]
  refine ⟨rfl, rfl, fun h ↦ ?_⟩
  have e := (diagonal_iff c third).mp h
  norm_num [third] at e

example (c : Circle) : deformation (half, packet c third) = packet c
    (⟨1 / 6, by norm_num, by norm_num⟩ : J) := by
  apply deformation_at; norm_num [half, third]

-- A square root changes sign after a turn of the base, including for nonendpoint coordinates.
example (t : J) : stripHomeomorph (stripPoint 1 t) = stripHomeomorph (stripPoint 0 (reflect t)) :=
  by rw [strip_at, strip_at]; change packet (turn (1 / 2)) t = packet (turn (0 / 2)) (reflect t)
     rw [turn_half, zero_div, turn_zero, ← sheet_transition 1 (reflect t)]
     rw [reflect_reflect]

-- Two different parameters at height zero attach to the same padded pair, not to a collision.
example : cylinder quarter 0 = cylinder threeQuarters 0 ∧
    coneHomeomorph (cylinder quarter 0) = s(1, -1) := by
  have e : turn (2 * threeQuarters.val) = -1 := by
    change turn (2 * (3 / 4)) = -1
    rw [show 2 * (3 / 4 : ℝ) = 1 / 2 + 1 by ring, turn_add, turn_one, mul_one, turn_half]
  have h : turn (2 * quarter.val) = -1 := by
    change turn (2 * (1 / 4)) = -1; rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by ring, turn_half]
  rw [cone_glue, cone_glue, h, e, cone_base_at]; exact ⟨rfl, rfl⟩

-- At intermediate cone height the two parameters have different images.
example : coneHomeomorph (cylinder quarter half) = s(turn (1 / 4), turn (1 / 2)) ∧
    coneHomeomorph (cylinder threeQuarters half) = s(turn (1 / 2), turn (3 / 4)) := by
  constructor <;> rw [cone_at] <;> norm_num [quarter, half, threeQuarters]

example : coneHomeomorph (TopCat.mappingConePoint arrow PUnit.unit) = Sym2.diag (-1) := by
  rw [cone_point_at, turn_half]

-- The two product sections in the literature are different even on this single fibre.
example : pad 1 ≠ core 1 := by
  intro h
  have e := congrArg (fun z : Circle ↦ (z : ℂ)) ((padded_core_iff 1).mp h)
  norm_num at e

example (c : Circle) : boundaryLap c 1 = Sym2.diag (-c) ∧
    product (boundaryLap c half) = c ^ 2 * (-1) := by
  exact ⟨(boundaryLap c).target, (lap_projects c half).trans (congrArg (c ^ 2 * ·) turn_half)⟩

example (z w : Circle) : (multisetHomeomorph s(z, w)).val = ({z, w} : Multiset Circle) := by
  rw [multiset_at]; rfl

end CircleSymmetricSquareTest
