/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.CrossingTrapezoidalMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Regression cases for crossing events, the first obstacle, and a box-side launch. -/

open Set Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap

noncomputable section

local notation "Pt" => ℝ × ℝ
local notation "Seg" => Pt × Pt

private def rising : Seg := ((0, 0), (1, 1))
private def falling : Seg := ((1 / 4, 3 / 4), (3 / 4, 1 / 4))
private noncomputable def pair : Finset Seg := {rising, falling}

-- The midpoint is strictly inside both segments, not an endpoint of either.
private theorem midpoint_event : ((1 / 2, 1 / 2) : Pt) ∈ events pair := by
  apply mem_events_iff.mpr
  right
  refine ⟨rising, by simp [pair], falling, by simp [pair], by norm_num [rising, falling], ?_, ?_⟩
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> norm_num [rising]
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> norm_num [falling]

private def shelf : Seg := ((1 / 4, 3 / 4), (3 / 4, 3 / 4))

-- Reaching the first hit is allowed; continuing beyond it on the same ray is not.
example : ((1 / 2, 3 / 4) : Pt) ∈ verticalExtension {shelf} (1 / 2, 1 / 2) := by
  refine ⟨by norm_num, rfl, ?_⟩
  rintro ⟨y, hy, h⟩
  have hy' : (1 / 2 : ℝ) < y ∧ y < 3 / 4 := by norm_num at hy; exact hy
  rcases h with hx | hx | rfl | rfl | ⟨s, hs, hseg⟩
  · norm_num at hx
  · norm_num at hx
  · norm_num at hy'
  · norm_num at hy'
  · rw [Finset.mem_singleton.mp hs] at hseg
    obtain ⟨a, b, _, _, hab, he⟩ := hseg
    have eq := congrArg Prod.snd he
    norm_num [shelf] at eq
    linarith [hy'.2]

example : ((1 / 2, 1) : Pt) ∉ verticalExtension {shelf} (1 / 2, 1 / 2) := by
  intro h
  apply h.2.2
  refine ⟨3 / 4, by norm_num, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  refine ⟨shelf, by simp, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext <;> norm_num [shelf]

example : ((0, 1 / 4) : Pt) ∉ verticalExtension ∅ (0, 3 / 4) := by
  intro h
  exact h.2.2 ⟨1 / 2, by norm_num, Or.inl rfl⟩

-- A crossing in the interior is a launch point of the union of walls, not just an event.
example : ((1 / 2, 1 / 2) : Pt) ∈ walls pair :=
  mem_walls_of_event midpoint_event (by norm_num)

-- Below the crossing neither stroke can block the vertical ray: at x = 1/2 both have y = 1/2.
private theorem lower_wall {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    ((1 / 2, y) : Pt) ∈ walls pair := by
  classical
  unfold walls
  refine mem_iUnion₂.mpr ⟨_, midpoint_event, ?_⟩
  refine ⟨⟨by norm_num, hy.1, hy.2.trans (by norm_num)⟩, rfl, ?_⟩
  rintro ⟨z, hz, h⟩
  change z ∈ Ioo (min (1 / 2 : ℝ) y) (max (1 / 2 : ℝ) y) at hz
  rw [min_eq_right hy.2, max_eq_left hy.2] at hz
  rcases h with hx | hx | rfl | rfl | ⟨s, hs, hseg⟩
  · norm_num at hx
  · norm_num at hx
  · linarith [hy.1, hz.1]
  · linarith [hz.2]
  · obtain ⟨a, b, _, _, hab, he⟩ := hseg
    have hx := congrArg Prod.fst he
    have hz' := congrArg Prod.snd he
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num [rising, falling] at hx hz' <;> linarith [hz.2]

-- An interior point of the wall is not just its launch point.
example : ((1 / 2, 1 / 4) : Pt) ∈ walls pair := lower_wall (by norm_num)

-- The wall meets the bottom edge away from every input endpoint and every corner.
example : ((1 / 2, 0) : Pt) ∈ (trapezoidalMap pair).vertices :=
  Or.inr ⟨lower_wall (by norm_num), Or.inr (Or.inl rfl)⟩

-- With no input there are no walls, and the map has exactly the four corners as vertices.
example : walls (∅ : Finset Seg) = ∅ := by simp [walls]

example : (trapezoidalMap (∅ : Finset Seg)).vertices =
    ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ) := by
  simp [trapezoidalMap, walls, strokes]

-- Its only face is the whole open square, not its closure or the empty set.
example : (trapezoidalMap (∅ : Finset Seg)).faces =
    {(Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set Pt)} := by
  let U : Set Pt := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hU : freeRegion (∅ : Finset Seg) = U := by simp [U, freeRegion, strokes, walls]
  have hconn : IsPreconnected U := isPreconnected_Ioo.prod isPreconnected_Ioo
  ext F
  change (∃ p ∈ freeRegion (∅ : Finset Seg), connectedComponentIn (freeRegion ∅) p = F) ↔ F = U
  rw [hU]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hconn.connectedComponentIn hp
  · rintro rfl
    have hp : ((1 / 2, 1 / 2) : Pt) ∈ U := by norm_num [U]
    exact ⟨_, hp, hconn.connectedComponentIn hp⟩
