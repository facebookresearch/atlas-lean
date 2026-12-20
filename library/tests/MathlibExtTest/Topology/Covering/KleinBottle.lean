/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.KleinBottle

open Set FundamentalGroup KleinBottle
local notation "DeckZ" => Multiplicative ℤ ⋊[zpowersHom _ (MulEquiv.inv (Multiplicative ℤ))]
  Multiplicative ℤ

-- A vertical unit step projects to a loop which does not lift closed to the torus; its square does.
example : ∃ c : Path (planeProjection (0, 0)) (planeProjection (0, 0)),
    let H := (mapOfEq doubleProjection (x := (0, 0)) (y := planeProjection (0, 0)) (by rfl)).range
    fromPath (.mk c) ∉ H ∧ fromPath (.mk c) ^ 2 ∈ H := by
  let lift : C(unitInterval, ℝ × ℝ) := ⟨fun t ↦ (0, t.val), by fun_prop⟩
  have h₁ : planeProjection (0, 1) = planeProjection (0, 0) :=
    (universalCover.2.2.2 _ _).mpr ⟨0, 1, by norm_num⟩
  let c : Path (planeProjection (0, 0)) (planeProjection (0, 0)) :=
    ⟨planeProjection.comp lift, rfl, h₁⟩
  obtain ⟨F, hF, hH⟩ := fundamentalGroup_and_torusRange (0, 0)
  let g : DeckZ := ⟨1, Multiplicative.ofAdd 1⟩
  have hc := (hF c lift rfl rfl g).mpr (by change ((0, 1) : ℝ × ℝ) = _; simp [g])
  refine ⟨c, ?_, ?_⟩
  · intro hh
    have he := (hH _).mp hh
    rw [hc] at he
    exact (show ¬ Even (-1 : ℤ) by decide) he
  · apply (hH _).mpr
    rw [map_pow, hc, sq, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    exact ⟨-1, rfl⟩

-- The group is noncommutative, even away from the origin; parity alone would lose this information.
example (x : KleinBottle) : ∃ a b : FundamentalGroup KleinBottle x, a * b ≠ b * a := by
  obtain ⟨v, rfl⟩ := universalCover.2.1 x
  obtain ⟨F, _, _⟩ := fundamentalGroup_and_torusRange v
  let move : DeckZ := ⟨Multiplicative.ofAdd 1, 1⟩
  let glide : DeckZ := ⟨1, Multiplicative.ofAdd 1⟩
  refine ⟨F.symm move, F.symm glide, fun h ↦ ?_⟩
  have hh := congrArg F h
  simp only [map_mul, MulEquiv.apply_symm_apply] at hh
  have hcoord := congrArg (fun g : DeckZ ↦ g.left.toAdd) hh
  norm_num [move, glide, SemidirectProduct.mul_left, zpowersHom] at hcoord
