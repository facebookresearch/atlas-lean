/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.CutCircle.IntervalMaps
import MathlibExt.Topology.Algebra.CutCircle.Comparison
import Mathlib.Tactic

/-! # Rigidity, incoming maps and the signed cut -/

noncomputable section
open Set Function Filter Topology Topology.CutCircle
open Topology.IrrationalTorus (turn)
namespace CutCircleTest
local notation "W" => Ico (0 : ℝ) 1

example (z : UnitAddCircle) : turn (coord z) = z := turn_coord z
example (t : ℝ) : coord (turn t) = Int.fract t := coord_turn t
example (x : W) : coord (uncut x) = x.val := coord_uncut x
example (u v : W) : uncut (plus (u, v)) = uncut u + uncut v := plus_mark u v
example (u : W) : uncut (minus u) = -uncut u := minus_mark u
example (f : UnitAddCircle →+ UnitAddCircle) (h : Continuous[cut, cut] f) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v < 1) : value f (u + v) = value f u + value f v :=
  no_carry f h hu hv hs
example (f : UnitAddCircle →+ UnitAddCircle) : value f (1/2) = 0 ∨ value f (1/2) = 1/2 :=
  half_options f
example (f : UnitAddCircle →+ UnitAddCircle) : Continuous[cut, cut] f ↔
    f = 0 ∨ f = AddMonoidHom.id _ := rigidity f
example (e : UnitAddCircle ≃+ UnitAddCircle) : Continuous[cut, cut] e ↔ e = AddEquiv.refl _ :=
  auto_only e
example (x y : W) : ContinuousAt plus (x, y) ↔ x.val + y.val ≠ 1 := addition_locus x y
example : ContinuousAt plus (⟨0, by simp⟩, ⟨0, by simp⟩) := (addition_locus ..).mpr (by norm_num)
example (x : W) : ContinuousAt minus x ↔ x.val ≠ 0 := inverse_locus x
example (n : ℤ) (c : ℝ) (x : W) : uncut (wrapped n c x) = n • uncut x + turn c :=
  power_read n c x
example (c : W) (n : ℤ) : Continuous (wrapped n c.val) ↔ n = 0 ∨ (n = 1 ∧ c.val = 0) :=
  continuous_affine n c
example (T : TopologicalSpace UnitAddCircle) (g : @IsTopologicalAddGroup UnitAddCircle T _) :
    T ≤ cut ↔ T = ⊥ := finer_iff T g
example : ¬ @IsTopologicalAddGroup UnitAddCircle cut _ := cut_not_group
example : cut < (inferInstance : TopologicalSpace UnitAddCircle) := cut_bounds.2
example {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (f : G →+ UnitAddCircle) : Continuous[_, cut] f ↔ IsOpen (f.ker : Set G) := (incoming f).1
example {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [PreconnectedSpace G] (f : G →+ UnitAddCircle) : Continuous[_, cut] f ↔ f = 0 :=
  connected_incoming f

example (g : W → W) (h : Continuous g) (law : ∀ x y, g (plus (x,y)) = plus (g x,g y)) :
    g = (fun _ => ⟨0, by simp⟩) ∨ g = id := (interval_maps g).mp ⟨h,law⟩

end CutCircleTest
