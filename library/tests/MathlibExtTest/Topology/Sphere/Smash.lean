/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.Smash
import Mathlib.Tactic

noncomputable section

open Topology Metric AlgebraicTopology.SphereSmash
open scoped OnePoint

private abbrev finiteMark (X : Type) := Pointed.of (∞ : OnePoint X)

-- A compact finite space keeps its own finite points when a new infinity is adjoined.
example : compactificationHomeomorph
    (Pointed.smash.mk (X := finiteMark Bool) (Y := finiteMark (Fin 3)) (↑true) (↑(2 : Fin 3))) =
      (↑(true, (2 : Fin 3)) : OnePoint (Bool × Fin 3)) := compactificationHomeomorph_mk ..

example (v : OnePoint Bool) : compactificationHomeomorph
    (Pointed.smash.mk (X := finiteMark PEmpty) (Y := finiteMark Bool) ∞ v) =
      (∞ : OnePoint (PEmpty × Bool)) := by
  rw [Pointed.smash.mk_point_left]
  exact compactificationHomeomorph_point

private abbrev S (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
private abbrev pair {i j : ℕ} (a : S i) (b : S j) (x : S i) (y : S j) :=
  Pointed.smash.mk (X := Pointed.of a) (Y := Pointed.of b) x y

-- In dimension zero all three wedge pairs collapse and the fourth cannot do so.
example (a b c : S 0) :
    sphereHomeomorph a b c (pair a b a b) = c ∧
    sphereHomeomorph a b c (pair a b (-a) b) = c ∧
    sphereHomeomorph a b c (pair a b a (-b)) = c ∧
    sphereHomeomorph a b c (pair a b (-a) (-b)) ≠ c := by
  refine ⟨(sphereHomeomorph_eq_pole_iff a b c _ _).mpr (.inl rfl),
    (sphereHomeomorph_eq_pole_iff a b c _ _).mpr (.inr rfl),
    (sphereHomeomorph_eq_pole_iff a b c _ _).mpr (.inl rfl), ?_⟩
  intro h
  rcases (sphereHomeomorph_eq_pole_iff a b c (-a) (-b)).mp h with ha | hb
  · exact ne_neg_of_mem_unit_sphere ℝ a ha.symm
  · exact ne_neg_of_mem_unit_sphere ℝ b hb.symm

-- The chosen comparison on the reduced suspension of the circle uses its two real coordinates.
example (a b : S 1) (c : S 2) : IsQuotientMap (fun x : S 1 × S 1 ↦
    sphereHomeomorph a b c (pair a b x.1 x.2)) := isQuotientMap_sphereProduct a b c

-- Two nonzero blocks of different lengths distinguish the order of the smash factors.
example (a : S 1) (b : S 2) (c : S 3) :
    sphereHomeomorph a b c (pair a b (poleChart a ↑(![7] : Fin 1 → ℝ))
      (poleChart b ↑(![2, 9] : Fin 2 → ℝ))) ≠
    sphereHomeomorph b a c (pair b a (poleChart b ↑(![2, 9] : Fin 2 → ℝ))
      (poleChart a ↑(![7] : Fin 1 → ℝ))) := by
  rw [pair, pair, sphereHomeomorph_finite, sphereHomeomorph_finite]
  intro h
  have he := OnePoint.coe_injective ((poleChart c).injective h)
  have h₀ := congrFun he (0 : Fin 3)
  exact (by norm_num : (7 : ℝ) ≠ 2) h₀

-- An ordinary importing client can use the inverse and its continuity without supplying a
-- topology. At the target pole the inverse returns the wedge class; off it, both blocks return.
section Inverse

variable {i j : ℕ} (a : S i) (b : S j) (c : S (i + j))

example : Continuous (sphereHomeomorph a b c).symm := (sphereHomeomorph a b c).symm.continuous

example : (sphereHomeomorph a b c).symm c = (Pointed.smash (Pointed.of a) (Pointed.of b)).point :=
  (sphereHomeomorph a b c).symm_apply_eq.mpr (sphereHomeomorph_point a b c).symm

example (x : Fin i → ℝ) (y : Fin j → ℝ) :
    (sphereHomeomorph a b c).symm (poleChart c ↑(Fin.append x y)) =
      Pointed.smash.mk (X := Pointed.of a) (Y := Pointed.of b) (poleChart a ↑x) (poleChart b ↑y) :=
  (sphereHomeomorph a b c).symm_apply_eq.mpr (sphereHomeomorph_finite a b c x y).symm

end Inverse

example {X Y : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] :
    IsQuotientMap (compactificationHomeomorph (X := X) (Y := Y)).symm :=
  (compactificationHomeomorph (X := X) (Y := Y)).symm.isQuotientMap
