/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.AddCircle
public import MathlibExt.Topology.Homotopy.HomotopyGroupCovering

/-!
# Tests for covering maps and higher homotopy groups

These examples build the isomorphism induced on `π_ 2` by a covering map, apply the general
bijectivity to the covering `ℝ → AddCircle 1` and to a cube indexed by an infinite type, and
compute some higher homotopy groups of the circle and of tori.
-/

@[expose] public section

open scoped Topology

namespace MathlibExtTest.Topology.Homotopy.HomotopyGroupCovering

-- A covering map induces a group isomorphism on second homotopy groups.
noncomputable example {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : C(E, X))
    (hp : IsCoveringMap p) (e : E) : π_ 2 E e ≃* π_ 2 X (p e) :=
  MulEquiv.ofBijective _ (hp.mapOfEqMonoidHom_pi_bijective 0 e)

-- The second homotopy group of the additive circle is trivial, via its covering by `ℝ`.
example (t : ℝ) : Subsingleton (π_ 2 (AddCircle (1 : ℝ)) (t : AddCircle (1 : ℝ))) := by
  let p : C(ℝ, AddCircle (1 : ℝ)) := ⟨(↑), continuous_quotient_mk'⟩
  have hs := (AddCircle.isCoveringMap_coe (1 : ℝ)).mapOfEq_bijective (p := p) (N := Fin 2) t
  have : Subsingleton (π_ 2 ℝ t) := subsingleton_homotopyGroup_of_module ℝ t
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hs.surjective a
  obtain ⟨b, rfl⟩ := hs.surjective b
  rw [Subsingleton.elim a b]

-- The bijectivity also holds for cubes indexed by an infinite type.
example {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : C(E, X))
    (hp : IsCoveringMap p) (e : E) :
    Function.Bijective (HomotopyGroup.mapOfEq (N := ℕ) p (rfl : p e = p e)) :=
  hp.mapOfEq_bijective e

-- The third homotopy group of the circle is trivial.
example (z : Circle) : Subsingleton (π_ 3 Circle z) :=
  Circle.subsingleton_homotopyGroup_pi 3 (by norm_num) z

-- The second homotopy group of the two-dimensional torus is trivial.
example (z : Fin 2 → Circle) : Subsingleton (π_ 2 (Fin 2 → Circle) z) :=
  Circle.subsingleton_homotopyGroup_pi_torus 2 2 (by norm_num) z

end MathlibExtTest.Topology.Homotopy.HomotopyGroupCovering
