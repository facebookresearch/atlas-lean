/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Tests for weak homotopy equivalence
-/

open Topology HomotopyGroup MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

namespace MathlibExtTest.WeakHomotopyEquivalence

-- Every based test out of the empty space is vacuous; the path-component map is not surjective.
example : let f := ContinuousMap.const Empty ()
    (∀ (x : Empty) (n : ℕ), Function.Bijective (mapOfEq (N := Fin n) f (x := x) rfl)) ∧
      ¬ IsWeakHomotopyEquivalence (TopCat.ofHom f) := by
  refine ⟨fun x ↦ x.elim, fun h ↦ ?_⟩
  have hY := (isWeakHomotopyEquivalence_iff_isEmpty (X := TopCat.of Empty) _).mp h
  exact hY.false ()

-- In contrast, a map between empty spaces passes the same criterion.
example : IsWeakHomotopyEquivalence (TopCat.ofHom (ContinuousMap.id Empty)) :=
  (isWeakHomotopyEquivalence_iff_isEmpty (X := TopCat.of Empty) _).mpr inferInstance

-- A map can pass the component test and still fail the test on the fundamental group.
example : let f := ContinuousMap.const Unit (0 : AddCircle (1 : ℝ))
    Function.Bijective (TopCat.zerothHomotopyMap (TopCat.ofHom f)) ∧
      ¬ IsWeakHomotopyEquivalence (TopCat.ofHom f) := by
  let S := AddCircle (1 : ℝ)
  have : PathConnectedSpace S :=
    QuotientAddGroup.mk_surjective.pathConnectedSpace (AddCircle.continuous_mk' 1)
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine ⟨⟨Function.injective_of_subsingleton _, fun b ↦ ⟨.mk (), Subsingleton.elim _ b⟩⟩,
    fun h ↦ ?_⟩
  have hs := (((isWeakHomotopyEquivalence_iff_bijective _).mp h).2 () 0).surjective.subsingleton
  let e := pi1EquivFundamentalGroup.trans (AddCircle.windingNumberIso (0 : S)).toEquiv
  have hi := e.subsingleton_congr.mp hs
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (hi.elim (Multiplicative.ofAdd (0 : ℤ))
    (Multiplicative.ofAdd (1 : ℤ)))

-- Unlike an isomorphism of spaces, a weak homotopy equivalence need not be injective on points.
example : IsWeakHomotopyEquivalence (TopCat.ofHom (ContinuousMap.const ℝ ())) ∧
    ¬ Function.Injective (ContinuousMap.const ℝ ()) := by
  refine ⟨(isWeakHomotopyEquivalence_iff_forall_pi _).mpr ?_,
    fun h ↦ zero_ne_one (h (a₁ := (0 : ℝ)) (a₂ := 1) rfl)⟩
  intro x n
  have := subsingleton_homotopyGroup_of_module (N := Fin n) ℝ x
  exact ⟨Function.injective_of_subsingleton _, fun b ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ b⟩⟩

end MathlibExtTest.WeakHomotopyEquivalence
