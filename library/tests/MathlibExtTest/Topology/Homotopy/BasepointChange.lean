/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.BasepointChange
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Tests of change of basepoint and unbased homotopy invariance
-/

open ContinuousMap Topology HomotopyGroup
open scoped unitInterval Topology.Homotopy

namespace MathlibExtTest.BasepointChange

-- Projection from the cylinder with section at height zero. At a point of height one, their
-- composite is not even equal to that point, so the inverse homotopy cannot fix the basepoint.
private def cylinderEquiv (X : Type*) [TopologicalSpace X] : HomotopyEquiv (X × I) X where
  toFun := fst
  invFun := ⟨fun x ↦ (x, 0), continuous_id.prodMk continuous_const⟩
  left_inv := ⟨{ toFun := fun p ↦ (p.2.1, p.1 * p.2.2)
                 continuous_toFun := continuous_snd.fst.prodMk (Continuous.subtype_mk
                   ((continuous_subtype_val.comp continuous_fst).mul
                     (continuous_subtype_val.comp continuous_snd.snd)) _)
                 map_zero_left := fun z ↦ by simp
                 map_one_left := fun z ↦ by simp }⟩
  right_inv := ⟨.refl _⟩

example {X : Type*} [TopologicalSpace X] (x : X) (n : ℕ) :
    (cylinderEquiv X).invFun ((cylinderEquiv X) (x, 1)) ≠ (x, 1) ∧
      Function.Bijective (mapOfEqMonoidHom (N := Fin (n + 1)) (ContinuousMap.fst : C(X × I, X))
        (x := (x, 1)) rfl) := by
  refine ⟨fun he ↦ zero_ne_one (congrArg Prod.snd he : (0 : I) = 1), ?_⟩
  exact mapOfEqMonoidHom_bijective_of_homotopyEquiv (cylinderEquiv X) n (x, 1)

-- The top-based circle cylinder surjects onto two distinct classes: choose the classes with
-- winding numbers zero and one, so this does not reduce to an example of a trivial group.
example : let S := AddCircle (1 : ℝ)
    ∃ a b : π_ 1 (S × I) ((0 : S), 1), mapOfEq (ContinuousMap.fst : C(S × I, S)) rfl a ≠
      mapOfEq (ContinuousMap.fst : C(S × I, S)) rfl b := by
  let S := AddCircle (1 : ℝ)
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := pi1EquivFundamentalGroup.trans (AddCircle.windingNumberIso (0 : S)).toEquiv
  have hs := (mapOfEqMonoidHom_bijective_of_homotopyEquiv
    (cylinderEquiv S) 0 ((0 : S), 1)).surjective
  obtain ⟨a, ha⟩ := hs (e.symm (Multiplicative.ofAdd (0 : ℤ)))
  obtain ⟨b, hb⟩ := hs (e.symm (Multiplicative.ofAdd (1 : ℤ)))
  refine ⟨a, b, fun h ↦ ?_⟩
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (e.symm.injective (ha.symm.trans (h.trans hb)))

-- Reverse transport really inverts forward transport in every positive degree.
example {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) (n : ℕ) (a : π_ (n + 1) X y) :
    changeBasepoint (n + 1) p.symm (changeBasepoint (n + 1) p a) = a :=
  (changeBasepointMulEquiv n p).left_inv a

-- Along a constant path the boundary stays at the basepoint throughout the homotopy, and that
-- homotopy alone gives back the changed class by tracking the boundary.
example {X : Type*} [TopologicalSpace X] {x : X} (q : GenLoop (Fin 2) X x) :
    ∃ p : GenLoop (Fin 2) X x, changeBasepoint 2 (Path.refl x) ⟦q⟧ = ⟦p⟧ ∧
      ∃ H : p.val.Homotopy q.val, ∀ t u, u ∈ Cube.boundary _ → H (t, u) = x := by
  obtain ⟨p, -, H, hH⟩ := exists_trace_changeBasepoint (Path.refl x) q
  exact ⟨p, changeBasepoint_eq_of_trace _ p q H hH, H, fun t u hu ↦ by simpa using hH t u hu⟩

end MathlibExtTest.BasepointChange
