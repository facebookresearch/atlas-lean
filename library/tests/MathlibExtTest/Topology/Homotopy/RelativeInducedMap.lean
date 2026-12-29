/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.RelativeInducedMap
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Tests of the maps on relative homotopy classes
-/

open Set ContinuousMap Topology RelativeHomotopy
open scoped unitInterval Topology.Homotopy

namespace MathlibExtTest.RelativeInducedMap

private abbrev ends : Set I := {0, 1}
private abbrev mark : ends := ⟨1, .inr rfl⟩
private abbrev origin : ends := ⟨0, .inl rfl⟩
private abbrev r (x : ends) :=
  HomotopicWith.setoid (fun g : C(I, I) ↦ MapsTo g ends ends ∧ g mark = x.val)
private def flip : C(I, I) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
private theorem flipEnds : MapsTo flip ends ends := by
  rintro t (h | h)
  · rw [h]; exact Or.inr unitInterval.symm_zero
  · rw [show t = 1 from h]; exact Or.inl unitInterval.symm_one

-- Flip both endpoints of the interval. The image of its identity path is not the constant
-- relative class: the free endpoint could only get there by joining 1 to 0 in {0,1}.
example : let a : Quotient (r mark) := Quotient.mk _ ⟨ContinuousMap.id I, mapsTo_id ends, rfl⟩
    let b : Quotient (r origin) := Quotient.mk _ ⟨const I 0, fun _ _ ↦ origin.2, rfl⟩
    inducedMap ends mark flip flipEnds (x := mark) (y := origin) unitInterval.symm_one a ≠ b := by
  intro a b h
  obtain ⟨H⟩ := Quotient.exact h
  let c : C(I, ends) := ⟨fun t ↦ ⟨H (t, 0), (H.prop t).1 origin.2⟩,
    (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have : IsDiscrete ends := (Set.toFinite ends).isDiscrete
  have he := (isPreconnected_range c.continuous).subsingleton
    (mem_range_self (f := ⇑c) (0 : I)) (mem_range_self (f := ⇑c) (1 : I))
  have impossible : (1 : I) = 0 := calc
    (1 : I) = c 0 := unitInterval.symm_zero.symm.trans (H.apply_zero (0 : I)).symm
    _ = (c 1 : I) := congrArg Subtype.val he
    _ = 0 := H.apply_one (0 : I)
  exact one_ne_zero impossible

-- Distinct maps can be joined by a based homotopy of pairs that moves the other points of
-- the subspace. Consequently they have the same effect even on nonconstant representatives.
example (T : Set I) (s : T) : let x : (univ : Set ℝ) := ⟨0, trivial⟩
    inducedMap T s (ContinuousMap.id ℝ) (mapsTo_id univ) (x := x) (y := x) rfl =
      inducedMap T s (const ℝ (0 : ℝ)) (fun _ _ ↦ trivial) (x := x) (y := x) rfl := by
  intro x; apply inducedMap_congr
  exact ⟨{ toFun p := (1 - (p.1 : ℝ)) * p.2
           continuous_toFun := by fun_prop
           map_zero_left := by simp
           map_one_left := by simp
           prop' := fun t ↦ ⟨fun _ _ ↦ trivial, by change (1 - (t : ℝ)) * 0 = 0; simp⟩ }⟩

-- Degree two has just one free coordinate. First-then-second traversal of a relative cube
-- goes to first-then-second traversal, even though this degree need not be abelian.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    {x : A} {y : B} (f : C(X, Y)) (hf : MapsTo f A B) (e : f x = y) :
    ∀ a b, inducedHom 0 f hf e ⟦GenLoop.transAt (0 : Fin 1) a b⟧ =
      ⟦GenLoop.transAt 0 (GenLoop.mapOfEq (relativePathMap f hf e) (relativePathMap_base f hf e) a)
        (GenLoop.mapOfEq (relativePathMap f hf e) (relativePathMap_base f hf e) b)⟧ := by
  intro a b; rw [inducedHom_mk, GenLoop.mapOfEq_transAt]

-- The disk-model map of the identity is the identity, and every disk-model map fixes `0`.
example {n : ℕ} {X : Type*} [TopologicalSpace X] {A : Set X} (x : A)
    (s : Set.ofPred fun z : Subtype (Membership.mem
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ↦ ‖Subtype.val z‖ = 1)
    (a : DiskClass s x) :
    diskInducedMap s (ContinuousMap.id X) (mapsTo_id A) (x := x) (y := x) rfl a = a := by
  change inducedMap _ s (ContinuousMap.id X) (mapsTo_id A) rfl a = a
  rw [inducedMap_id]; rfl

example {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (x : A) (y : B) (s : Set.ofPred fun z : Subtype (Membership.mem
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ↦ ‖Subtype.val z‖ = 1)
    (f : C(X, Y)) (h : MapsTo f A B) (e : f x = y) :
    diskInducedMap s f h e 0 = 0 := by simp

end MathlibExtTest.RelativeInducedMap
