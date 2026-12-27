/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hyperspace.SelectorRigidity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

open Set TopologicalSpace Topology VietorisSelection unitInterval

namespace SelectorRigidityTest

-- Both orientations exist on the closed unit interval, including at its two endpoints.
example : {S : C(NonemptyCompacts I, I) | ∀ K, S K ∈ K}.encard = 2 :=
  (selector_count (X := I)).2.1 ⟨inferInstance,inferInstance⟩

-- Nondegeneracy in the count matters: a one-point space has one selector, not two.
example : {S : C(NonemptyCompacts Unit, Unit) | ∀ K, S K ∈ K}.encard = 1 := by
  let f : C(NonemptyCompacts Unit, Unit) := ContinuousMap.const _ ()
  have eq : {S : C(NonemptyCompacts Unit, Unit) | ∀ K, S K ∈ K} = {f} := by
    ext S; constructor
    · intro _; exact Subsingleton.elim S f
    · intro _ K; obtain ⟨x,hx⟩ := K.nonempty; exact (Subsingleton.elim x (S K)) ▸ hx
  rw [eq,encard_singleton]

-- The antipodal involution rules out even a weak selection on the actual circle.
example : (¬ ∃ s : C(Circle × Circle, Circle), Weak s) ∧
    {S : C(NonemptyCompacts Circle, Circle) | ∀ K, S K ∈ K} = ∅ := by
  have : Nontrivial Circle := ⟨⟨-1,1,Circle.neg_ne_self 1⟩⟩
  have no : ¬ ∃ s : C(Circle × Circle, Circle), Weak s := by
    rintro ⟨s,hs⟩
    obtain ⟨x,hx⟩ := involution_fixed hs (⟨Neg.neg, continuous_neg⟩ : C(Circle, Circle)) neg_neg
    exact Circle.neg_ne_self x hx
  exact ⟨no,(selector_count (X := Circle)).2.2 (fun h ↦ no ((selector_count (X := Circle)).1.mp h))⟩

-- Finite discrete tournament, with a freely prescribed value on the three-point set.
private def pick (mark : Fin 3) (T : Finset (Fin 3)) : Fin 3 :=
  if T = Finset.univ then mark else if T = {0,1} then 0 else if T = {1,2} then 1
  else if T = {2,0} then 2 else if 0 ∈ T then 0 else if 1 ∈ T then 1 else 2

private noncomputable def chooseThree (m : Fin 3) : C(NonemptyCompacts (Fin 3), Fin 3) :=
  ⟨fun K ↦ pick m (K : Set (Fin 3)).toFinite.toFinset,continuous_of_discreteTopology⟩

private lemma choose_mem (m : Fin 3) (K : NonemptyCompacts (Fin 3)) : chooseThree m K ∈ K := by
  have h : ∀ (m : Fin 3) (T : Finset (Fin 3)), T.Nonempty → pick m T ∈ T := by decide
  simpa [chooseThree] using h m (K : Set (Fin 3)).toFinite.toFinset (by simpa using K.nonempty)

-- All these full selectors choose 0 over 1, 1 over 2, and 2 over 0. They are genuine
-- continuous extensions of a single weak selection but not of a transitive preference.
example : ∃ (s : C(Fin 3 × Fin 3, Fin 3)) (L R : C(NonemptyCompacts (Fin 3), Fin 3)),
    Weak s ∧ s (0,1) = 0 ∧ s (1,2) = 1 ∧ s (0,2) = 2 ∧ L ≠ R ∧
    (∀ K, L K ∈ K ∧ R K ∈ K) ∧ ∀ x y, L ({x} ⊔ {y}) = s (x,y) ∧ R ({x} ⊔ {y}) = s (x,y) := by
  let s : C(Fin 3 × Fin 3, Fin 3) := ⟨fun p ↦ pick 0 {p.1,p.2},continuous_of_discreteTopology⟩
  refine ⟨s,chooseThree 0,chooseThree 1,?_,rfl,rfl,rfl,?_,
    fun K ↦ ⟨choose_mem _ K,choose_mem _ K⟩,?_⟩
  · change (∀ x y : Fin 3, pick 0 {x,y} = pick 0 {y,x}) ∧
      ∀ x y : Fin 3, pick 0 {x,y} = x ∨ pick 0 {x,y} = y; decide
  · intro eq; have e := DFunLike.congr_fun eq ⊤
    simp [chooseThree,pick] at e
  · have he : ∀ (x y m : Fin 3), pick m {x,y} = pick 0 {x,y} := by decide
    intro x y; simp [chooseThree, s, he, Finset.pair_comm]

end SelectorRigidityTest
