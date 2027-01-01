/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallestNormalFittingClassMaximalKourovka9Problem18
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Tests for the smallest normal Fitting class

The derived subgroup of `S₃` is a nontrivial member of `𝔖_*`. A finite soluble group `G` belongs
to a normal Fitting class if the class radical on `G × G` is the square of its radical on `G`.
Given a proper Fitting subclass of `𝔖_*` on finite members, the last example obtains a Fitting
subclass strictly between the two.
-/

open MathlibExt.GroupTheory.FittingClassWithoutInjectorKourovka12Problem96Wanted
open MathlibExt.GroupTheory.SmallestNormalFittingClassMaximalKourovka9Problem18Wanted
open MathlibExt.GroupTheory.FittingClass
open scoped commutatorElement

-- The intersection contains a nontrivial group: the derived subgroup of S₃.
example : ∃ (G : Type) (_ : Group G) (_ : Finite G),
    Nontrivial G ∧ InSmallestNormalFittingClass G := by
  let S := Equiv.Perm (Fin 3)
  let a : S := Equiv.swap 0 1
  let b : S := Equiv.swap 1 2
  have hab : ⁅a, b⁆ ≠ 1 := by decide
  have hm : ⁅a, b⁆ ∈ commutator S := Subgroup.commutator_mem_commutator trivial trivial
  exact ⟨commutator S, _, inferInstance,
    ⟨⟨⟨_, hm⟩, 1, fun h ↦ hab (congrArg Subtype.val h)⟩⟩,
    derived_mem _ (Equiv.Perm.isSolvable (by simp))⟩

-- For normal classes whose radicals respect squares, every finite soluble group is a member.
example {X : GroupClass} (hn : IsNormalFittingClass X) (G : Type) [Group G] [Finite G]
    [Group.IsSolvable G] (hsq : radical X (G × G) = (radical X G).prod (radical X G)) :
    X.mem G := by
  have hr : radical X G = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨b, hb, rfl⟩ := (show a ∈ upperRad X G by
      rw [hn.upper_eq_top G]; trivial)
    rw [hsq] at hb
    exact hb.1
  have hm := contains_rad hn.1.1 hn.nonemptyFinite G
  rw [hr] at hm
  exact X.iso _ _ Subgroup.topEquiv hm

-- For every proper subclass the negated maximality produces a strictly intermediate one.
private def FiniteLe (X Y : GroupClass) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], X.mem G → Y.mem G

example (X : GroupClass) (hx : IsSolubleFittingClass X)
    (hsub : ∀ (G : Type) [Group G] [Finite G], X.mem G → InSmallestNormalFittingClass G)
    (hmiss : ∃ (G : Type) (_ : Group G) (_ : Finite G),
      InSmallestNormalFittingClass G ∧ ¬ X.mem G) :
    ∃ Y : GroupClass, IsSolubleFittingClass Y ∧ FiniteLe X Y ∧ ¬ FiniteLe Y X ∧
      (∀ (G : Type) [Group G] [Finite G], Y.mem G → InSmallestNormalFittingClass G) ∧
      ¬ (∀ (G : Type) [Group G] [Finite G], InSmallestNormalFittingClass G → Y.mem G) := by
  classical
  by_contra h
  apply existsMaximalFittingSubclass_refuted
  refine ⟨X, hx, hsub, hmiss, fun Y hy hxy hys ↦ ?_⟩
  by_cases hback : FiniteLe Y X
  · exact Or.inl hback
  · right
    by_contra htop
    exact h ⟨Y, hy, hxy, hback, hys, htop⟩
