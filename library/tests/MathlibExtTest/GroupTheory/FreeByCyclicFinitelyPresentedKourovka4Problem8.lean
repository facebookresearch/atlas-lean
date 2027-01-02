/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeByCyclicFinitelyPresentedKourovka4Problem8
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Finite presentation and coherence of free-by-cyclic groups
-/

open MathlibExt.GroupTheory.FreeByCyclicFinitelyPresentedKourovka4Problem8Wanted

-- The quotient can be trivial.
example (G : Type) [Group G] [Group.FG G] [IsFreeGroup G] : Group.IsFinitelyPresented G := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  exact (freeByCyclicFinitelyPresented_holds G ⊤ inferInstance inferInstance).1

-- An epimorphism onto the integers gives the infinite cyclic case.
example (G : Type) [Group G] [Group.FG G] (π : G →* Multiplicative ℤ)
    (hπ : Function.Surjective π) [IsFreeGroup π.ker] : Group.IsFinitelyPresented G := by
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  have : IsCyclic (G ⧸ π.ker) := isCyclic_of_injective e.toMonoidHom e.injective
  exact (freeByCyclicFinitelyPresented_holds G π.ker inferInstance inferInstance).1

-- No finite generation assumption on the kernel, nor normality assumption on `H`.
example (G : Type) [Group G] [Group.FG G] (N : Subgroup G) [N.Normal] [IsFreeGroup N]
    [IsCyclic (G ⧸ N)] (H : Subgroup G) [Group.FG H] : Group.IsFinitelyPresented H := by
  exact (freeByCyclicFinitelyPresented_holds G N inferInstance inferInstance).2 H inferInstance
