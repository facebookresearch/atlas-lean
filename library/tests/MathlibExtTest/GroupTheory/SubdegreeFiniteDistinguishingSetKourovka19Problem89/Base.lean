/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Base

/-!
# Witnesses and stabilizer orbits for the class of trivial groups
-/

open DistinguishingSet
open scoped Pointwise

example : HasWitnesses (fun G _ => Subsingleton G) where
  subgroup := by
    intro G _ _ h H
    exact ⟨fun a b => Subtype.ext (h.elim a.val b.val)⟩
  image := by
    intro G F _ _ _ _ h π hs
    exact hs.subsingleton
  witness := by
    intro F _ _ h
    refine ⟨Empty, inferInstance, ⊥, inferInstance, 1, ?_⟩
    intro B t
    exact ⟨1, by simp, Subsingleton.elim _ _⟩

example : HasSmallOrbits (fun G _ => Subsingleton G) := by
  refine ⟨1, ?_⟩
  intro Y _ P h
  refine ⟨∅, fun y => ?_⟩
  apply Finite.card_le_one_iff_subsingleton.mpr
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, g, rfl⟩ := a
  obtain ⟨b, k, rfl⟩ := b
  exact Subtype.ext (congrArg (fun u : P => u • y) (h.elim g.val k.val))
