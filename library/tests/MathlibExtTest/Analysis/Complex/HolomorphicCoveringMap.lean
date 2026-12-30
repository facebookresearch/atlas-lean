/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Convex
import MathlibExt.Analysis.Complex.HolomorphicCoveringMap

open MetaMathlibExt MathlibExt.Analysis.Complex.HolomorphicCoveringMap
open MathlibExt.Analysis.HaymanProblem694SourceFormulationWanted

-- The identity of `ℂ` is a holomorphic covering map of `ℂ` onto itself, with one sheet.
example : IsHolomorphicCoveringMap id Set.univ Set.univ := by
  refine ⟨isOpen_univ, isOpen_univ, differentiableOn_id, Set.image_univ_of_surjective
    Function.surjective_id, fun b _ => ⟨Set.univ, isOpen_univ, Set.mem_univ b, subset_rfl,
    {Set.univ}, Set.pairwiseDisjoint_singleton _ _, by simp, ?_⟩⟩
  rintro S rfl
  exact ⟨isConnected_univ, isOpen_univ, isOpen_univ, differentiableOn_id, Set.injOn_id _,
    Set.image_univ_of_surjective Function.surjective_id, id, differentiableOn_id,
    Set.bijOn_id _, fun _ _ => rfl, fun _ _ => rfl⟩

-- A universal cover has a nonempty (connected) cover, so the empty set covers nothing.
example (p : ℂ → ℂ) (B : Set ℂ) : ¬ IsHolomorphicUniversalCover p ∅ B :=
  fun h => h.2.1.2.nonempty.ne_empty rfl
