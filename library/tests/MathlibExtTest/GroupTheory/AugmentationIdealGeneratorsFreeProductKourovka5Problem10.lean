/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AugmentationIdealGeneratorsFreeProductKourovka5Problem10
import Mathlib.Tactic.Push

/-!
# Tests for failure of augmentation ideal rank additivity

The universal identity is impossible, and therefore some finitely generated pair violates it.
-/

open MathlibExt.GroupTheory.AugmentationIdealGeneratorsFreeProductKourovka5Problem10Wanted
open MathlibExt.GroupTheory.GroupRingRightIdealShared

example (h : augmentationIdealRankAdditive) : False :=
  augmentationIdealRankAdditive_refuted h

example : ∃ (H K : Type) (_ : Group H) (_ : Group K) (_ : Group.FG H) (_ : Group.FG K),
    (augmentationRightIdeal (Set.univ : Set (Monoid.Coprod H K))).spanFinrank ≠
      (augmentationRightIdeal
        (Set.range (Monoid.Coprod.inl : H →* Monoid.Coprod H K))).spanFinrank +
      (augmentationRightIdeal
        (Set.range (Monoid.Coprod.inr : K →* Monoid.Coprod H K))).spanFinrank := by
  classical
  have h := augmentationIdealRankAdditive_refuted
  unfold augmentationIdealRankAdditive at h
  push Not at h
  obtain ⟨H, K, hH, hK, hfgH, hfgK, hne⟩ := h
  exact ⟨H, K, hH, hK, hfgH, hfgK, hne⟩
