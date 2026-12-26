/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Square

/-! The symmetric square has reverse readings with the same second-type letters. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example {G : Type} [Group G] {t u w : G} (ht : t⁻¹ = t) (hw : w⁻¹ = w) (hu : u⁻¹ ≠ u) :
    Reverses u w u⁻¹ t u⁻¹ t u w :=
  Choices.inverse (t := t) (w := w) (u := u) (v := u⁻¹) ⟨hu, .inr ⟨hw, rfl⟩⟩
    ht .startU .startV rfl
