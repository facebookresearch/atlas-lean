/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.FreeStalk

/-!
# Stalks of finite locally free sheaves

Obtain a finite basis of the stalk without fixing a global rank.
-/

open AlgebraicGeometry Scheme.Modules

example {X : Scheme} (M : X.Modules) (x : X)
    (h : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) M)
    (k : SheafOfModules.IsFiniteType (R := X.ringCatSheaf) M) :
    ∃ n : ℕ, Nonempty (Module.Basis (Fin n) (X.presheaf.stalk x) ((stalk x).obj M)) := by
  have := free_stalk M x h
  have := finite_stalk M x k
  exact ⟨_, ⟨Module.finBasis _ _⟩⟩
