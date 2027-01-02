/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.HubOrder

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Net

example {A T : Type} (N : Net A) (n : T → ℕ) (idx : (Σ t, Fin (n t)) ≃ A) (a : A) :
    (N.numbering n idx).symm (a, .east) = ⟨.inr (N.sig.symm a, true), (1 : Fin 2)⟩ := rfl
