/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Kolmogorov.Solomonoff.Universal

open Cslib.Solomonoff

example : ∃ U : Machine Bool, ∀ T : Machine Bool, ∃ q : List Bool,
    ∀ p x, writes U (q ++ p) x ↔ writes T p x :=
  exists_universal Bool

example : ∃ U : Machine Bool, ∃ q : List Bool, ∀ p, writes U (q ++ p) [true, true] := by
  obtain ⟨U, hu⟩ := exists_universal Bool
  let T : Machine Bool := ⟨0, fun _ => (false, some true, 0, 0), .const _⟩
  obtain ⟨q, h⟩ := hu T
  exact ⟨U, q, fun p => (h p _).mpr ⟨2, List.prefix_refl _⟩⟩
