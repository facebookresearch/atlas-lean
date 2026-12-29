/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.SmallDNF.Switch

open Cslib.Complexity.Classes.SmallDNF Finset

example (f : (Fin 3 → Bool) → Bool) (x : Fin 3 → Bool) : Cover f (cube {0, 2} x) 4 := by
  have h := cover_table f {0, 2} x
  rwa [show #({0, 2} : Finset (Fin 3)) = 2 by decide] at h

example (x : Fin 1 → Bool) : Cover (fun _ => true) (cube ∅ x) 2 := by
  apply switch (k := 0) (w := 1) (b := 0) (L := 1) (fun _ _ _ => true) (by decide) rfl
  · exact fun _ _ => ⟨false, fun _ _ h => by contradiction⟩
  · exact fun _ _ _ _ _ => cover_constant fun _ _ => rfl
