/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.SmallDNF.Compression

open Cslib.Complexity.Classes.SmallDNF Finset

example (x : Fin 3 → Bool) :
    #(outputs (Batch (fun _ => {1, 2})) 1 x) ≤ 16 := by
  simpa using card_batch (n := 3) (w := 2) (fun _ => {1, 2}) (by intro; decide) 1 x

example (x : Fin 1 → Bool) :
    #(outputs (Path (k := 0) (fun _ _ _ => {0}) 1) 1 x) ≤ 256 := by
  simpa using card_path (n := 1) (k := 0) (w := 1) (fun _ _ _ => {0})
    (by intros; simp) 1 1 x
