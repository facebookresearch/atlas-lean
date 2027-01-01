/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Pauses

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example : processed (fun _ : Fin 2 => 4) (fun i => i.val * 3) 4 =
    (∑ _j ∈ finished (fun _ : Fin 2 => 4) (fun i => i.val * 3) 4, 4) + 1 :=
  pause_exit (a := fun _ : Fin 2 => 4) (s := fun i => i.val * 3)
    (d := 2) (t := 4) (by decide) (by decide) (by decide) (by decide)
