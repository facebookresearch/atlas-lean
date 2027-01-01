/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Lanes

open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

example : ((lanes 24 11 23 5).stack (lanes 24 23 11 5)).Drives
    (fun a : List Bool => a.length = 5) (wires 24 11) (wires 24 11) :=
  (lanes_drive (by decide) 23 5).stack (lanes_drive (by decide) 11 5)
    rfl id (fun _ h => h) (fun _ _ => rfl)

example : ((lanes 64 32 32 0).copies 12).Drives
    (fun a : List Bool => a.length = 0) (wires 64 32) (wires 64 32) :=
  (lanes_drive (by decide) 32 0).copies 12

example : (lanes 24 11 23 5).width = 120 := by decide
