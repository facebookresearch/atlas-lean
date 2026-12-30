/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Ranks

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- With every block active the filler condition adds no obligations.
example {B : Type} (s : Seams B) : ContourTransfer.Filler s (fun _ => True) (fun _ => 0) := by
  intro b h
  exact (h trivial).elim
