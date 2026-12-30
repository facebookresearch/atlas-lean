/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Raw

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (x : P.Corner) : ¬P.coreAt x.1.val x.2 (fun _ _ _ _ _ => False) := by
  rintro ⟨_, _, _, _, _, _, bad⟩
  exact bad
