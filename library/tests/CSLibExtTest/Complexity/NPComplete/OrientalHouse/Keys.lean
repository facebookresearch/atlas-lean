/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Keys

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (s : P.Stop) : ∃! t, P.key t = P.turn (P.key s) := by
  obtain ⟨t, e⟩ := P.key_bijective.2 (P.turn (P.key s))
  exact ⟨t, e, fun _ h => P.key_bijective.1 (h.trans e.symm)⟩
