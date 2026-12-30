/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.WitnessSize

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open BitstringEncoding

example (p : ℕ → ℕ × ℕ) : (bitEncode (witness p [])).length ≤ 0 :=
  witness_length (m := 0) (es := []) (by simp [Listed])

example : (bitEncode (witness (fun a => (a,0)) [(0,1)])).length ≤ 45 :=
  witness_length (m := 2) (es := [(0,1)]) (by simp [Listed])

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
