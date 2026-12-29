/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Tests

open MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

/-- For the constant zero coloring, ports 1 and 2 of selector 0 use columns 10 and 4. -/
example : lane (fun _ => 0) 0 1 = 10 ∧ lane (fun _ => 0) 0 2 = 4 := by decide

/-- Even adjacent selectors never share an active strip. -/
example (f : ℕ → Fin 3) (i : ℕ) (k l : Fin 3) : lane f i k + 3 < lane f (i + 1) l := by
  unfold lane
  split_ifs <;> omega
