/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Lift

/-! Test both direction weights when the odd factor is one. -/

open MathlibExt.Combinatorics.ErdosLovaszCoverFamily

example {P : ℕ} (hp : P.Prime) (hP : 10000 ≤ P) : Nonempty (Blocks P 1) :=
  exists_blocks (M := 1) hp hP (by decide) (by decide) (.inl rfl)

example {P : ℕ} (hp : P.Prime) (hP : 10000 ≤ P) : Nonempty (Blocks P 16) :=
  exists_blocks (M := 1) hp hP (by decide) (by decide) (.inr rfl)
