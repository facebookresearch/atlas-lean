/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Reversal

/-! Reversing a valid labeled order does not require row sorting or flipping entries. -/

namespace Cslib.Algorithms.Lean.ConsecutiveOnes.TestsReversal

example (A : Fin 2 → Fin 5 → Bool) (σ : Equiv.Perm (Fin 5)) (h : Accepts A σ) :
    Accepts A (flip σ) := (accepts_flip A σ).mpr h

end Cslib.Algorithms.Lean.ConsecutiveOnes.TestsReversal
