/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.CarterWegmanPairwise
import CSLibExtTest.Crypto.SymmetricKey.CarterWegmanTests

/-!
# Tests for randomized pairwise prediction
-/

namespace Cslib.Crypto.CarterWegman.Tests

open Cslib.Crypto.Framework (winProb)
open Cslib.Probability.PMF (uniformOfFintype)

-- Both stages use the same random field element. The guess also uses the revealed tag.
open Classical in
example {F : Type*} [Field F] [Fintype F] (coins : PMF F) :
    winProb (coins.bind fun r => (uniformOfFintype (F × F)).map fun key =>
      decide (r + 1 ≠ r ∧ key.1 * (r + 1) + key.2 = key.1 * r + key.2 + r)) ≤
      1 / Fintype.card F := by
  exact mul_isDifferenceUnpredictable.winProb_padHash_le coins id fun r t => (r + 1, t + r)

-- Repeating the only message loses even with the right tag.
example {R : Type*} (coins : PMF R) :
    winProb (coins.bind fun _ => (uniformOfFintype (Unit × ZMod 2)).map fun key =>
      decide (() ≠ () ∧ 0 + key.2 = 0 + key.2)) = 0 := by
  refine le_antisymm ?_ (Framework.winProb_nonneg _)
  simpa only [padHash, ne_eq, not_true_eq_false, false_and, decide_false] using
    unit_isDifferenceUnpredictable_zero.winProb_padHash_le coins (fun _ => ()) (fun _ t => ((), t))

end Cslib.Crypto.CarterWegman.Tests
