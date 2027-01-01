/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.RepeatedInvertGame

/-!
# Tests for the repeated inversion game

An adversary that asks for the input it then outputs never wins, whatever the function family and
the coin budget, because the output index has been revealed.
-/

namespace Cslib.Crypto.Framework.RepeatedInvertGameTests

open Cslib.Crypto.Framework

/-- With one instance, revealing the input and outputting it at the revealed index loses. -/
example (f : (n : ℕ) → (Fin n → Bool) → List Bool) (n m : ℕ) :
    winProb (repeatedInvertGame f n 1 m fun _ _ =>
      OracleComp.query (0 : Fin 1) fun x => OracleComp.done ((0 : Fin 1), x)) = 0 := by
  simp [repeatedInvertGame, winProb, OracleComp.run, OracleComp.queries]

end Cslib.Crypto.Framework.RepeatedInvertGameTests
