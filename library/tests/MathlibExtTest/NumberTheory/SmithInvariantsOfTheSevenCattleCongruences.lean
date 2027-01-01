/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmithInvariantsOfTheSevenCattleCongruences

example :
    let A : Matrix (Fin 7) (Fin 8) ℤ :=
      Matrix.of
        ![![6, -5, 0, -6, 0, 0, 0, 0], ![0, 20, -9, -20, 0, 0, 0, 0],
          ![-13, 0, 42, -42, 0, 0, 0, 0], ![0, -7, 0, 0, 12, -7, 0, 0],
          ![0, 0, -9, 0, 0, 20, -9, 0], ![0, 0, 0, -11, 0, 0, 30, -11],
          ![-13, 0, 0, 0, -13, 0, 0, 42]]
    Nat.card { v : Fin 8 → ZMod 63 // (A.map (Int.castRingHom (ZMod 63))).mulVec v = 0 } =
      3969 ∧ Nat.card { v : Fin 8 → ZMod 63 // ∃ z : Fin 8 → ℤ, A.mulVec z = 0 ∧
        v = fun i ↦ (z i : ZMod 63) } = 63 := by
  let h := MetaMathlibExt.smith_invariants_of_the_seven_cattle_congruences 63 (by decide)
  exact ⟨h.2.2.1.trans (by decide), h.2.2.2.1⟩
