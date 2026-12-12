/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SaturatedSmoothRelationsForTheCattlePellUnit

example :
    let ab : Fin 8 → ℤ × ℤ :=
      ![(2156, 1), (2162, 1), (2175, 1), (2184, 1), (2187, 1), (4341, 2), (4351, 2),
        (4389, 2)]
    let p : Fin 5 → ℕ := ![5, 13, 17, 23, 31];
    let r : Fin 5 → ℤ := ![2, 4, 3, 2, 14]
    let A : Matrix (Fin 5) (Fin 8) ℤ := fun i j ↦
      let a := (ab j).1;
      let b := (ab j).2;
      let e : ℤ := (a ^ 2 - 4729494 * b ^ 2).natAbs.factorization (p i);
      if a ≡ b * r i [ZMOD (p i : ℤ)] then e else -e
    Nat.card { v : Fin 8 → ZMod 10 // (A.map (Int.castRingHom (ZMod 10))).mulVec v = 0 } =
      2000 :=
  (MetaMathlibExt.saturated_smooth_relations_for_the_cattle_pell_unit 10 (by decide)).2.2.2.1.trans
    (by decide)
