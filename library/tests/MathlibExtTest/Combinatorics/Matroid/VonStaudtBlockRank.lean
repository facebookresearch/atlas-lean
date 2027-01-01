/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.VonStaudtBlockRank

/-! # Block rank in the multiplicative von Staudt construction: two extreme cases -/

namespace MathlibExtTest.Combinatorics.Matroid.VonStaudtBlockRank

open Matrix

-- With `A = B = C = I` the product `BAC` is `I`, so the block matrix has rank `2c`.
example (c : ℕ) :
    (comp (Fin 3) (Fin 3) (Fin c) (Fin c) ℚ !![-1, 0, 1; 1, -1, 0; 0, 1, -1]).rank = 2 * c :=
  (rank_vonStaudtBlock (F := ℚ) 1 1 1).2.2 (by simp)

-- With `A = B = C = 0` the matrix `BAC - I = -I` is invertible, so the rank is the full `3c`.
example (c : ℕ) :
    (comp (Fin 3) (Fin 3) (Fin c) (Fin c) ℚ !![-1, 0, 0; 0, -1, 0; 0, 0, -1]).rank = 3 * c := by
  rw [(rank_vonStaudtBlock (F := ℚ) 0 0 0).1, Matrix.mul_zero, zero_sub,
    rank_of_isUnit (-1 : Matrix (Fin c) (Fin c) ℚ) isUnit_one.neg, Fintype.card_fin]
  ring

end MathlibExtTest.Combinatorics.Matroid.VonStaudtBlockRank
