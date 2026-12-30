/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.ZobristHashing
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Defs

/-!
# Tests for Zobrist hashing

Three features and keys of two bits under exclusive or, so $64$ tables, counted by `decide`.

* The positions $\{0\}$ and $\{1, 2\}$ collide under $16 = 64/4$ tables, as `card_collision`
  says.
* The hashes of $\{0\}$ and $\{0, 1\}$ are $(1, 0)$ and $(0, 1)$ under $4 = 64/16$ tables, as
  `card_pair` says for every pair of values.
* The hash is not three-wise independent: for $S_1 = \{0, 1\}$, $S_2 = \{1, 2\}$ and
  $S_3 = S_1 \mathbin{\triangle} S_2 = \{0, 2\}$, the hash of $S_3$ is the XOR of the hashes of
  $S_1$ and $S_2$ under every table, so no table gives the hashes $0$, $0$ and a nonzero value.
* The theorems `card_collision`, `zobrist_symmDiff` and `isUniversalOn` applied to these positions.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.DataStructures.ZobristHashing

open Finset Cslib.Algorithms.Lean.ZobristHashing

-- Keys of two bits under exclusive or.
private abbrev Key := Fin 2 → ZMod 2

-- Sixteen of the 64 tables make the positions {0} and {1, 2} collide.
example : #{k : Fin 3 → Key | zobrist k {0} = zobrist k {1, 2}} = 16 := by
  decide

-- This pair of hash values of {0} and {0, 1} comes from 4 of the 64 tables.
example : #{k : Fin 3 → Key | zobrist k {0} = ![1, 0] ∧ zobrist k {0, 1} = ![0, 1]} = 4 := by
  decide

-- The hash of {0, 2}, the symmetric difference of {0, 1} and {1, 2}, is the XOR of theirs.
example : ∀ k : Fin 3 → Key, zobrist k {0, 2} = zobrist k {0, 1} + zobrist k {1, 2} := by
  decide

-- So no table gives these three positions the hashes 0, 0 and a nonzero value.
example : #{k : Fin 3 → Key | zobrist k {0, 1} = 0 ∧ zobrist k {1, 2} = 0 ∧
    zobrist k {0, 2} = ![1, 0]} = 0 := by
  decide

-- The general count of collisions for these positions.
example : #{k : Fin 3 → Key | zobrist k {0} = zobrist k {1, 2}} * 4 = 4 ^ 3 := by
  have h := card_collision (G := Key) (show ({0} : Finset (Fin 3)) ≠ {1, 2} by decide)
  simpa using h

-- The general symmetric-difference identity with exclusive or.
example (k : Fin 3 → Key) : zobrist k (symmDiff {0, 1} {1, 2}) =
    zobrist k {0, 1} + zobrist k {1, 2} :=
  zobrist_symmDiff (fun x => by ext i; exact CharTwo.add_self_eq_zero (x i)) k _ _

-- Through any bijection with the numbers below 4, the hashes form a universal family.
example (e : Key ≃ Fin (Fintype.card Key)) :
    Cslib.Algorithms.Lean.UniversalHashing.IsUniversalOn (univ : Finset (Fin 3 → Key))
      fun k S => e (zobrist k S) :=
  isUniversalOn e

end CSLibExtTest.Algorithms.Lean.DataStructures.ZobristHashing
