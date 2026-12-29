/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.PublicKey.Lattice.LweSamplingFromFairCoins
import Mathlib.Tactic.Linter.Lint

open Cslib.Crypto.PublicKey.Lattice
open Cslib.Probability.PMF (uniformOfFintype)

-- The low bit is first; the same word is reduced differently at a non-dyadic modulus.
example : binaryFromCoins 3 ![0, 1, 1] = 6 := by decide
example : residueFromCoins 5 3 ![0, 1, 1] = 1 := by decide
example : residueFromCoins 1 0 Fin.elim0 = 0 := Subsingleton.elim _ _

-- Of the four two-bit words, both zero and three reduce to zero modulo three.
example : (Finset.univ.filter (fun b : Fin 2 → Fin 2 => residueFromCoins 3 2 b = 0)).card = 2 := by
  decide

-- Switching the two bit blocks reverses the sign of the integer noise.
example : errorFromCoins 1 (fun ij => if ij.1 = 0 then 1 else 0) = 1 := by decide
example : errorFromCoins 1 (fun ij => if ij.1 = 1 then 1 else 0) = -1 := by decide

-- The theorem includes the empty tape and the trivial residue ring.
example : (uniformOfFintype (Fin 0 → Fin 2)).map (residueFromCoins 1 0) =
    uniformOfFintype (ZMod 1) := (lweSamplingFromFairCoins 0 0 0 1 1 0).1

#print axioms Cslib.Crypto.PublicKey.Lattice.lweSamplingFromFairCoins

#lint only unusedArguments in CSLibExt.Crypto.PublicKey.Lattice.LweSamplingFromFairCoins
