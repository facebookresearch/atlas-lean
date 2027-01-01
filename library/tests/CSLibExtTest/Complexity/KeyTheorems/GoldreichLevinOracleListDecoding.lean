/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.GoldreichLevinOracleListDecoding

open Cslib.GoldreichLevinOracleListDecodingWanted

-- Queries have exactly the declared width, and the first list bit is coordinate zero.
example : queryOracle (fun x : Fin 2 → Bool => x 0) [true, false] = true := rfl
example : queryOracle (fun _ : Fin 2 → Bool => true) [true] = false := rfl

-- Two complete blocks are kept in order; the trailing bit is not a third candidate.
example : (decodeCandidates 2 [false, true, true, false, true]).map List.ofFn =
    [[false, true], [true, false]] := by decide
example : (decodeCandidates 0 [true]).map List.ofFn = [[]] := rfl

-- In a one-query run the final function can use the answer recorded in the history.
example : (glList (fun _ => [true]) (fun p => p.2.map Prod.snd)
    (fun x : Fin 1 → Bool => x 0) [false] [true, true] 1 1 []).map List.ofFn = [[true]] := rfl

-- A nonlinear two-bit oracle agrees with both the zero word and the first coordinate
-- parity at exactly three positions out of four. Equality at the threshold counts.
example : isHeavy (fun r : Fin 2 → Bool => r 0 && r 1) 4 (fun _ => false) ∧
    isHeavy (fun r : Fin 2 → Bool => r 0 && r 1) 4 (fun i => decide (i = 0)) := by
  have card (p : (Fin 2 → Bool) → Prop) [DecidablePred p] :
      Set.ncard {r | p r} = (Finset.univ.filter p).card := by
    rw [show {r | p r} = (↑(Finset.univ.filter p) : Set _) by ext; simp, Set.ncard_coe_finset]
  unfold isHeavy
  rw [card, card]
  decide +kernel
