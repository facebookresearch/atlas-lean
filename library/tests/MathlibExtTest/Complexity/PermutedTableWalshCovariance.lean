/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PermutedTableWalshCovariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Equiv

example {n : ℕ} (hn : 0 < n) (f : BoolCube n → ℝ) (S T : Finset (Fin n)) (hS : S.Nonempty)
    (hT : T.Nonempty) (ne : S ≠ T) :
    (𝔼 π : Perm (BoolCube n), boolFourierCoeff n (fun x => f (π x)) S *
      boolFourierCoeff n (fun x => f (π x)) T)=0 := by
  simpa [ne] using (permuted_table_walsh_covariance hn f).2.2 S T hS hT
