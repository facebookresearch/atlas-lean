/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ModThreeParityBias
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (S : Finset (Fin 8)) (hs : S.card = 4) :
    (∑ r : Fin 3, (boolFourierCoeff 8 (fun x =>
        (if (∑ i, if x i then (1:Fin 3) else -1)=r then (1:ℝ) else 0)-1/3) S)^2) =
      (2/3)*(3/4)^4*(1/4:ℝ)^4 := by
  simpa only [hs] using (mod_three_parity_bias 8 S).2.1
