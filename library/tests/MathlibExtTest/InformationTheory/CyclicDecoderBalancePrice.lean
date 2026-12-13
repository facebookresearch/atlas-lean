/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicDecoderBalancePrice
import Mathlib.Tactic

open InformationTheory Finset

-- At prior (1/2,1/3,1/6) unrestricted decoding guarantees 19/30, rather
-- than the half-success ceiling for balanced decoding.
example : let ok := fun K : Fin 3 → Fin 3 → ℝ => (∀ i j,0≤K i j) ∧ ∀ i,(∑ j,K i j)=1
    let W := fun K : Fin 3 → Fin 3 → ℝ => min ((1/2)*K 0 0+(1/3)*K 1 1+(1/6)*K 2 2)
      ((1/2)*K 1 0+(1/3)*K 2 1+(1/6)*K 0 2)
    IsGreatest {v : ℝ | ∃ K,ok K ∧ v=W K} (19/30) := by
  intro ok W
  have h := (cyclic_decoder_balance_price (1/2) (1/3) (1/6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1
  convert h using 1; norm_num
