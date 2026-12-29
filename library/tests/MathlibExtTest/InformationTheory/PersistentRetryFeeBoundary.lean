/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PersistentRetryFeeBoundary
import Mathlib.Tactic

open InformationTheory Set

-- At a four-attempt deadline the tie weight is 11/21; leaving three attempts is not optimal.
example : let m:=fun k : ℕ=>(11/21:ℝ)*(6/7)^k+(1-11/21:ℝ)*(3/7)^k
    let fee:=fun j : ℕ=>m 4/m (4-j)-m j
    ∀ j : ℕ,0<j → j<4 → ((∀ k : ℕ,0<k → k<4 → fee k≤fee j) ↔ j=1 ∨ j=2) := by
  intro m fee j jp ju; have law:=(persistent_retry_fee_boundary 2 (by decide) (11/21)
    (by constructor <;> norm_num)).2 j jp ju
  convert law using 1; norm_num [m,fee]
