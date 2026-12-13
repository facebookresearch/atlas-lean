/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityAgreementThinningBands
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count thinning tickets directly for two strictly positive original
-- rosters, discarding odd losses. Their miss odds lie on opposite sides
-- of the impossible band. Compare conditional frequencies by products.
example :
    let p : Fin 5 → ℕ := ![23,42,126,18,27]; let q : Fin 5 → ℕ := ![17,18,84,147,343]
    let read := fun (p : Fin 5 → ℕ) (miss keep k : ℕ) => ∑ i : Fin 5, if k ≤ i.val ∧ (i.val-k)%2=0
      then p i*i.val.choose k*miss^(i.val-k)*keep^k*(miss+keep)^(4-i.val) else 0
    let target : Fin 5 → ℕ := ![7,6,12,1,1]
    ∀ k : Fin 5,read p 1 2 k.val=target k*read p 1 2 4 ∧ read q 4 3 k.val=target k*read q 4 3 4 := by
  intro p q read target k; fin_cases k <;> decide
