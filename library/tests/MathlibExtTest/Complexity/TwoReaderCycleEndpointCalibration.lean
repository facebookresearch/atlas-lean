/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoReaderCycleEndpointCalibration
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate the endpoint reports from eight-ticket and sixteen-ticket
-- edge catalogues. The two pairs of interior reader biases and the
-- two alternating edge laws differ even after normalization.
example :
    let obs := fun (w : Fin 4 → ℕ) (k : ℕ) (i : Fin 4) => ∑ j : Fin 4,
      w j*((if i=j then 16-k else 0)+(if i+1=j then k else 0))
    let x : Fin 4 → ℕ := ![3,1,3,1]; let X : Fin 4 → ℕ := ![7,1,7,1]
    (∀ i,2*obs x 2 i=obs X 4 i ∧ 2*obs x 11 i=obs X 10 i) ∧ X 0≠2*x 0 := by
  intro obs x X; refine ⟨?_,by decide⟩; intro i; fin_cases i <;> decide
