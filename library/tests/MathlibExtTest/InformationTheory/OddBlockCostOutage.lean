/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OddBlockCostOutage
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- Eight messages use all three-bit inputs. Even a decoder reading all six received
-- bits cannot count more than 32 joint successes among the 64 equally weighted trials.
example : let Z := Fin 3 → Bool
    let hits := fun dec : Z → Z → Z => ∑ m : Z, (univ.filter fun z : Z =>
      (univ.filter fun i => z i = true).card ≤ 1 ∧ dec m z = m).card
    IsGreatest (Set.range hits) 32 := by
  intro Z hits
  have h := odd_block_cost_outage (A := Bool) (M := Fin 3 → Bool) 1 id
  have size : Fintype.card (Fin 3 → Bool) * 2^(2*1+1) = 64 := by decide
  obtain ⟨d, e⟩ := h.2 Function.injective_id
  change 2 * hits d = _ at e; rw [size] at e
  refine ⟨⟨d, by omega⟩, ?_⟩
  rintro _ ⟨g,rfl⟩; have b := h.1 g
  change 2 * hits g ≤ _ at b; rw [size] at b; omega
