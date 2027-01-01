/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.AlonBoppanaMonotoneClique
import CSLibExt.Computability.Complexity.RazborovMonotoneClique

/-! # Tests for clique size and the Alon–Boppana lower bound -/

namespace CSLibExtTest.Complexity.KeyTheorems.AlonBoppanaMonotoneClique

open Cslib.Complexity.Classes MetaMathlibExt.Complexity.KeyTheorems.RazborovMonotoneClique

example (n : ℕ) (x : List Bool) : cliqueOfSize n (n / 3) x ↔ cliqueHolds n x := Iff.rfl

-- A singleton does not need a loop, even when the matrix is empty.
example : cliqueOfSize 1 1 [] := ⟨{0}, by simp, by simp, by simp⟩

-- The entry at offset 1 cannot stand in for the missing reverse edge at offset 2.
example : ¬ cliqueOfSize 2 2 [false, true] := by
  rintro ⟨S, hc, hb, he⟩
  have hS : S = Finset.range 2 := Finset.eq_of_subset_of_card_le
    (fun v hv => Finset.mem_range.mpr (hb v hv)) (by simp [hc])
  subst S
  exact Bool.noConfusion (he 1 (by decide) 0 (by decide) (by decide))

-- The same witnesses work when the vertex count is increased beyond the threshold.
example : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ C : List (ACGate (n * n)),
    WellFormedCircuit C → IsMonotoneCircuit C →
    (∀ x : List Bool, x.length = n * n →
      ((circuitEval C (fun i => x.getD (i : ℕ) false)).getLast? = some true ↔
        cliqueOfSize n ⌊((n : ℝ) / (8 * Real.logb 2 n)) ^ ((2 : ℝ) / 3)⌋₊ x)) →
    1 < C.length := by
  obtain ⟨c, hc, n₀, h⟩ := alon_boppana_monotone_clique
  refine ⟨max n₀ 2, fun n hn C hw hm he => ?_⟩
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from (le_max_right n₀ 2).trans hn)
  have hl := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hn'
  have hpos : 0 < c * ((n : ℝ) / Real.logb 2 n) ^ ((1 : ℝ) / 3) := by positivity
  exact_mod_cast (Real.one_lt_exp_iff.mpr hpos).trans_le (h n ((le_max_left ..).trans hn) C hw hm he)

end CSLibExtTest.Complexity.KeyTheorems.AlonBoppanaMonotoneClique
