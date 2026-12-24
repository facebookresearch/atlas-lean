/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.SampledPrimeProduct

open Finset ComplexityTheory.SampledPrimeProduct

-- The noninjective seed map has two tapes for 5 and just one for 7.
private def sample (s : Fin 3) : ℕ := if s = 2 then 7 else 5
private theorem prime_sample (s : Fin 3) : (sample s).Prime := by revert s; decide
private def countSeeds (y : ℕ) := (univ.filter (fun s ↦ product sample s = y)).card

#guard countSeeds 25 = 4 && countSeeds 49 = 1
#guard countSeeds 35 = 4 && countSeeds 55 = 0
#guard certificate sample (fun _ ↦ some (2, 1)) 35 = some (5, 7)
#guard certificate sample (fun _ ↦ some (1, 0)) 35 = none
#guard certificate sample (fun _ ↦ none) 35 = none

-- At three bits, 5·7 has only the two prime pairs, even without testing the input for primality.
#guard ((univ : Finset (Fin 8 × Fin 8)).filter (fun s ↦ s.1.val * s.2.val = 35)).card = 2
-- For 2·3 the width permits the additional trivial pair (1,6) and its reverse.
#guard ((univ : Finset (Fin 8 × Fin 8)).filter (fun s ↦ s.1.val * s.2.val = 6)).card = 4

example (u v : Fin 8) (h : u.val * v.val = 35) : (u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 5) :=
  (bounded_factors (n := 3) 5 7 u v (by decide) (by decide) (by decide)).mp h

example : countSeeds 35 = 2 * 2 * 1 := by
  have hc := fiber_card sample prime_sample (p := 5) (q := 7) (by decide) (by decide)
  exact hc.trans (by decide)
