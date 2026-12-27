/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CVRPMemNP
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# CAPACITATED VEHICLE ROUTING NP membership tests

The tests decide an instance with three customers served by two routes, a well-formed instance
with a customer whose demand exceeds the capacity, and an instance with a short row of distances.
They then read the verifier of NP membership on the first two: some certificate passes for the
first, and no certificate within the polynomial bound passes for the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.CVRPMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CVRP

-- Three customers with demands `2`, `1` and `3`, the depot `3`, two vehicles of capacity `4` and
-- the length bound `19`: the routes `[0, 1]`, of length `5 + 4 + 6`, and `[2]`, of length `2 + 2`.
private abbrev threeStops : CVRPInstance :=
  (3, [2, 1, 3], [[0, 4, 7, 5], [4, 0, 3, 6], [7, 3, 0, 2], [5, 6, 2, 0]], 2, 4, 19)

private theorem threeStops_accepted : cvrpDec (bitEncode threeStops) = true := by
  simp only [cvrpDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [[0, 1], [2]], by decide, by decide, by decide, by decide,
    by decide⟩

-- Two customers; the second has demand `6`, over the capacity `5`.
private abbrev overDemand : CVRPInstance :=
  (2, [1, 6], [[0, 3, 1], [3, 0, 2], [1, 2, 0]], 2, 5, 100)

example : WellFormed overDemand := by
  unfold WellFormed
  decide

-- No route can carry the second customer, so the well-formed instance is rejected.
private theorem overDemand_rejected : cvrpDec (bitEncode overDemand) = false := by
  rw [Bool.eq_false_iff, ne_eq]
  simp only [cvrpDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨-, routes, -, -, hcov, hcap, -⟩
  obtain ⟨r, hr, h1, -⟩ := hcov 1 (by decide)
  have h6 : 6 ≤ (r.map fun c => ([1, 6] : List ℕ).getD c 0).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨1, h1, rfl⟩)
  have h5 : (r.map fun c => ([1, 6] : List ℕ).getD c 0).sum ≤ 5 := hcap r hr
  omega

-- The second row of distances has two entries instead of three.
example : cvrpDec
    (bitEncode ((2, [1, 6], [[0, 3, 1], [3, 0], [1, 2, 0]], 2, 5, 100) : CVRPInstance)) =
      false := by
  rw [Bool.eq_false_iff, ne_eq]
  simp only [cvrpDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨⟨-, -, hrows⟩, -⟩
  exact absurd (hrows [3, 0] (by simp)) (by decide)

-- The verifier that NP membership gives accepts some certificate for `threeStops`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (w : List Bool),
    w.length ≤ p.eval (bitEncode threeStops).length ∧ R (bitEncode threeStops, w) = true := by
  obtain ⟨p, R, -, hR⟩ := cvrp_mem_NP
  exact ⟨p, R, (hR _).1 threeStops_accepted⟩

-- Any verifier with the property of NP membership rejects every certificate within the bound for
-- the instance whose second customer is over capacity.
example (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (hR : ∀ x, cvrpDec x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    (w : List Bool) (hw : w.length ≤ p.eval (bitEncode overDemand).length) :
    R (bitEncode overDemand, w) = false := by
  rw [Bool.eq_false_iff]
  intro hr
  have := (hR _).2 ⟨w, hw, hr⟩
  rw [overDemand_rejected] at this
  exact Bool.false_ne_true this

end CSLibExtTest.Complexity.NPComplete.CVRPMemNP
