/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CapacityRepresentativesMemNP
-- `List.mem_sections` reduces the representative choice to a finite search.
import Mathlib.Data.List.Sections

/-!
# CAPACITY REPRESENTATIVES NP membership tests

The tests decide an instance whose representatives reach the bound, the same sets with a bound
out of reach, and an instance whose bound is written as a non-canonical binary payload, and they
extract the verifier that NP membership provides. `feasible_iff`, `cap`, `yes` and `no` are copies
of the private declarations of the same names in the tests of
`CSLibExt.Complexity.NPComplete.CapacityRepresentativesDefs`, `yes_accepted` and `no_rejected`
adapt two of its examples, and the last example is adapted from the tests of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.CapacityRepresentativesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CapacityRepresentatives

-- Representative choices range over the sections of the list of sets.
private theorem feasible_iff (i : CapacityRepresentativesInstance) :
    CapacityRepresentativesFeasible i ↔ ∃ t ∈ i.1.sections,
      i.2.2 ≤ ∑ k ∈ Finset.range i.1.length, ∑ l ∈ (Finset.range i.1.length).filter (· ≠ k),
        capacity i (t.getD k 0) (t.getD l 0) := by
  simp only [CapacityRepresentativesFeasible, List.mem_sections]

-- The capacity matrix over the elements `0, 1, 2`: `c(1, 2) = 5` and `c(2, 1) = 1`.
private abbrev cap : List (List ℕ) := [[0, 0, 0], [0, 0, 5], [0, 1, 0]]

-- Sets `{0, 1}` and `{2}` with bound `6`: the representatives `1, 2` reach `5 + 1 = 6`.
private abbrev yes : CapacityRepresentativesInstance := ([[0, 1], [2]], cap, 6)

-- The same sets with bound `7`: the best choice reaches only `6`.
private abbrev no : CapacityRepresentativesInstance := ([[0, 1], [2]], cap, 7)

private theorem yes_accepted : capacityRepresentativesDec (bitEncode yes) = true := by
  have hw : WellFormed yes := by unfold WellFormed; decide
  have hf : CapacityRepresentativesFeasible yes :=
    ⟨[1, 2], .cons (by decide) (.cons (by decide) .nil), by decide⟩
  simp [capacityRepresentativesDec, hw, hf]

private theorem no_rejected : capacityRepresentativesDec (bitEncode no) = false := by
  have hf : ¬ CapacityRepresentativesFeasible no := by rw [feasible_iff]; decide
  simp [capacityRepresentativesDec, hf]

-- The sets and the matrix of `yes` with the bound written as the payload `00`, which is not the
-- canonical binary code of a number: the decoder reads it as `001`, least significant bit first,
-- that is, as the bound `4`.
private def yesRaw : List Bool :=
  delimit (bitEncode ([[0, 1], [2]] : List (List ℕ))) ++ (delimit (bitEncode cap) ++ [false, false])

private theorem decode_yesRaw :
    bitDecode (α := CapacityRepresentativesInstance) yesRaw = some ([[0, 1], [2]], cap, 4) := by
  rfl

private theorem yesRaw_accepted : capacityRepresentativesDec yesRaw = true := by
  have hw : WellFormed (([[0, 1], [2]], cap, 4) : CapacityRepresentativesInstance) := by
    unfold WellFormed; decide
  have hf : CapacityRepresentativesFeasible (([[0, 1], [2]], cap, 4) :
      CapacityRepresentativesInstance) :=
    ⟨[1, 2], .cons (by decide) (.cons (by decide) .nil), by decide⟩
  simp [capacityRepresentativesDec, decode_yesRaw, hw, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval yesRaw.length ∧ R (yesRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode no).length →
      R (bitEncode no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := capacityRepresentatives_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, (h _).mp yesRaw_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode no, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.CapacityRepresentativesMemNP
