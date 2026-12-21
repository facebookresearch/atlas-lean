/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LTLEventuallySatisfiabilityLtlEventuallySatisfiabilityMemNP

/-!
# Certificate tests for LTL(F) satisfiability
-/

namespace MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability

open MetaMathlibExt.BitstringEncoding Cslib.LTL

private abbrev enc (tokens : List ℕ) := bitEncode tokens

-- The initial state lacks the atom, which becomes true one step later.
private theorem delayed : ltlEventuallySatisfiabilityDec (enc [3, 1, 3, 2, 0]) = true := by
  simp only [ltlEventuallySatisfiabilityDec, enc, bitDecode_bitEncode, decide_eq_true_eq]
  let w : Cslib.ωSequence (Set ℕ) := ⟨fun t => {a | a < t}⟩
  refine ⟨by unfold WellFormed; decide, .and (.not (.atom 0)) (.eventually (.atom 0)),
    rfl, w, ?_⟩
  rw [Word.Satisfies.and_iff, Word.Satisfies.not_iff, Word.Satisfies.atom_iff,
    Word.Satisfies.eventually_iff]
  refine ⟨Nat.lt_irrefl 0, 1, ?_⟩
  rw [Word.satisfiesAt_atom]
  exact Nat.zero_lt_one

private theorem contradictionRejected :
    ltlEventuallySatisfiabilityDec (enc [3, 2, 3, 2, 1, 0]) = false := by
  have hn : ¬ LTLEventuallySatisfiabilityFeasible [3, 2, 3, 2, 1, 0] := by
    rintro ⟨f, hp, w, hw⟩
    let a : Formula ℕ := .eventually (.atom 0)
    have he : .and a (.not a) = f := Option.some.inj hp
    rw [← he, Word.Satisfies.and_iff, Word.Satisfies.not_iff] at hw
    exact hw.2 hw.1
  simp [ltlEventuallySatisfiabilityDec, enc, hn]

-- One verifier and one polynomial work for the positive instance, a contradiction,
-- an operator with a missing operand, and a truncated encoding.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime V ∧
    (∃ w, w.length ≤ p.eval (enc [3, 1, 3, 2, 0]).length ∧
      V (enc [3, 1, 3, 2, 0], w) = true) ∧
    ∀ x ∈ [enc [3, 2, 3, 2, 1, 0], enc [3, 0], [true]], ∀ w : List Bool,
      w.length ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, hV, h⟩ := ltlEventuallySatisfiability_mem_NP
  refine ⟨p, V, hV, (h _).mp delayed, ?_⟩
  intro x hx w hw
  have hn : ltlEventuallySatisfiabilityDec x = false := by
    have hm : ¬WellFormed [3, 0] := by unfold WellFormed; decide
    have ht : bitDecode (α := List ℕ) [true] = none := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact contradictionRejected
    · simp [ltlEventuallySatisfiabilityDec, enc, hm]
    · simp [ltlEventuallySatisfiabilityDec, ht]
  exact Bool.eq_false_iff.mpr fun he => Bool.false_ne_true (hn.symm.trans
    ((h x).mpr ⟨w, hw, he⟩))

end MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability
