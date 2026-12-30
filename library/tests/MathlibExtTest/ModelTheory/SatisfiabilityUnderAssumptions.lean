/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.SatisfiabilityUnderAssumptions

namespace MathlibExtTest.ModelTheory.SatisfiabilityUnderAssumptions

open MathlibExt.ModelTheory.ManySorted SMTContext

-- A one-model background theory with a Boolean constant defined to be true.
private def sig : Signature.{0, 0, 0} where
  S := Unit
  Func _ _ := Empty
  Rel _ := Empty

private def model : Structure.{0, 0, 0, 0} sig where
  carrier _ := Bool
  nonempty _ := ⟨true⟩
  func f := nomatch f
  rel r := nomatch r

private def theory : BackgroundTheory sig := ⟨{model}, model, Set.mem_singleton _⟩

private def fixed : SMTContext theory.models Unit :=
  ofBackgroundTheory theory ∅ (fun _ _ => true)

example : fixed.SatisfiableUnder [((), true), ((), true)] := by
  rw [fixed, satisfiableUnder_ofBackgroundTheory_iff]
  exact ⟨model, Set.mem_singleton _, by simp⟩

example : ¬ fixed.SatisfiableUnder [((), false)] := by
  simp [fixed, satisfiableUnder_ofBackgroundTheory_iff]

-- A single negation is consistent with the disjunction.
example : disjunctionContext.SatisfiableUnder [(0, false)] :=
  ⟨fun i => i == 1, by simp [disjunctionContext], by simp [disjunctionContext]⟩

example : disjunctionContext.CheckSatAssuming [(0, true), (0, false)] .unsat disjunctionContext := by
  refine ⟨rfl, ?_⟩
  rintro ⟨v, _, h⟩
  have hp : v 0 = true := h (0, true) (by simp)
  have hn : v 0 = false := h (0, false) (by simp)
  exact Bool.false_ne_true (hn.symm.trans hp)

example : ¬ disjunctionContext.CheckSatAssuming [(0, false), (1, false)] .sat disjunctionContext :=
  (checkSatAssuming_unsat_iff_not_sat _ _).mp disjunction_unsat_then_sat.1

-- An inconclusive reply is compatible with both queries in the example.
example : disjunctionContext.CheckSatAssuming [(0, false), (1, false)] .unknown disjunctionContext ∧
    disjunctionContext.CheckSatAssuming [] .unknown disjunctionContext := by
  simp [checkSatAssuming_unknown_iff]

example : ¬ disjunctionContext.CheckSatAssuming [] .unsat disjunctionContext :=
  fun h => (checkSatAssuming_unsat_iff_not_sat _ _).mp h disjunction_unsat_then_sat.2

-- Even an inconclusive reply cannot drop an assertion.
example : ¬ disjunctionContext.CheckSatAssuming [] .unknown
    { disjunctionContext with assertions := ∅ } := by
  intro h
  have e := congrArg SMTContext.assertions ((checkSatAssuming_unknown_iff _ _ _).mp h)
  simp [disjunctionContext] at e

end MathlibExtTest.ModelTheory.SatisfiabilityUnderAssumptions
