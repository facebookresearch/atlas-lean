/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.NA.MeanPayoffEmptyAlphabet

/-!
# Tests for the decision problems over the empty alphabet

A mean-payoff automaton with no letters has an empty nonemptiness answer and a universal language
at every threshold.
-/

public section

namespace CSLibExtTest.Computability.Automata.NA.MeanPayoffEmptyAlphabet

open Cslib.Automata.MeanPayoff

example (q : ℕ) (A : Automaton q 0) (mode : Mode) (ν : ℚ) :
    ¬ (A.language mode).ThresholdNonemptyAtLeast ν ∧ (A.language mode).UniversalAt ν :=
  let h := QuantitativeLanguage.decisionProblems_of_isEmpty_alphabet (A.language mode)
    (A.language mode) ν
  ⟨h.1, h.2.1⟩

end CSLibExtTest.Computability.Automata.NA.MeanPayoffEmptyAlphabet
