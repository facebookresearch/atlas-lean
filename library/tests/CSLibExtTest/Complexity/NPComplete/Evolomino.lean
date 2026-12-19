/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.Evolomino
import CSLibExt.Computability.Complexity.CookLevin.Hardness

/-! # The original statement and the two parts of NP-completeness for EVOLOMINO -/

namespace CSLibExtTest.Complexity.NPComplete.Evolomino

open MetaMathlibExt.Complexity.NPComplete.Evolomino
open Cslib.Complexity

example :
    evolominoDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L evolominoDec :=
  evolomino_npComplete

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧ ∀ x, evolominoDec x ↔ ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) :=
  evolomino_npComplete.1

example : PolyManyOneRed DenseSAT.denseSatDec evolominoDec :=
  evolomino_npComplete.2 _ CookLevin.Hardness.denseSatDec_npComplete.1

end CSLibExtTest.Complexity.NPComplete.Evolomino
