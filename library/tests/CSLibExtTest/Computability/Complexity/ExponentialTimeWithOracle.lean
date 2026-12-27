/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.ExponentialTimeWithOracle
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# Tests for exponential time with an oracle
-/

namespace CSLibExtTest.Computability.Complexity.ExponentialTimeWithOracle

open Cslib.KortenHardTruthTableWanted Cslib.Complexity.Classes
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.ComplexityTheory

-- Membership unfolds to the oracle computation.
example (O L : List Bool → Bool) :
    L ∈ EWithOracle O ↔ ∃ c : ℕ,
      ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
      ∃ final : List Bool × List (List Bool × Bool) → Bool,
      IsPolyTime nextQ ∧ IsPolyTime final ∧
      ∀ x : List Bool, L x ↔
        evalOracle (2 ^ (c * x.length)) nextQ final O x (2 ^ (c * x.length)) [] = true :=
  Iff.rfl

-- A computation whose final decision ignores the history returns that decision.
private theorem evalOracle_of_final_const {cap : ℕ}
    {nextQ : List Bool × List (List Bool × Bool) → List Bool} {O : List Bool → Bool}
    {x : List Bool} (b : Bool) :
    ∀ fuel hist, evalOracle cap nextQ (fun _ => b) O x fuel hist = b
  | 0, _ => rfl
  | fuel + 1, hist => by
    simp only [evalOracle]
    split_ifs
    · exact evalOracle_of_final_const b fuel _
    · rfl

-- For every oracle, the class contains both constant decision problems.
example (O : List Bool → Bool) (b : Bool) : (fun _ => b) ∈ EWithOracle O :=
  ⟨0, fun _ => [], fun _ => b, PolyRaw.isPolyTime (PolyRaw.const []),
    PolyRaw.isPolyTime (PolyRaw.const b), fun x => by rw [evalOracle_of_final_const]⟩

end CSLibExtTest.Computability.Complexity.ExponentialTimeWithOracle
