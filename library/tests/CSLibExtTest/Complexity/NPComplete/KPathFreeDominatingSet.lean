/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KPathFreeDominatingSet
import CSLibExt.Computability.Complexity.Basic

/-! # Tests for the NP-completeness of directed k-PATH-FREE DOMINATING SET -/

namespace MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet

open Cslib.Complexity

example : ∀ k : ℕ, 2 ≤ k → NPComplete (kPathFreeDominatingSetDec k) :=
  kPathFreeDominatingSet_npComplete

example (k : ℕ) (hk : 2 ≤ k) :
    kPathFreeDominatingSetDec k ∈ NP ∧
      ∀ L : DecisionProblem, L ∈ NP → PolyManyOneRed L (kPathFreeDominatingSetDec k) :=
  npComplete_iff.mp (kPathFreeDominatingSet_npComplete k hk)

-- Every fixed parameter in the family reduces to the endpoint, where a path is a single arc.
example (k : ℕ) (hk : 2 ≤ k) :
    PolyManyOneRed (kPathFreeDominatingSetDec k) (kPathFreeDominatingSetDec 2) :=
  (kPathFreeDominatingSet_npComplete 2 le_rfl).npHard _
    (kPathFreeDominatingSet_npComplete k hk).mem_NP

end MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet
