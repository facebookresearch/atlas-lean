/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.KPathFreeDominatingSetHardness

open MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet
open Cslib.Complexity Cslib.CookLevin

-- At the lower endpoint a forbidden path consists of just one arc.
example : PolyManyOneRed satDec (kPathFreeDominatingSetDec 2) :=
  satDec_polyManyOneRed_kPathFreeDominatingSet 2 le_rfl

example : PolyManyOneRed satDec (kPathFreeDominatingSetDec 10) :=
  satDec_polyManyOneRed_kPathFreeDominatingSet 10 (by decide)

-- One map works on every input, including strings that do not decode as formulas.
example (k : ℕ) (hk : 2 ≤ k) :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      ∀ x, satDec x = kPathFreeDominatingSetDec k (f x) :=
  satDec_polyManyOneRed_kPathFreeDominatingSet k hk
