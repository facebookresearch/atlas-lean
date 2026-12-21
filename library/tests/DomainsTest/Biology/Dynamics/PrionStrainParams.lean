/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PrionStrainParams

/-!
# Tests for the prion strain parameters

A one-strain parameter set is built from its six rates, and its fields read them back.
-/

namespace DomainsTest.Biology.Dynamics.PrionStrainParams

open WantedExt.Biology.PrionCompetitiveExclusionWanted

-- The production rate of a one-strain parameter set is the one it was built with.
example : (⟨2, 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 3⟩ : Params 0).lambda = 2 := rfl

-- The nucleus size of strain `0` is the one it was built with.
example : (⟨2, 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 3⟩ : Params 0).x 0 = 3 := rfl

end DomainsTest.Biology.Dynamics.PrionStrainParams
