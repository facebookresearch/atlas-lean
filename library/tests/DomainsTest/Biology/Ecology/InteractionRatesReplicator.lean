/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.InteractionRatesReplicator

/-!
# Tests of focal-game fertility

With full survival, the focal fertility of a strategy is its row of the fertility matrix weighted by
the opponent frequencies.
-/

namespace DomainsTest.Biology.Ecology.InteractionRatesReplicator

open WantedExt.Biology.InteractionRatesReplicatorWanted

example (W : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ) (i : Fin 2) :
    focalFertility (fun _ _ => 1) W q i = ∑ j, q j * W i j := by
  simp [focalFertility]

end DomainsTest.Biology.Ecology.InteractionRatesReplicator
