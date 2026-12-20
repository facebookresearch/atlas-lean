/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.GoldwasserSipser
import CSLibExt.Complexity.KeyTheorems.IPEqualsPSPACE

/-!
# Tests for the Goldwasser-Sipser theorem

Both inclusions of IP = PubIP, and the corollary PubIP = PSPACE.
-/

namespace CSLibExtTest.Complexity.KeyTheorems.GoldwasserSipser

open MetaMathlibExt.Complexity.KeyTheorems Cslib.Complexity.Classes

/-- Private coins can be made public: `IP ⊆ PubIP`. -/
example : IP ⊆ GoldwasserSipser.PubIP := GoldwasserSipser.goldwasser_sipser ▸ subset_rfl

/-- Public coins are a special case of private coins: `PubIP ⊆ IP`. -/
example : GoldwasserSipser.PubIP ⊆ IP := GoldwasserSipser.goldwasser_sipser ▸ subset_rfl

/-- Corollary: public-coin interactive proofs capture `PSPACE`. -/
example : GoldwasserSipser.PubIP = PSPACE :=
  GoldwasserSipser.goldwasser_sipser ▸ IPEqualsPSPACE.ip_eq_pspace

end CSLibExtTest.Complexity.KeyTheorems.GoldwasserSipser
