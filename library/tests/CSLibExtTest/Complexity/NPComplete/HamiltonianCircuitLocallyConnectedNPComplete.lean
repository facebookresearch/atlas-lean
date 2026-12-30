/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedNPComplete

/-!
# HAMILTONIAN CIRCUIT on locally connected graphs is NP-complete: tests
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedNPComplete

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    hamiltonianCircuitLocallyConnectedDec :=
  hamiltonianCircuitLocallyConnected_npComplete

-- The same statement with the complexity library's NP-completeness predicate.
example : Cslib.Complexity.NPComplete hamiltonianCircuitLocallyConnectedDec :=
  hamiltonianCircuitLocallyConnected_npComplete

example : Cslib.Complexity.NPHard hamiltonianCircuitLocallyConnectedDec :=
  hamiltonianCircuitLocallyConnected_npComplete.2

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedNPComplete
