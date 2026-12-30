/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathConstrainedNetworkFlowUnit
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Tests for unit-capacity path-constrained network flow

Fixing the vertex count gives a language in NP. Independent Set reduces to the unrestricted
unit-capacity problem.
-/

namespace CSLibExtTest.Complexity.NPComplete.PathConstrainedNetworkFlowUnit

open MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlowUnit
open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

example (n : ℕ) :
    (fun payload => pathConstrainedNetworkFlowUnitDec (delimit (bitEncode n) ++ payload)) ∈ NP :=
  comp_mem_NP pathConstrainedNetworkFlowUnit_npComplete.1
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _)
      ⟨Turing.idComputableInPolyTime bitEncode⟩)

example : Cslib.CookLevin.PolyManyOneRed indSetDec pathConstrainedNetworkFlowUnitDec :=
  pathConstrainedNetworkFlowUnit_npComplete.2 _ indSetDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.PathConstrainedNetworkFlowUnit
