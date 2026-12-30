/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.GateWeights

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

example : PolyRaw (fun gs : List Gate => gateAt gs 5) :=
  (PolyRaw.id.pair (PolyRaw.const 5)).comp rawGateAt

example : PolyRaw (fun n : ℕ => gateWV 1 2 n) :=
  rawGateWV (PolyRaw.const 1) (PolyRaw.const 2) PolyRaw.id

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
