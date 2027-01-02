/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawDevices

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

example : PolyRaw (fun k : ℕ => (pieces (east 0 0) k).map (Prod.map addr addr)) :=
  rawPieces (PolyRaw.const _) PolyRaw.id

example : (pieces (north 0 0) 0).map (Prod.map addr addr) = [(0,17)] := rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
