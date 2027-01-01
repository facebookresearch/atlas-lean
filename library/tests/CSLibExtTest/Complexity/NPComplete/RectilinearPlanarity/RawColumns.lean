/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawColumns

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

example : PolyRaw (fun gs => (packGates gs).length) :=
  packGates_raw.comp PolyRaw.length

example : PolyRaw (fun gs : List Gate => (gs.flatMap names).length) :=
  occurrences_raw.comp PolyRaw.length

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
