/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.WeightCircuit

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

example : PolyRaw (fun p : List Gate × Link => weights 3 p.1 p.2) :=
  weights_raw (PolyRaw.const 3) PolyRaw.fst PolyRaw.snd

example : PolyRaw (fun n : ℕ => rowBase n n) :=
  rawBase PolyRaw.id PolyRaw.id

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
