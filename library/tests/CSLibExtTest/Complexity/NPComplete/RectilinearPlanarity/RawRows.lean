/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawRows

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

example : RawTest (fun rs : Row × Row =>
    Consistent rs.1 rs.2 ∧ Intersections rs.1 rs.2) :=
  RawTest.rows PolyRaw.fst PolyRaw.snd

example : RawTest (fun w => Check [(0, 1)] w) :=
  RawTest.check (PolyRaw.const _) PolyRaw.id

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
