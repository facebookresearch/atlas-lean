/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawClauses

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

example : PolyRaw (fun i : MonotoneThreeSat.MonotoneThreeSatInstance => compileGates i.2) :=
  PolyRaw.snd.comp compileGates_raw

example : ¬ MonotoneThreeSat.WellFormed (1, [[(0,true),(0,false),(0,true)]]) := by
  simp [MonotoneThreeSat.WellFormed]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
