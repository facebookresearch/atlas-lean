/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.PathEndpointWhisker
import Mathlib.Tactic

noncomputable section

open PathEndpoints
open scoped unitInterval

-- Running to the same intermediate time and back leaves both *original* endpoints fixed.
example {B : Type*} [TopologicalSpace B] (p l r : C(I, B)) (hl : p 0 = l 0) (hr : p 1 = r 0)
    (s : I) : roundTrip p l r hl hr s 0 = p 0 ∧ roundTrip p l r hl hr s 1 = p 1 :=
  ⟨trip_left .., trip_right ..⟩

end
