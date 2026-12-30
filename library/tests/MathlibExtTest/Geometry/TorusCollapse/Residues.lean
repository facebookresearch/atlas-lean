/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Residues

/-! # Reduction of a negative lattice vector modulo three -/

namespace MathlibExt.Geometry.TorusCollapse.Axis

example (i : Fin 2) : reduce (fun _ : Fin 2 => (-1 : ℤ)) i = 2 := by
  change ((-1 : ℤ) : ZMod 3) = 2
  decide

end MathlibExt.Geometry.TorusCollapse.Axis
