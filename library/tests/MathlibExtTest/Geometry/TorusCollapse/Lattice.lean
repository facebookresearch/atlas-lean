/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Lattice

/-! # Integer translations in dimensions zero and one -/

namespace MathlibExt.Geometry.TorusCollapse

example (k : Fin 0 → ℤ) : shift k = 0 := Subsingleton.elim _ _

example : shift (fun _ : Fin 1 => -2) 0 = -2 := by
  rw [shift_apply]
  norm_num

end MathlibExt.Geometry.TorusCollapse
