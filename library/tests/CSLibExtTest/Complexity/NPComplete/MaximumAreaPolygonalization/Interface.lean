/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface

/-!
# The coarse perturbation at the minimum grid bound
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open Layout

example (x y z : Z) (hx : Box 1000 x) (hy : Box 1000 y) (hz : Box 1000 z)
    (hxy : index 1000 x ≠ index 1000 y) (hyz : index 1000 y ≠ index 1000 z)
    (hzx : index 1000 z ≠ index 1000 x) :
    tri (coarse 1000 x) (coarse 1000 y) (coarse 1000 z) ≠ 0 :=
  ((gaps 1000 le_rfl).coarseTurn x y z hx hy hz hxy hyz hzx).1
