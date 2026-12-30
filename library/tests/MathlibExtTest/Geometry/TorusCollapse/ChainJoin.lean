/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.ChainJoin

/-! # Bounds for a chain with a prescribed intermediate point -/

namespace MathlibExt.Geometry.TorusCollapse

example (G : SmoothMetric ℝ) (x y z : ℝ) (a b : ℝ)
    (ha : G.Admits x y a) (hb : G.Admits y z b) :
    G.Admits x z (a + b + 1) :=
  SmoothMetric.admits_of_lt (((G.distance_triangle x y z).trans (add_le_add ha.le hb.le)).trans_lt
    (lt_add_one _))

end MathlibExt.Geometry.TorusCollapse
