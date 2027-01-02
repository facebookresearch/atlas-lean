/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerRatio.Pruning

namespace MathlibExt.Geometry.SteinerRatio

example {V : Finset Plane} {L : ℝ} (o p a b c d : Plane)
    (h : Hub V L p (.tip c) (.fork o (.tip b) (.tip a)) (.tip d))
    (hl : Lower V L) (ih : Smaller V) : Paid V L :=
  h.swap.prune_three hl ih

example {V : Finset Plane} {L : ℝ} (o p q a b c d e : Plane)
    (h : Hub V L p (.tip e) (.fork o (.tip a) (.tip b)) (.fork q (.tip d) (.tip c)))
    (hl : Lower V L) (ih : Smaller V) : Paid V L :=
  h.rotate.prune_four hl ih

end MathlibExt.Geometry.SteinerRatio
