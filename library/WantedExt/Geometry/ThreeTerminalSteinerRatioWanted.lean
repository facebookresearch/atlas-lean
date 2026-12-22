/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.SteinerRatio

/-! # The planar Steiner ratio for at most three terminals -/

namespace MathlibExt.Geometry.SteinerRatioWanted

/-- For each set of two or three distinct points in the Euclidean plane, divide the length
of a shortest Steiner tree by that of a minimum spanning tree on the given points. The
infimum of these ratios is $\sqrt{3}/2$.

Source: A. O. Ivanov and A. A. Tuzhilin, [*Optimal Networks*](https://arxiv.org/pdf/1210.6228v1#page=19)
(2012, §4.1 for the order restriction and §4.2, Assertion 4.4 for the value). -/
public theorem_wanted three_terminal_steiner_ratio :
    (steinerRatioOrder_wanted 3 (by decide)).val = Real.sqrt 3 / 2

end MathlibExt.Geometry.SteinerRatioWanted
