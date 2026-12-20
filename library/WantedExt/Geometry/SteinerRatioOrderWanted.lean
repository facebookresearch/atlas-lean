/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.SteinerRatio

@[expose] public section

namespace MathlibExt.Geometry.SteinerRatioWanted

open MathlibExt.Geometry.SteinerRatio

/-!
# Steiner ratio of order n

The Steiner ratio of order $n$: the infimum of the Steiner-to-MST length ratio over point sets
of size between $2$ and $n$, as a definition request against `steinerLength` and `mstLength`.
-/

/-- **Steiner ratio of order $n$ in the Euclidean plane.** Fix an integer $n \ge 2$. For a finite
set $M$ of at least two points in the Euclidean plane, let $s(M)$ be its Steiner minimal tree
length (`steinerLength`) and $m(M)$ its minimum spanning tree length (`mstLength`). The Steiner
ratio of order $n$ is $\mathrm{sr}_n = \inf \{ s(M)/m(M) : M \subseteq \mathbb{R}^2,\
2 \le |M| \le n \}$.

Source: A. O. Ivanov and A. A. Tuzhilin, *Optimal Networks*, §4.1, pp. 17–18 (the ratio of
degree $n$ for a metric space, specialised to the Euclidean plane). -/
def_wanted steinerRatioOrder_wanted (n : ℕ) (hn : 2 ≤ n) :
    { r : ℝ // r = sInf { q | ∃ M : Finset Plane, 2 ≤ M.card ∧ M.card ≤ n ∧
      q = steinerLength M / mstLength M } }

end MathlibExt.Geometry.SteinerRatioWanted
