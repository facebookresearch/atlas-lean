/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Ring.Rat
public import WantedExt.GroupTheory.BurntPancakeGraphWanted

/-! # Lower bound for the burnt pancake diameter -/

public section

namespace WantedExt.GroupTheory.BurntPancakeGraphWanted

/-- **Lower bound for the burnt pancake diameter.** For every integer $n \ge 2$, the diameter
$g(n)$ of the burnt pancake Cayley graph $BP_n$ satisfies

$$g(n) \ge \frac{3}{2} n.$$

Here $BP_n$ is the Cayley graph of the hyperoctahedral group $B_n$ of signed permutations of
$\{1, \dots, n\}$ with the $n$ signed prefix reversals as generators, and $g(n)$ is its diameter:
the largest, over $\sigma \in B_n$, of the least number of generators whose product is $\sigma$.

Source: as stated on the repository page `burnt-pancake-lower-bound.md` under
`graph/roadmap/GroupTheory/permutation-groups/permutation-sorting-diameters`, which credits
[D. S. Cohen and M. Blum, *On the problem of sorting burnt pancakes* (Abstract and
Section 2)][cohenBlum1995burnt] (not read; unverified). The page also credits [W. H. Gates and
C. H. Papadimitriou, *Bounds for sorting by prefix reversal* (Theorem 3)][gates1979prefix]
(not read; unverified). -/
public theorem_wanted three_halves_mul_le_burntPancakeGraph_diameter (n : ℕ) (hn : 2 ≤ n) :
    (3 / 2 : ℚ) * n ≤ ((burntPancakeGraph n (by omega)).1.2 : ℚ)

end WantedExt.GroupTheory.BurntPancakeGraphWanted
