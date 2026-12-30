/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.GroupTheory.BurntPancakeGraphWanted

/-! # The Cohen–Blum upper bound for the burnt pancake diameter -/

public section

namespace WantedExt.GroupTheory.BurntPancakeGraphWanted

/-- **Cohen–Blum upper bound for the burnt pancake diameter.** For every integer $n \ge 10$, the
diameter $g(n)$ of the burnt pancake Cayley graph $BP_n$ satisfies

$$g(n) \le 2n - 2.$$

Here $BP_n$ is the Cayley graph of the hyperoctahedral group $B_n$ of signed permutations of
$\{1, \dots, n\}$ with the $n$ signed prefix reversals as generators, and $g(n)$ is its diameter:
the largest, over $\sigma \in B_n$, of the least number of generators whose product is $\sigma$.

Source: as stated on the repository page `cohen-blum-burnt-pancake-upper-bound.md` under
`graph/roadmap/GroupTheory/permutation-groups/permutation-sorting-diameters`, which credits
[D. S. Cohen and M. Blum, *On the problem of sorting burnt pancakes* (Abstract and
Section 3)][cohenBlum1995burnt] (not read; unverified). The page also credits [W. H. Gates and
C. H. Papadimitriou, *Bounds for sorting by prefix reversal* (Theorem 3)][gates1979prefix]
(not read; unverified). -/
public theorem_wanted burntPancakeGraph_diameter_le_two_mul_sub_two (n : ℕ) (hn : 10 ≤ n) :
    (burntPancakeGraph n (by omega)).1.2 ≤ 2 * n - 2

end WantedExt.GroupTheory.BurntPancakeGraphWanted
