/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoas

/-!
# Strict predecessor in recursive van Emde Boas trees

The strict predecessor query on `RecursiveVanEmdeBoas`, the mirror image of
`RecursiveVanEmdeBoas.successor`. Since the minimum of a node is kept out of its clusters, the
query compares with the cached minimum only after the clusters and the summary have no answer.

## References

* [E. D. Demaine, *Lecture 11*, 6.851 Advanced Data Structures, scribe notes
  (§11.3, p. 102; §11.4, pp. 103–104)][demaine2012advancedds]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  3rd edition (§20.3)][cormen2009clrs3] (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RecursiveVanEmdeBoas

/-- **Strict predecessor in a recursive van Emde Boas tree.** The intended input is a valid
tree and a key `x` of its universe; the intended answer is the greatest represented key strictly
below `x`, or `none` if there is none. An empty tree returns `none`. A leaf returns its cached
maximum if it is below `x`, else its cached minimum if that is below `x`, else `none`. A node
returns its cached maximum if it is below `x`. Otherwise, for a node of depth $d \ge 1$, write
$x = i u_{d-1} + j$, where $u_{d-1} = 2^{2^{d-1}}$ is the universe size of its clusters,
$i = \lfloor x/u_{d-1}\rfloor$ and $j = x \bmod u_{d-1}$; if the cached minimum of cluster `i` is
below `j`, recurse into cluster `i` and recombine the answer with `i`; else search the summary
for the strict predecessor `h` of `i` and return the key formed from `h` and the cached maximum
of cluster `h`. If the summary gives `none`, return the node's cached minimum when it is below
`x`, and `none` otherwise. The function is total, with no correctness claim outside the intended
inputs.

Source: [E. D. Demaine, *Lecture 11*, 6.851 Advanced Data Structures, scribe notes (§11.3,
p. 102; §11.4, p. 103)][demaine2012advancedds] names the strict predecessor query and says that
it works like the successor query; the case analysis above is this definition's own, written as
the mirror image of `RecursiveVanEmdeBoas.successor`. [T. H. Cormen, C. E. Leiserson,
R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd edition (§20.3)][cormen2009clrs3]
(not read; unverified). -/
def predecessor : {d : Nat} → RecursiveVanEmdeBoas d → Fin (universeSize d) →
    Option (Fin (universeSize d))
  | _, .empty, _ => none
  | _, .leaf least greatest, x =>
    if greatest < x then some greatest else if least < x then some least else none
  | _, .node least greatest summary clusters, x =>
    if greatest < x then some greatest else
      let i := x.divNat
      let j := x.modNat
      if (clusters i).min?.any (fun least' => decide (least' < j)) then
        (predecessor (clusters i) j).map fun k => finProdFinEquiv (i, k)
      else
        match predecessor summary i with
        | some h => (clusters h).max?.map fun k => finProdFinEquiv (h, k)
        | none => if least < x then some least else none

end Cslib.Algorithms.Lean.RecursiveVanEmdeBoas
