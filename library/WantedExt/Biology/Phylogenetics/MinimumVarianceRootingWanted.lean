/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.RealExpRAM
public import Domains.Biology.Phylogenetics.MinimumVarianceRooting

/-!
# The running time of linear-time minimum-variance rooting

This module states, as a target, the running time of the linear-time minimum-variance rooting
algorithm in the unit-cost real RAM `Cslib.Computability.RealExpRAM`: one program, given a tree with
edge lengths as an array of parent numbers, edge lengths and leaf flags in a parent-first numbering
(`Domains.Biology.Phylogenetics.MinimumVarianceRooting.MetricTree.minVarInput`), outputs a global
minimum-variance point and its variance
(`Domains.Biology.Phylogenetics.MinimumVarianceRooting.MetricTree.MinVarOutputs`) within a number
of steps linear in the number of edges. The traversals of the algorithm and their correctness are
in `Domains.Biology.Phylogenetics.MinimumVarianceRooting`
(`Domains.Biology.Phylogenetics.MinimumVarianceRooting.MetricTree.minVarRoot_isGlobalMV`).

## References

* [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
  implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
  Algorithm 1, Theorem 1 and Proposition 7)][mai2017minimum].
-/

public section

namespace WantedExt.Biology.Phylogenetics.MinimumVarianceRootingWanted

open Cslib.Computability Domains.Biology.Phylogenetics.MinimumVarianceRooting

/-- **Linear-time minimum-variance rooting.** There are a program $P$ of the unit-cost real RAM
and a constant $C$ with the following property. Let $L$ be a finite nonempty leaf set, $T$ a tree
with positive edge lengths and leaf set $L$, with $E$ edges and $m$ vertices, $r$ a vertex of $T$
and $\sigma$ a parent-first numbering of the vertices for $r$ (a numbering by $0, \dots, m - 1$
with $\sigma(r) = 0$ in which every vertex $v \ne r$ comes after its parent $p(v)$ towards $r$).
Run on the input memory that holds $m$ and, for each vertex $v$, the number $\sigma(p(v))$, the
length of the edge $\{p(v), v\}$ and whether $v$ is a leaf, $P$ halts within $C(E + 1)$ steps with
a memory whose words $0$, $1$ and $2$ hold the number $\sigma(v)$ of a vertex $v \ne r$, a position
$x$ on the edge from $p(v)$ to $v$, and a real number $q$, such that the point at distance $x$ from
$p(v)$ is a global MV (it minimizes the variance of the distances from the leaves over all points)
and $q$ is its variance. Each instruction (a real arithmetic operation, a comparison, an indirect
access or a branch) costs one step (`RealExpRAM.run`); this is not a bit-complexity estimate.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Algorithm 1, Theorem 1 and Proposition 7)][mai2017minimum], which states the running time as
linear in the number of leaves, for trees in which every internal node of a rooting has at least
two children; the trees here may have vertices of degree two, and the bound is stated in the number
of edges. -/
theorem_wanted minVarRoot_unit_cost : ∃ (code : List RealExpRAM.Instruction) (C : ℕ),
    ∀ (L : Type) [Fintype L] [Nonempty L] (T : MetricTree L) (r : T.V)
      (σ : T.V ≃ Fin (Fintype.card T.V)), T.IsParentFirst r σ →
      ∃ mem, RealExpRAM.run code (C * (T.G.edgeFinset.card + 1)) 0 (T.minVarInput r σ) =
          some mem ∧ T.MinVarOutputs r σ mem

end WantedExt.Biology.Phylogenetics.MinimumVarianceRootingWanted
