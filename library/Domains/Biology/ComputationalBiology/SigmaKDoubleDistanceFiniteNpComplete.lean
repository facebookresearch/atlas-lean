/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistanceUnboundedNpComplete
import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.Hardness
import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.Membership

/-!
# The sigma-k double distance is NP-complete for every even cutoff `k ≥ 8`

`finite_large_npComplete` says that for every `r ≥ 3` and every layout the threshold problem
`language layout (.finite r)` is NP-complete. The cutoff `.finite r` is `k = 2 (r + 1)`.

## Map of the proof

The files named below are in the folder `SigmaKDoubleDistance/Internal` next to this one, and the
statements in the namespaces `Internal` and `Internal.Gadget`. The proof has two independent halves.

### Membership in NP

* `Labels`. The score counts components, and a certificate has to show that there are enough of
  them. A labelling of the extremities that is constant along the edges of two graphs `A` and `B`
  gives each label a value `0`, `1` or `2`, read off the class of extremities with this label at
  cutoff `.finite r`. If `A` is a genome, the values of any finite set of labels add up to at most
  `twiceScore (.finite r) A B` (`sum_classValue_le`). For any `A` and `B`, some such labelling with
  labels below the number of extremities has values that add up to at least
  `twiceScore (.finite r) A B` (`exists_label`). So labels certify the score.
* `Verifier`. The checks are programs on lists. An instance is well formed with a layout exactly
  when it passes `wellFormedB` for some ranks (`wellFormed_of_wellFormedB`, `exists_wellFormedB`).
  For a well-formed instance `i`, some resolution costs at most `b` at cutoff `.finite r` exactly
  when `costB r i b S L` holds for some list `S` of switched adjacencies and some labels `L`
  (`cost_of_costB`, `exists_costB`); the proof uses the two statements of `Labels`. The existence
  statements also bound the size of the lists, which the next file needs.
* `Membership`. The checks run in polynomial time and the certificates are short, so
  `language layout (.finite r) ∈ NP` for every `layout` and every `r` (`language_mem_NP`).

### NP-hardness

The source is INDEPENDENT SET on cubic planar graphs, to which the library reduces SAT in
`CSLibExt.Complexity.NPComplete.IndependentSetCubicPlanarHardness`.

* `Switches`. Let the singular genome consist of circles with one gene each. Then every family is a
  switch with two even and two odd ports, and a resolution sets each switch by itself. Let the
  duplicated genome have no telomeres and join odd to even ports, and let a potential on the
  switches change by `1 - (m + 1) k` along the adjacency of each odd port, where `k` is now not the
  cutoff but a natural number that depends on the port. A component is short if it has at most
  `2 (m + 1)` ports. A polygon names `m + 1` switches and a port for each. It is valid if each port
  is an odd port of its switch and leads to the next switch, the last one back to the first, the
  switches are different, and `k` is `1` at the last port and `0` at the others. It is determined
  backward if, at each of its switches but the first, the only odd port with `k = 0` that leads
  there is its own, and forward if, at each of its switches but the last, the only odd port with
  `k = 0` is its own. Take finitely many valid polygons, each determined backward, or forward with
  `0 < m`, such that every odd port with `k = 1` is the last port of one of them. Then, however the
  switches are set, some of these polygons share no odd port and are at least as many as the short
  components (`short_le_packing`). Conversely, for valid polygons that share no odd port, some
  setting has at least as many short components (`packing_le_short`). So counting short components
  becomes packing polygons.
* `LoopInstance`. Without telomeres every component is a cycle, and it scores exactly when it is
  short. So, under the hypotheses of `short_le_packing`, some resolution costs at most `b` at cutoff
  `.finite m` exactly when some polygons `F` that share no odd port have `4 n - 2 |F| ≤ b`, for `n`
  families (`cost_iff`). A bijection from the odd to the even ports of `n` switches with its
  inverse, `PortPerm n nx pv`, gives an instance `portInstance n nx` that is well formed with
  circular layout (`wellFormed_portInstance`). It remains to find port permutations whose polygons
  pack like independent sets.
* `PolygonSystem`. The structure `PolySystemL` collects the hypotheses for switches that are the
  entries of a list, and `PolySystemL.cost_iff` restates `cost_iff` for it, for finitely many
  polygons. The construction can then name its switches as it likes.
* `Network`. This is the construction for a graph `G` given by tables with `G.Ok`: no loops, and
  three edges at each vertex. Let `N ≥ 4`. Each vertex has a junction polygon and three chains. The
  chain through slot `s < 3` belongs to its `s`-th edge, and the two chains of an edge end on the
  same two switches. A chain has six windows of `N` consecutive switches each, so each vertex has
  `19` polygons of `N` switches. They follow the adjacencies of the network (`pStep`), every
  adjacency with `k = 1` closes one of them (`wrap_closes`), and each is determined backward
  (`back_det`) or, for the last window of a chain, forward (`fwd_det`). Two different polygons share
  a port exactly when they are joined in the sense of `G.Conf`: the junction polygon of a vertex and
  the first window of one of its chains, consecutive windows of a chain, and the last windows of the
  two chains of an edge (`shares_conf`, `conf_shares`). The construction needs `N ≥ 4`: the chain
  through slot `s < 3` starts on the switches `s` and `s + 1` of the junction. With `N = r + 1`,
  this is the condition `r ≥ 3` of the theorem.
* `CompletedNetwork`. The network leaves some ports free, but a port permutation uses all of them.
  For `m ≥ 3` and `G.Ok`, two copies of the network with `N = m + 1`, whose free ports are joined by
  filler paths, form a polygon system whose routes are the polygons of the two copies
  (`polySystemL`). So `PolySystemL.cost_iff` applies to it.
* `Independence`. For `m ≥ 3` and `G.Ok`, `G` has an independent set of at least `K` vertices
  exactly when the instance of the completed network has a resolution of cost at most
  `4 n - 4 (K + 6 e)` at cutoff `.finite m`, for `n` switches and `e` edges (`core_iff`). The reason
  is that `G.Conf` replaces each edge of `G` by a path through twelve windows. This raises the size
  of a largest independent set by exactly `6` for each edge.
* `LinearInstance`. Cutting each switch into two genes makes both genomes linear. For a port
  permutation `PortPerm n nx pv`, the linear instance `linInstance n nx` has a resolution of cost at
  most `b` at cutoff `.finite r` exactly when `portInstance n nx` has one (`lin_cost_iff`), and it
  is well formed with linear layout (`wellFormed_linInstance`). So linear genomes need no
  construction of their own.
* `Reduction`. The tables of a well-formed source instance satisfy `Ok` (`cubicOf_ok`). Let `m ≥ 3`,
  and let `i` be a well-formed source instance with target size `K`. Then `red m i` is the instance
  of the completed network of these tables with the bound of `core_iff`, and `redLin m i` is the
  linear instance with the same bound. So, by `core_iff` and `lin_cost_iff`, the source problem and
  the threshold problem at cutoff `.finite m` give the same answers on `i` and on `red m i`, for
  circular genomes and without restriction (`red_correct`), and on `i` and `redLin m i`, for linear
  genomes (`redLin_correct`). Planarity is not used.
* `Program` and `ProgramCorrect`. The reduction must run in polynomial time. For each fixed `N` the
  programs `zRed N` and `zRedLin N` do (`poly_zRed`, `poly_zRedLin`). For `m ≥ 3` and a well-formed
  source instance `i`, `zRed (m + 1) i` is `red m i` and `zRedLin (m + 1) i` is `redLin m i`
  (`zRed_eq`, `zRedLin_eq`).
* `Hardness`. For `m ≥ 3` and every layout, `language layout (.finite m)` is NP-hard
  (`npHard_language`). Nothing is needed about source instances that are not well formed, because
  the library reduces SAT to every problem that agrees with the source problem on the well-formed
  ones.

## Source

Cunha, Lopes, Souza, Bohnenkämper, Braga and Stoye, *Closing the Complexity Gap of the Double
Distance Problem*, IEEE Transactions on Computational Biology and Bioinformatics 22 (2025),
2194–2205, doi:10.1109/tcbbio.2025.3590588; arXiv:2411.01691, Theorems 1–2 and Corollary 1. The
reduction formalized here, from INDEPENDENT SET on cubic planar graphs, does not claim to follow
their proof.
-/

namespace Cslib.Bioinformatics.SigmaKDoubleDistance

/-- **The finite hard cases.** For each fixed even `k ≥ 8`, its threshold problem is
NP-complete when both input genomes are circular, when both are linear, and without a
layout restriction. Here `k = 2 * (r + 1)`. Source: Cunha et al., arXiv:2411.01691,
Theorems 1–2 and Corollary 1. -/
public theorem finite_large_npComplete (r : ℕ) (hr : 3 ≤ r) (layout : Layout) :
    Cslib.Complexity.NPComplete (language layout (.finite r)) :=
  ⟨Internal.language_mem_NP layout r, Internal.npHard_language hr layout⟩

end Cslib.Bioinformatics.SigmaKDoubleDistance
