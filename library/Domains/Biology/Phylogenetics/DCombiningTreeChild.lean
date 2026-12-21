/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import MathlibExt.Analysis.SpecialFunctions.ModifiedBesselFirstKind
public import MathlibExt.Combinatorics.Digraph.PathsBetween
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One-component d-combining tree-child networks

A rooted phylogenetic network with $n$ labelled leaves is *$d$-combining* ($d \ge 2$) when every
vertex other than the root (in-degree $0$, out-degree $1$) and the leaves (in-degree $1$,
out-degree $0$) is a tree vertex (in-degree $1$, out-degree $2$) or a reticulation (in-degree $d$,
out-degree $1$) (`IsNetwork`, `IsReticulation`). It is *tree-child* when every vertex with a child
has a child that is not a reticulation (`IsTreeChild`), and *one-component* when moreover the child
of every reticulation is a leaf (`IsOneComponent`).

* `oneComponentCount d n k`: $\mathrm{OTC}^{(d)}_{n,k}$, the number of one-component $d$-combining
  tree-child networks with $n$ labelled leaves and $k$ reticulations, up to isomorphisms that fix
  the root and the leaf labels; `oneComponentTotal d n` is $\mathrm{OTC}^{(d)}_n$, their sum over
  $0 \le k \le n - 1$.
* `reticulationProb d n k`: the probability that a uniformly random one-component network with
  $n$ leaves has $k$ reticulations; `deficitProb d n j`: the probability that it has
  $n - 1 - j$.
* `modifiedBesselI_one_two`: $I_1(2) = \sum_{k \ge 0} 1/(k!\,(k+1)!)$ for the modified Bessel
  function of the first kind $I_1$ (`MetaMathlibExt.modifiedBesselI 1`), and
  `tsum_besselDistribution`: the Bessel distribution $\mathrm{Bessel}(1, 2)$, with masses
  $1/(I_1(2)\,k!\,(k+1)!)$, has total mass $1$.
* `sackinIndex`: the sum over the leaves of the lengths of the longest paths from the root to them;
  it takes the same value on isomorphic networks (`sackinIndex_eq_of_leafLabelledIso`), so it is
  defined on isomorphism classes (`classSackinIndex`); `expectedSackin d n`: its mean over the
  one-component networks with $n$ leaves.

The exact formula for $\mathrm{OTC}^{(d)}_{n,k}$, the asymptotics of $\mathrm{OTC}^{(d)}_n$, the
limit laws of the number of reticulations and the order of the mean Sackin index are stated in
`WantedExt.Biology.Phylogenetics.DCombiningTreeChildWanted`.

`IsNetwork`, `IsTreeChild`, `reticulationCount` and the quotient behind `oneComponentCount` adapt
the binary `IsNetwork`, `IsTreeChild`, `reticulationCount` and `leafLabelledTreeChildCount` of
`Domains.Biology.Phylogenetics.FewReticulationNetworkCounts` to reticulations of in-degree $d$ and
a root of out-degree $1$. `longestPath` is `WantedExt.Biology.LeafDepthMetaconceptWanted.leafDepth`
with the largest length in place of the least, over `Digraph.pathsBetween`.

## References

* [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
  results for d-combining tree-child networks*][chang2024dcombining]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.DCombiningTreeChild

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (inDegree leafCount LeafLabelled
  LeafLabelledIso)
open Digraph.SecondNeighborhood (outDegree)
open scoped Nat

/-! ### Networks -/

section Networks

variable {V : Type*} [Finite V]

/-- **A $d$-combining phylogenetic network with a given root.** A finite directed acyclic graph in
which the root $r$ has in-degree $0$ and out-degree $1$, and every other vertex is a leaf
(in-degree $1$, out-degree $0$), a tree vertex (in-degree $1$, out-degree $2$) or a reticulation
(in-degree $d$, out-degree $1$). Adjacency is a relation, so the graph has no multiple edges, and
acyclicity excludes loops; the root is the only vertex of in-degree $0$ when $d \ge 1$. The
source's networks are the case $d \ge 2$: for $d = 1$ the definition admits vertices of in-degree
and out-degree $1$, and for $d = 0$ further vertices of in-degree $0$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Definitions 1.1 and 1.2)][chang2024dcombining]. -/
def IsNetwork (d : ℕ) (G : Digraph V) (r : V) : Prop :=
  G.IsAcyclic ∧ inDegree G r = 0 ∧ outDegree G r = 1 ∧
    ∀ v, v ≠ r →
      (inDegree G v = 1 ∧ (outDegree G v = 0 ∨ outDegree G v = 2)) ∨
        (inDegree G v = d ∧ outDegree G v = 1)

/-- **A reticulation of a $d$-combining network.** A vertex of in-degree $d$ and out-degree $1$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Definition 1.2)][chang2024dcombining]. -/
def IsReticulation (d : ℕ) (G : Digraph V) (v : V) : Prop :=
  inDegree G v = d ∧ outDegree G v = 1

/-- **A $d$-combining tree-child network.** A $d$-combining network in which every vertex that is
not a leaf, that is, every vertex with a child, has a child that is not a reticulation.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Definition 1.3)][chang2024dcombining]. -/
def IsTreeChild (d : ℕ) (G : Digraph V) (r : V) : Prop :=
  IsNetwork d G r ∧ ∀ v, outDegree G v ≠ 0 → ∃ w, G.Adj v w ∧ ¬ IsReticulation d G w

/-- **A one-component $d$-combining tree-child network.** A $d$-combining tree-child network in
which every reticulation is directly followed by a leaf: its child has no child.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Definition 1.4)][chang2024dcombining]. -/
def IsOneComponent (d : ℕ) (G : Digraph V) (r : V) : Prop :=
  IsTreeChild d G r ∧ ∀ v w, IsReticulation d G v → G.Adj v w → outDegree G w = 0

/-- **The number of reticulations of a $d$-combining network.**

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Section 1, p. 3)][chang2024dcombining], where it is
written $k$. -/
noncomputable def reticulationCount (d : ℕ) (G : Digraph V) : ℕ :=
  Nat.card {v : V // IsReticulation d G v}

/-- Each edge leaves one vertex and enters one: the in-degrees and the out-degrees have the same
sum. -/
private theorem sum_inDegree_eq_sum_outDegree [Fintype V] (G : Digraph V) :
    ∑ v, inDegree G v = ∑ v, outDegree G v := by
  classical
  have hin (v : V) : inDegree G v = ∑ u, if G.Adj u v then 1 else 0 := by
    rw [inDegree, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hout (v : V) : outDegree G v = ∑ w, if G.Adj v w then 1 else 0 := by
    rw [outDegree, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
    rfl
  simp_rw [hin, hout]
  exact Finset.sum_comm

/-- **A $d$-combining network with $n$ leaves and $k$ reticulations has $2n + dk$ vertices.** The
number of vertices of a $d$-combining network is twice its number of leaves plus $d$ times its
number of reticulations; this holds for every $d$, the source's case being $d \ge 2$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Remark 1.7)][chang2024dcombining], stated there for
$d \ge 2$; the case of every $d$ is derived here. -/
theorem card_eq_of_isNetwork {d : ℕ} {G : Digraph V} {r : V} (h : IsNetwork d G r) :
    Nat.card V = 2 * leafCount G + d * reticulationCount d G := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, hr0, hr1, hv⟩ := h
  have key (v : V) : 1 + inDegree G v = outDegree G v + (if outDegree G v = 0 then 2 else 0) +
      (if IsReticulation d G v then d else 0) := by
    by_cases hvr : v = r
    · subst hvr
      by_cases hret : IsReticulation d G v
      · have hd0 : d = 0 := by rw [← hret.1, hr0]
        simp [hr0, hr1, hd0]
      · simp [hr0, hr1, hret]
    · rcases hv v hvr with ⟨h1, h0 | h2⟩ | ⟨hdv, h1⟩
      · have hn : ¬ IsReticulation d G v := fun h' => by have := h'.2; omega
        simp [h1, h0, hn]
      · have hn : ¬ IsReticulation d G v := fun h' => by have := h'.2; omega
        simp [h1, h2, hn]
      · have hy : IsReticulation d G v := ⟨hdv, h1⟩
        simp [hdv, h1, hy]
  have hsum := Finset.sum_congr rfl fun v (_ : v ∈ (Finset.univ : Finset V)) => key v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_inDegree_eq_sum_outDegree] at hsum
  have h2 : ∑ v, (if outDegree G v = 0 then 2 else 0) = 2 * leafCount G := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, leafCount,
      Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]
  have hdk : ∑ v, (if IsReticulation d G v then d else 0) = d * reticulationCount d G := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      reticulationCount, Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  rw [Nat.card_eq_fintype_card]
  omega

end Networks

/-! ### Counts and probabilities -/

/-- **Presentations of one-component $d$-combining tree-child networks.** One-component
$d$-combining tree-child networks with $k$ reticulations on the vertices $0, \dots, 2n + dk - 1$,
with their root and with their $n$ leaves labelled by `Fin n`, that is, by $0, \dots, n - 1$. A
$d$-combining network with $n$ leaves and $k$ reticulations has $2n + dk$ vertices
(`card_eq_of_isNetwork`).

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Definitions 1.1–1.4 and Remark
1.7)][chang2024dcombining]. -/
abbrev Presentation (d n k : ℕ) :=
  {x : LeafLabelled (2 * n + d * k) n //
    IsOneComponent d x.val.1 x.val.2.1 ∧ reticulationCount d x.val.1 = k}

/-- **Isomorphism classes of one-component $d$-combining tree-child networks.** Presentations up
to the relabellings of the vertices that carry one graph to the other and fix the root and every
labelled leaf.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Definitions 1.1–1.4 and equation (4), p.
8)][chang2024dcombining]; equation (4) counts the networks without reticulations as the
$(2n - 3)!!$ phylogenetic trees with $n$ leaves. -/
abbrev NetworkClass (d n k : ℕ) :=
  Quot fun p q : Presentation d n k => LeafLabelledIso p.val q.val

/-- **The number of one-component $d$-combining tree-child networks.**
$\mathrm{OTC}^{(d)}_{n,k}$ is the number of one-component $d$-combining tree-child networks with
$n$ labelled leaves and $k$ reticulations, counted up to isomorphisms that fix the root and the
leaf labels.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Section 1, p. 3)][chang2024dcombining], where it is
written $\mathrm{OTC}^{(d)}_{n,k}$. -/
noncomputable def oneComponentCount (d n k : ℕ) : ℕ :=
  Nat.card (NetworkClass d n k)

/-- **The number of one-component $d$-combining tree-child networks with $n$ leaves.**
$\mathrm{OTC}^{(d)}_n$ is the sum of $\mathrm{OTC}^{(d)}_{n,k}$ over $0 \le k \le n - 1$; the
tree-child property gives $k \le n - 1$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Section 1, p. 3)][chang2024dcombining], with the
bound $k \le n - 1$. -/
noncomputable def oneComponentTotal (d n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, oneComponentCount d n k

/-- **The law of the number of reticulations.** For a one-component $d$-combining tree-child
network with $n$ leaves picked uniformly at random, the probability
$\mathbb{P}(R^{(d)}_n = k) = \mathrm{OTC}^{(d)}_{n,k} / \mathrm{OTC}^{(d)}_n$ that it has $k$
reticulations, for $n \ge 1$; for $n = 0$ there is no network and the value is $0$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Theorem 1.6 and Section 2.2)][chang2024dcombining]. -/
noncomputable def reticulationProb (d n k : ℕ) : ℝ :=
  (oneComponentCount d n k : ℝ) / oneComponentTotal d n

/-- **The law of the deficit of reticulations.** For a one-component $d$-combining tree-child
network with $n$ leaves picked uniformly at random, the probability
$\mathbb{P}(n - 1 - R^{(d)}_n = j)$ that it has $n - 1 - j$ reticulations, which is $0$ when
$j \ge n$ (in particular for $n = 0$, where there is no network).

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Theorem 1.6)][chang2024dcombining]. -/
noncomputable def deficitProb (d n j : ℕ) : ℝ :=
  if j < n then reticulationProb d n (n - 1 - j) else 0

/-! ### The Bessel distribution -/

/-- The terms $1/(k!\,(k+1)!)$ are summable. -/
private theorem summable_inv_factorial_mul_factorial :
    Summable fun k : ℕ => (1 : ℝ) / (k ! * (k + 1)!) := by
  refine (Real.summable_pow_div_factorial 1).of_nonneg_of_le (fun k => by positivity) fun k => ?_
  rw [one_pow]
  have hk : (1 : ℝ) ≤ ((k + 1)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpos : (0 : ℝ) < k ! := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith

/-- **$I_1(2) = \sum_{k \ge 0} \frac{1}{k!\,(k+1)!}$.** The value at $2$ of the modified Bessel
function of the first kind $I_1$ (`MetaMathlibExt.modifiedBesselI 1`).

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Section 2.2, proof of Theorems 1.5 and 1.6, p.
8)][chang2024dcombining]. -/
theorem modifiedBesselI_one_two :
    MetaMathlibExt.modifiedBesselI 1 2 = ∑' k : ℕ, (1 : ℝ) / (k ! * (k + 1)!) := by
  rw [MetaMathlibExt.modifiedBesselI]
  refine tsum_congr fun k => ?_
  rw [MetaMathlibExt.modifiedBesselI_term]
  have h : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-- **$I_1(2)$ is positive.**

Source: derived here. -/
theorem modifiedBesselI_one_two_pos : 0 < MetaMathlibExt.modifiedBesselI 1 2 := by
  rw [modifiedBesselI_one_two]
  refine summable_inv_factorial_mul_factorial.tsum_pos (fun k => by positivity) 0 ?_
  norm_num

/-- **The Bessel distribution $\mathrm{Bessel}(1, 2)$ is a probability distribution.** Its masses
$\mathbb{P}(\mathrm{Bessel}(1, 2) = k) = \frac{1}{I_1(2)\,k!\,(k+1)!}$, $k \ge 0$, add up to $1$.

Source: the masses are those of [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu,
*Enumerative and distributional results for d-combining tree-child networks* (Theorem 1.6
(ii))][chang2024dcombining]; that they add up to $1$ is derived here. -/
theorem tsum_besselDistribution :
    ∑' k : ℕ, (1 : ℝ) / (MetaMathlibExt.modifiedBesselI 1 2 * k ! * (k + 1)!) = 1 := by
  have h : ∀ k : ℕ, (1 : ℝ) / (MetaMathlibExt.modifiedBesselI 1 2 * k ! * (k + 1)!) =
      (MetaMathlibExt.modifiedBesselI 1 2)⁻¹ * (1 / (k ! * (k + 1)!)) := fun k => by
    rw [mul_assoc, one_div, mul_inv, one_div]
  simp_rw [h]
  rw [tsum_mul_left, ← modifiedBesselI_one_two, inv_mul_cancel₀ modifiedBesselI_one_two_pos.ne']

/-! ### The Sackin index -/

section Sackin

variable {V W : Type*} [Finite V] [Finite W]

/-- **The length of the longest path between two vertices.** The largest number of edges of a
directed path from `u` to `v`, a list of distinct vertices in `Digraph.pathsBetween`, and $0$ when
there is none.

Source: derived here. -/
noncomputable def longestPath (G : Digraph V) (u v : V) : ℕ :=
  (G.pathsBetween u v).sup List.length - 1

/-- A bijection that preserves adjacency maps the paths between two vertices to paths between
their images. -/
private theorem map_mem_pathsBetween {G : Digraph V} {H : Digraph W} (f : V ≃ W)
    (hf : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) {a b : V} {p : List V}
    (hp : p ∈ G.pathsBetween a b) : p.map f ∈ H.pathsBetween (f a) (f b) := by
  obtain ⟨hc, hn, hh, hl⟩ := Digraph.mem_pathsBetween.mp hp
  refine Digraph.mem_pathsBetween.mpr ⟨?_, hn.map f.injective, ?_, ?_⟩
  · rw [List.isChain_map]
    exact hc.imp fun x y hxy => hf x y hxy
  · rw [List.head?_map, hh, Option.map_some]
  · rw [List.getLast?_map, hl, Option.map_some]

/-- **Longest paths are preserved by isomorphisms.** If a bijection $e$ of the vertices carries
the adjacency of $G$ to that of $H$, the longest path of $H$ from $e(u)$ to $e(v)$ has the length
of the longest path of $G$ from $u$ to $v$.

Source: derived here. -/
theorem longestPath_congr {G : Digraph V} {H : Digraph W} (e : V ≃ W)
    (he : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (u v : V) :
    longestPath H (e u) (e v) = longestPath G u v := by
  unfold longestPath
  congr 1
  refine le_antisymm (Finset.sup_le fun p hp => ?_) (Finset.sup_le fun p hp => ?_)
  · have hq := map_mem_pathsBetween e.symm
      (fun a b hab => (he _ _).mpr (by simpa using hab)) hp
    rw [e.symm_apply_apply, e.symm_apply_apply] at hq
    simpa using Finset.le_sup (f := List.length) hq
  · simpa using Finset.le_sup (f := List.length)
      (map_mem_pathsBetween e (fun a b hab => (he a b).mp hab) hp)

/-- **The Sackin index of a network.** The sum over all leaves of the lengths of the longest paths
from the root to the leaves.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Definition 2.3)][chang2024dcombining]. -/
noncomputable def sackinIndex {m ℓ : ℕ} (p : LeafLabelled m ℓ) : ℕ :=
  ∑ i : Fin ℓ, longestPath p.val.1 p.val.2.1 (p.val.2.2 i)

/-- **Isomorphic networks have the same Sackin index.** A bijection of the vertices that carries
one network to the other and fixes the root and every labelled leaf preserves the Sackin index.

Source: derived here. -/
theorem sackinIndex_eq_of_leafLabelledIso {m ℓ : ℕ} {p q : LeafLabelled m ℓ}
    (h : LeafLabelledIso p q) : sackinIndex p = sackinIndex q := by
  obtain ⟨e, hroot, hlabel, hadj⟩ := h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hroot, ← hlabel i, longestPath_congr e hadj]

end Sackin

/-- **The Sackin index of an isomorphism class.** The common Sackin index of the presentations of
an isomorphism class (`sackinIndex_eq_of_leafLabelledIso`).

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Definition 2.3)][chang2024dcombining]. -/
noncomputable def classSackinIndex {d n k : ℕ} : NetworkClass d n k → ℕ :=
  Quot.lift (fun p => sackinIndex p.val) fun _ _ h => sackinIndex_eq_of_leafLabelledIso h

/-- **The mean Sackin index of a random one-component network.** The mean of the Sackin index
$S^{(d)}_n$ of a one-component $d$-combining tree-child network with $n$ leaves picked uniformly
at random, for $n \ge 1$: the sum of the Sackin indices of the isomorphism classes with
$0 \le k \le n - 1$ reticulations, divided by $\mathrm{OTC}^{(d)}_n$; for $n = 0$ there is no
network and the value is $0$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Section 2.3, before Theorem
2.10)][chang2024dcombining]. -/
noncomputable def expectedSackin (d n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, ∑ᶠ c : NetworkClass d n k, (classSackinIndex c : ℝ)) /
    oneComponentTotal d n

end Domains.Biology.Phylogenetics.DCombiningTreeChild
