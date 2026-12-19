/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.MatchingCoalescentHistory
public import MathlibExt.Combinatorics.Poset.LinearExtensionHassePath
import Mathlib.Order.Interval.Finset.Basic

/-!
# The lattice of root ancestral configurations

Let `S` be a rooted binary leaf-labeled species tree topology and let a gene tree `G` with the
same labeled topology evolve inside `S`, one gene copy per species. In a realization of `G` in
`S`, the root ancestral configuration is the set of gene lineages present just below the root of
`S`, each lineage named by its immediate descendant node of `G`. Lappo and Rosenberg order the
set `C(S)` of root configurations by coalescence and show that it is a bounded lattice whose
maximal chains are the labeled histories of `S` (Proposition 1, Proposition 2 and Theorem 3 of
the preprint).

## Encoding

* A labeled topology is given by one of its planar drawings, a `PlaneTree α`, as in
  `MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount`. A node is addressed by its path
  from the root, a list of directions (`false` for the left child, `true` for the right child), as
  in `MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress`: `PlaneTree.nodes`,
  `PlaneTree.internalNodes`, `PlaneTree.leafNodes`, and the internal nodes ordered by descent,
  `PlaneTree.InternalNode`. The gene tree has the same labeled topology as the species tree, so its
  nodes carry the same addresses, and a gene lineage is named by the address of its immediate
  descendant node. The leaf labels play no further role.
* A realization of `G` in `S` is a matching coalescent history in the sense of Degnan and Salter,
  `MatchingCoalescentHistory t.shape` (the same notion as in
  `Domains.Biology.PopulationGenetics.Coalescent.LodgepoleHistories`): each internal node `u` of
  `G` is placed on a branch of `S`, read through `MatchingCoalescentHistory.branch` as the address
  of the species node at its lower end (`[]` names the root branch, above the root), so that the
  branch lies at or above the species node with the same leaves as `u` (the species node `u`
  itself), and the descendants of `u` are placed at or below the branch of `u`.
* The root configuration of a realization (`rootConfig`) is the set of lineages `x` (other than
  the gene root) formed below the root of `S`, because `x` is a leaf or is placed on a branch
  other than the root branch, whose parent is placed on the root branch. `rootConfigs t` is the set
  `C(S)` and `RootConfig t` the corresponding type.
* `a ≤ b` in `RootConfig t` when `b` is obtained from `a` by coalescing some (possibly no)
  lineages: a finite sequence of `CoalescenceStep`s, each replacing the two lineages above the
  children of an internal node `p` of `G` by the lineage above `p`.
* A labeled history (`labeledHistories`) lists the internal nodes of the topology, each exactly
  once, every node after all of its descendants.

## Main results

* `RootConfig.orderIso`: a root configuration is determined by the set of non-root internal nodes
  of `G` that have coalesced below the root of `S`; these sets are exactly the lower sets of the
  non-root internal nodes ordered by descent, and coalescence corresponds to inclusion.
* `RootConfig.instLattice`, `RootConfig.instBoundedOrder`: `C(S)` is a bounded lattice.
* `RootConfig.flagEquivHassePaths`, `RootConfig.hassePathsEquivLabeledHistories`: the maximal
  chains of `C(S)`, the directed paths from its least to its greatest element in its Hasse
  diagram, and the labeled histories of `S` are in bijection.
* `rootConfig_lattice_maxChains_labeledHistories`: the statement of the page, for `S` with at
  least two leaves.

The definitions are uniform in `t`, but they are identified with the source only for trees with
an internal root, that is, with at least two leaves, and the statements of the page are for those
trees: its least and greatest configurations need two lineages below the root. For a single leaf
the construction gives one root configuration, the empty one (`rootConfigs` is `{∅}`), whereas
Disanto and Rosenberg count no configuration at a leaf; and its one labeled history is the empty
list.

## Objects of the Cartesian product decomposition

The last sections define what Lappo and Rosenberg's decomposition of these lattices (Theorem 6,
Propositions 7 and 8) and their comparison of a gene tree and a species tree with different
topologies (Definition 9, Proposition 10, Theorem 11 and Corollary 12) are about; the results are
in `Domains.Biology.PopulationGenetics.AncestralConfigurationProduct`.

* `SubtreeRootConfig t`: the set `C(S)` with the source's convention for a single leaf, which has
  no root configuration (`RootConfig` gives it one, the empty configuration).
* `HatBoxGenerated`: the partial orders whose Hasse diagrams come from the empty and the one-node
  digraph by repeated use of `D₁ \widehat\square D₂`.
* `labelsBelow`, `Realization`, `rootConfigsIn`: the labels below a node, the realizations of a
  gene tree in a species tree with the same labels and possibly another topology (coalescent
  histories in the sense of Degnan and Salter), and the set `C(G, S)` of their root
  configurations.
* `Antipodal`, `antipodalConfig`: antipodal leaves, and the root configuration of `(G, G)` in which
  exactly the coalescences of non-antipodal lineages have happened.

## References

* E. Lappo and N. A. Rosenberg, "A lattice structure for ancestral configurations arising from
  the relationship between gene trees and species trees", Discrete Appl. Math. 343 (2024) 65–81;
  numbering as in arXiv:2111.10456v3, Section 2, Proposition 1, Proposition 2 and Theorem 3, and,
  for the last sections, Sections 7 and 9.
* F. Disanto and N. A. Rosenberg, "Enumeration of ancestral configurations for matching gene trees
  and species trees", J. Comput. Biol. 24 (2017) 831–850; Section 2.3.1 (no configuration at a
  leaf), as in arXiv:1610.07549v1.
* J. H. Degnan and L. A. Salter, "Gene tree distributions under the coalescent process",
  Evolution 59 (2005) 24–37.
* M. Steel, *Phylogeny: Discrete and Random Processes in Evolution*, SIAM, 2016, p. 45 (labeled
  histories).
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.AncestralConfiguration

open MathlibExt.Biology.Phylogenetics.TreeCount MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree
open MathlibExt.Biology.PopulationGenetics.CoalescentHistories
open List

variable {α : Type*}

/-! ### Realizations and root ancestral configurations -/

variable {t : PlaneTree α}

/-- **Lineages formed below the root of the species tree.** Let $t$ be a planar rooted binary
tree, the common labeled topology of a species tree $S$ and of a gene tree $G$ with one gene copy
per species, and let $R$ be a realization of $G$ in $S$, that is, a matching coalescent history of
the shape of $t$ (`MatchingCoalescentHistory`). The lineage of the gene tree above its node $x$ is
formed strictly below the root of the species tree when $x$ is a leaf, or $x$ is an internal node
placed on a branch other than the root branch (`MatchingCoalescentHistory.branch`). This reading
assumes that the root of the topology is internal; for a single leaf, whose root is that leaf and
has nothing below it, the condition holds formally for the root address. -/
def FormedBelowRoot (R : MatchingCoalescentHistory t.shape) (x : List Bool) : Prop :=
  x ∈ leafNodes t ∨ ∃ h : x ∈ internalNodes t, R.branch ⟨x, h⟩ ≠ []

instance (R : MatchingCoalescentHistory t.shape) : DecidablePred (FormedBelowRoot R) := fun x =>
  inferInstanceAs (Decidable (x ∈ leafNodes t ∨ ∃ h : x ∈ internalNodes t, R.branch ⟨x, h⟩ ≠ []))

/-- **The root ancestral configuration of a realization.** Let $R$ be a realization of a gene
tree $G$ in a species tree $S$ with the same labeled topology $t$, a matching coalescent history
of the shape of $t$ (`MatchingCoalescentHistory`). Its root ancestral
configuration is the set of gene lineages present just below the root of $S$, each named by the
address of its immediate descendant node of $G$: the nodes $x$ of $G$ other than its root whose
lineage is formed below the root of $S$ (`FormedBelowRoot`) while the parent of $x$
is not, that is, is placed on the root branch. For a single leaf, which has no node other than its
root, it is empty. -/
def rootConfig (R : MatchingCoalescentHistory t.shape) : Finset (List Bool) :=
  (nodes t).filter fun x => x ≠ [] ∧ FormedBelowRoot R x ∧ ¬ FormedBelowRoot R x.dropLast

/-- **Root ancestral configurations of a matching pair.** Let $t$ be a planar rooted binary tree,
the common labeled topology of a species tree $S$ and a gene tree $G$. This is the set of root
configurations of all realizations of $G$ in $S$. When the root of $t$ is internal (at least two
leaves), it is the set $C(S)$ of root ancestral configurations of $(G, S)$. For a single leaf it is
$\{\emptyset\}$, one empty configuration, whereas Disanto and Rosenberg count no configuration at
a leaf (Section 2.3.1). -/
def rootConfigs (t : PlaneTree α) : Set (Finset (List Bool)) :=
  Set.range (rootConfig (t := t))

/-- **One coalescence of lineages.** Let $t$ be the common labeled topology of a gene tree $G$
and a species tree, and let $a$, $b$ be sets of gene lineages, each named by the address of its
immediate descendant node of $G$. Then $b$ is obtained from $a$ by one coalescence when, for some
internal node $p$ of $G$, the set $a$ contains the two lineages above the children of $p$ and $b$
replaces them by the lineage above $p$. -/
def CoalescenceStep (t : PlaneTree α) (a b : Finset (List Bool)) : Prop :=
  ∃ p ∈ internalNodes t, p ++ [false] ∈ a ∧ p ++ [true] ∈ a ∧
    b = insert p ((a.erase (p ++ [false])).erase (p ++ [true]))

instance {t : PlaneTree α} {a b : Finset (List Bool)} : Decidable (CoalescenceStep t a b) := by
  unfold CoalescenceStep
  infer_instance

/-! ### Root configurations and lower sets of non-root internal nodes -/

section LowerSets

/-- **Addresses of a set of non-root internal nodes.** Let $t$ be a planar rooted binary tree and
$D$ a set of non-root internal nodes of $t$ closed under taking descendants. This is the set of
addresses of the nodes of $D$. -/
def addrSet (D : LowerSet (NonRootNode t)) : Set (List Bool) :=
  {x | ∃ u ∈ D, u.1.1 = x}

theorem mem_addrSet {D : LowerSet (NonRootNode t)} {u : NonRootNode t} :
    u.1.1 ∈ addrSet D ↔ u ∈ D :=
  ⟨fun ⟨_, hw, hwu⟩ => NonRootNode.ext hwu ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩

theorem ne_nil_of_mem_addrSet {D : LowerSet (NonRootNode t)} {x : List Bool}
    (hx : x ∈ addrSet D) : x ≠ [] := by
  obtain ⟨u, -, rfl⟩ := hx
  exact u.2

theorem mem_internalNodes_of_mem_addrSet {D : LowerSet (NonRootNode t)} {x : List Bool}
    (hx : x ∈ addrSet D) : x ∈ internalNodes t := by
  obtain ⟨u, -, rfl⟩ := hx
  exact u.1.2

-- An internal descendant of a node of a lower set is in the lower set.
theorem mem_addrSet_of_prefix {D : LowerSet (NonRootNode t)} {x y : List Bool}
    (hx : x ∈ addrSet D) (hy : y ∈ internalNodes t) (hxy : x <+: y) : y ∈ addrSet D := by
  obtain ⟨u, hu, rfl⟩ := hx
  have hy0 : y ≠ [] := fun h => u.2 (prefix_nil.1 (h ▸ hxy))
  exact ⟨⟨⟨y, hy⟩, hy0⟩, D.lower (NonRootNode.le_iff.2 hxy) hu, rfl⟩

open Classical in
/-- **The cut of a lower set of non-root internal nodes.** Let $t$ be the common labeled
topology of a gene tree and a species tree, and let $D$ be a set of non-root internal nodes closed
under taking descendants. These are the gene lineages present just below the root of the species
tree when exactly the nodes of $D$ coalesce below it: the nodes $x$ other than the root that are
leaves or in $D$, and whose parent is not in $D$. (This reading assumes that the root of the
topology is internal; for a single leaf the cut is empty.) -/
noncomputable def cutOf (D : LowerSet (NonRootNode t)) : Finset (List Bool) :=
  (nodes t).filter fun x => x ≠ [] ∧ (x ∈ leafNodes t ∨ x ∈ addrSet D) ∧ x.dropLast ∉ addrSet D

theorem mem_cutOf {D : LowerSet (NonRootNode t)} {x : List Bool} :
    x ∈ cutOf D ↔ x ∈ nodes t ∧ x ≠ [] ∧ (x ∈ leafNodes t ∨ x ∈ addrSet D) ∧
      x.dropLast ∉ addrSet D := by
  simp [cutOf]

/-- **The lower set of a set of lineages.** Let $t$ be the common labeled topology of a gene tree
and a species tree, and $c$ a set of gene lineages, named by the addresses of their immediate
descendant nodes. This is the set of non-root internal nodes of the gene tree that lie at or below
a lineage of $c$; it is closed under taking descendants. -/
def lowerSetOf (c : Finset (List Bool)) : LowerSet (NonRootNode t) :=
  ⟨{u | ∃ x ∈ c, x <+: u.1.1}, fun _ _ hvu ⟨x, hx, hxu⟩ => ⟨x, hx, hxu.trans hvu⟩⟩

theorem mem_lowerSetOf {c : Finset (List Bool)} {u : NonRootNode t} :
    u ∈ lowerSetOf c ↔ ∃ x ∈ c, x <+: u.1.1 :=
  Iff.rfl

theorem mem_addrSet_lowerSetOf {c : Finset (List Bool)} {x : List Bool} :
    x ∈ addrSet (lowerSetOf (t := t) c) ↔ x ∈ internalNodes t ∧ x ≠ [] ∧ ∃ y ∈ c, y <+: x :=
  ⟨fun ⟨u, hu, hux⟩ => hux ▸ ⟨u.1.2, u.2, hu⟩, fun ⟨hx, hx0, hy⟩ => ⟨⟨⟨x, hx⟩, hx0⟩, hy, rfl⟩⟩

theorem mem_addrSet_sup {D E : LowerSet (NonRootNode t)} {x : List Bool} :
    x ∈ addrSet (D ⊔ E) ↔ x ∈ addrSet D ∨ x ∈ addrSet E :=
  ⟨fun ⟨u, hu, hux⟩ => (LowerSet.mem_sup_iff.1 hu).imp (⟨u, ·, hux⟩) (⟨u, ·, hux⟩),
    fun h => h.elim (fun ⟨u, hu, hux⟩ => ⟨u, LowerSet.mem_sup_iff.2 (Or.inl hu), hux⟩)
      fun ⟨u, hu, hux⟩ => ⟨u, LowerSet.mem_sup_iff.2 (Or.inr hu), hux⟩⟩

theorem lowerSetOf_cutOf (D : LowerSet (NonRootNode t)) : lowerSetOf (cutOf D) = D := by
  ext u
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_lowerSetOf]
  constructor
  · rintro ⟨x, hx, hxu⟩
    obtain ⟨-, hx0, hxD, -⟩ := mem_cutOf.1 hx
    rcases hxD with hxl | hxD
    · exact absurd (eq_of_mem_leafNodes_of_prefix hxl (mem_nodes_of_mem_internalNodes u.1.2) hxu
        ▸ hxl) (notMem_leafNodes_of_mem_internalNodes u.1.2)
    · exact mem_addrSet.1 (mem_addrSet_of_prefix hxD u.1.2 hxu)
  · intro hu
    have hex : ∃ k, u.1.1.take k ∈ addrSet D := ⟨u.1.1.length, by
      rw [take_length]; exact mem_addrSet.2 hu⟩
    classical
    set k := Nat.find hex
    have hkD : u.1.1.take k ∈ addrSet D := Nat.find_spec hex
    have hklen : k ≤ u.1.1.length := Nat.find_min' hex (by rw [take_length]; exact mem_addrSet.2 hu)
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, take_zero] at hkD
      exact ne_nil_of_mem_addrSet hkD rfl
    refine ⟨u.1.1.take k, mem_cutOf.2 ⟨mem_nodes_of_prefix
      (mem_nodes_of_mem_internalNodes u.1.2) (take_prefix _ _), ne_nil_of_mem_addrSet hkD,
      Or.inr hkD, ?_⟩, take_prefix _ _⟩
    have hdrop : (u.1.1.take k).dropLast = u.1.1.take (k - 1) := by
      rw [dropLast_eq_take, length_take, take_take, min_eq_left hklen]
      congr 1
      omega
    rw [hdrop]
    exact Nat.find_min hex (by omega)

theorem cutOf_injective : Function.Injective (cutOf (t := t)) := fun D D' h => by
  rw [← lowerSetOf_cutOf D, ← lowerSetOf_cutOf D', h]

open Classical in
/-- **The realization of a lower set of non-root internal nodes.** Let $t$ be the common labeled
topology of a gene tree and a species tree, and $D$ a set of non-root internal nodes closed under
taking descendants. In this realization each node of $D$ is placed on the branch directly above
the species node with the same leaves, and every other internal node on the root branch. -/
noncomputable def realizationOf (D : LowerSet (NonRootNode t)) :
    MatchingCoalescentHistory t.shape :=
  MatchingCoalescentHistory.ofPrefix (fun u => if u.1 ∈ addrSet D then u.1 else [])
    (fun u => by split_ifs <;> simp) fun u v huv => by
      by_cases hu : u.1 ∈ addrSet D
      · have hv : v.1 ∈ addrSet D := mem_addrSet_of_prefix hu v.2 huv
        simp only [hu, hv, ite_true]
        exact huv
      · simp only [hu, ite_false]
        exact nil_prefix

theorem formedBelowRoot_realizationOf {D : LowerSet (NonRootNode t)} {x : List Bool} :
    FormedBelowRoot (realizationOf D) x ↔ x ∈ leafNodes t ∨ x ∈ addrSet D := by
  unfold FormedBelowRoot
  constructor
  · rintro (hl | ⟨hx, hb⟩)
    · exact Or.inl hl
    · by_cases hD : x ∈ addrSet D
      · exact Or.inr hD
      · simp [realizationOf, hD] at hb
  · rintro (hl | hD)
    · exact Or.inl hl
    · exact Or.inr ⟨mem_internalNodes_of_mem_addrSet hD, by
        simp [realizationOf, hD, ne_nil_of_mem_addrSet hD]⟩

theorem rootConfig_realizationOf (D : LowerSet (NonRootNode t)) :
    rootConfig (realizationOf D) = cutOf D := by
  ext x
  simp only [rootConfig, Finset.mem_filter, mem_cutOf, formedBelowRoot_realizationOf, not_or]
  constructor
  · rintro ⟨hn, h0, hf, -, hd⟩
    exact ⟨hn, h0, hf, hd⟩
  · rintro ⟨hn, h0, hf, hd⟩
    exact ⟨hn, h0, hf, notMem_leafNodes_of_mem_internalNodes (dropLast_mem_internalNodes hn h0),
      hd⟩

/-- **The internal nodes a realization places below the root.** Let $R$ be a realization of a gene
tree in a species tree with the same labeled topology $t$. This is the set of non-root internal
nodes of the gene tree that $R$ places on branches other than the root branch; it is closed under
taking descendants. -/
def lowerSetOfRealization (R : MatchingCoalescentHistory t.shape) : LowerSet (NonRootNode t) :=
  ⟨{u | R.branch ⟨u.1.1, u.1.2⟩ ≠ []}, fun u v hvu hu hv => hu (by
    have := R.branch_mono ⟨u.1.1, u.1.2⟩ ⟨v.1.1, v.1.2⟩ (NonRootNode.le_iff.1 hvu)
    rw [show R.branch ⟨v.1.1, v.1.2⟩ = [] from hv] at this
    exact prefix_nil.1 this)⟩

theorem formedBelowRoot_iff (R : MatchingCoalescentHistory t.shape) {x : List Bool} :
    FormedBelowRoot R x ↔ x ∈ leafNodes t ∨ x ∈ addrSet (lowerSetOfRealization R) := by
  unfold FormedBelowRoot
  constructor
  · rintro (hl | ⟨hx, hb⟩)
    · exact Or.inl hl
    · have hx0 : x ≠ [] := by
        rintro rfl
        exact hb (R.branch_nil hx)
      exact Or.inr ⟨⟨⟨x, hx⟩, hx0⟩, hb, rfl⟩
  · rintro (hl | ⟨u, hu, rfl⟩)
    · exact Or.inl hl
    · exact Or.inr ⟨u.1.2, hu⟩

theorem rootConfig_eq_cutOf (R : MatchingCoalescentHistory t.shape) :
    rootConfig R = cutOf (lowerSetOfRealization R) := by
  ext x
  simp only [rootConfig, Finset.mem_filter, mem_cutOf, formedBelowRoot_iff, not_or]
  constructor
  · rintro ⟨hn, h0, hf, -, hd⟩
    exact ⟨hn, h0, hf, hd⟩
  · rintro ⟨hn, h0, hf, hd⟩
    exact ⟨hn, h0, hf, notMem_leafNodes_of_mem_internalNodes (dropLast_mem_internalNodes hn h0),
      hd⟩

theorem rootConfigs_eq_range_cutOf : rootConfigs t = Set.range (cutOf (t := t)) := by
  ext c
  constructor
  · rintro ⟨R, rfl⟩
    exact ⟨lowerSetOfRealization R, (rootConfig_eq_cutOf R).symm⟩
  · rintro ⟨D, rfl⟩
    exact ⟨realizationOf D, rootConfig_realizationOf D⟩

theorem mem_rootConfigs_iff {c : Finset (List Bool)} :
    c ∈ rootConfigs t ↔ ∃ D : LowerSet (NonRootNode t), cutOf D = c := by
  rw [rootConfigs_eq_range_cutOf]
  rfl

theorem lowerSetOf_le_of_coalescenceStep {a b : Finset (List Bool)}
    (h : CoalescenceStep t a b) : lowerSetOf (t := t) a ≤ lowerSetOf b := by
  obtain ⟨p, -, -, -, rfl⟩ := h
  rintro u ⟨x, hx, hxu⟩
  by_cases hx0 : x = p ++ [false]
  · exact ⟨p, Finset.mem_insert_self _ _, (prefix_append p [false]).trans (hx0 ▸ hxu)⟩
  by_cases hx1 : x = p ++ [true]
  · exact ⟨p, Finset.mem_insert_self _ _, (prefix_append p [true]).trans (hx1 ▸ hxu)⟩
  exact ⟨x, by simp [hx, hx0, hx1], hxu⟩

theorem lowerSetOf_le_of_reflTransGen {a b : Finset (List Bool)}
    (h : Relation.ReflTransGen (CoalescenceStep t) a b) : lowerSetOf (t := t) a ≤ lowerSetOf b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (lowerSetOf_le_of_coalescenceStep hbc)

theorem coalescenceStep_cutOf_of_covBy {A B : LowerSet (NonRootNode t)} (h : A ⋖ B) :
    CoalescenceStep t (cutOf A) (cutOf B) := by
  obtain ⟨w, hwA, hB⟩ := LowerSet.covBy_iff_exists_insert.1 h
  replace hB := hB.symm
  have hqi : w.1.1 ∈ internalNodes t := w.1.2
  have hq0 : w.1.1 ≠ [] := w.2
  have haddrB : addrSet B = insert w.1.1 (addrSet A) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← SetLike.mem_coe, hB] at hu
      rcases hu with rfl | hu
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨w, by rw [← SetLike.mem_coe, hB]; exact Set.mem_insert _ _, rfl⟩
      · exact ⟨u, by rw [← SetLike.mem_coe, hB]; exact Set.mem_insert_of_mem _ hu, rfl⟩
  have hqA : w.1.1 ∉ addrSet A := fun h => hwA (mem_addrSet.1 h)
  have hchild : ∀ b : Bool, w.1.1 ++ [b] ∈ cutOf A := by
    intro b
    have hc : w.1.1 ++ [b] ∈ nodes t := append_singleton_mem_nodes hqi b
    refine mem_cutOf.2 ⟨hc, by simp, ?_, by simpa using hqA⟩
    rcases mem_nodes_iff_or.1 hc with hci | hcl
    · right
      have hcB : w.1.1 ++ [b] ∈ addrSet B :=
        mem_addrSet_of_prefix (haddrB ▸ Set.mem_insert _ _) hci (prefix_append _ _)
      rw [haddrB] at hcB
      rcases hcB with hcB | hcB
      · simp at hcB
      · exact hcB
    · exact Or.inl hcl
  refine ⟨w.1.1, hqi, hchild false, hchild true, ?_⟩
  ext x
  rw [mem_cutOf, haddrB, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase, mem_cutOf]
  by_cases hxq : x = w.1.1
  · subst hxq
    simp only [true_or, iff_true]
    refine ⟨mem_nodes_of_mem_internalNodes hqi, hq0, Or.inr (Set.mem_insert _ _), ?_⟩
    rintro (h | h)
    · have := congrArg List.length h
      rw [length_dropLast] at this
      have : 0 < w.1.1.length := length_pos_iff.2 hq0
      omega
    · exact hqA (mem_addrSet_of_prefix h hqi (dropLast_prefix _))
  · have hchild_iff : (x ≠ [] ∧ x.dropLast = w.1.1) ↔
        (x = w.1.1 ++ [false] ∨ x = w.1.1 ++ [true]) := by
      constructor
      · rintro ⟨hx0, hxd⟩
        rw [← dropLast_append_getLast hx0, hxd]
        cases x.getLast hx0 <;> simp
      · rintro (rfl | rfl) <;> simp
    simp only [hxq, false_or, Set.mem_insert_iff]
    by_cases hxc : x ≠ [] ∧ x.dropLast = w.1.1
    · have h01 := hchild_iff.1 hxc
      constructor
      · rintro ⟨-, -, -, hd⟩
        exact absurd (Or.inl hxc.2) hd
      · rintro ⟨h1, h0, -⟩
        rcases h01 with h | h
        · exact absurd h h0
        · exact absurd h h1
    · have h01 : x ≠ w.1.1 ++ [true] ∧ x ≠ w.1.1 ++ [false] := by
        constructor <;> intro h <;> exact hxc (hchild_iff.2 (by simp [h]))
      simp only [h01, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro ⟨hn, hx0, hxl, hd⟩
        exact ⟨hn, hx0, hxl, fun h => hd (Or.inr h)⟩
      · rintro ⟨hn, hx0, hxl, hd⟩
        exact ⟨hn, hx0, hxl, fun h => h.elim (fun h => hxc ⟨hx0, h⟩) hd⟩

end LowerSets

/-! ### The lattice of root configurations -/

/-- **Root ancestral configurations as a type.** Let $t$ be the common labeled topology of a
species tree $S$ and a gene tree $G$. This is the set of root configurations (`rootConfigs`) as a
type, ordered by coalescence: $a \le b$ when $b$ is obtained from $a$ by coalescing some (possibly
no) lineages, that is, by a finite sequence of `CoalescenceStep`s
(`RootConfig.le_iff_reflTransGen`). When the root of $t$ is internal, it is the set $C(S)$ of root
ancestral configurations; for a single leaf it has one element, the empty configuration. -/
def RootConfig (t : PlaneTree α) : Type := {c : Finset (List Bool) // c ∈ rootConfigs t}

namespace RootConfig

theorem ext {a b : RootConfig t} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

theorem exists_cutOf_eq (a : RootConfig t) : ∃ D : LowerSet (NonRootNode t), cutOf D = a.1 :=
  mem_rootConfigs_iff.1 a.2

theorem cutOf_lowerSetOf (a : RootConfig t) : cutOf (lowerSetOf (t := t) a.1) = a.1 := by
  obtain ⟨D, hD⟩ := a.exists_cutOf_eq
  rw [← hD, lowerSetOf_cutOf]

theorem reflTransGen_iff (a b : RootConfig t) :
    Relation.ReflTransGen (CoalescenceStep t) a.1 b.1 ↔
      lowerSetOf (t := t) a.1 ≤ lowerSetOf b.1 := by
  refine ⟨lowerSetOf_le_of_reflTransGen, fun h => ?_⟩
  classical
  let := Fintype.toLocallyFiniteOrder (α := LowerSet (NonRootNode t))
  rw [← a.cutOf_lowerSetOf, ← b.cutOf_lowerSetOf]
  exact (le_iff_reflTransGen_covBy.1 h).lift cutOf fun _ _ h => coalescenceStep_cutOf_of_covBy h

/-- Root configurations are ordered by coalescence: `a ≤ b` when `b` is obtained from `a` by a
finite sequence of coalescences. -/
instance instPartialOrder : PartialOrder (RootConfig t) where
  le a b := Relation.ReflTransGen (CoalescenceStep t) a.1 b.1
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ hab hbc := hab.trans hbc
  le_antisymm a b hab hba := by
    refine ext ?_
    rw [← a.cutOf_lowerSetOf, ← b.cutOf_lowerSetOf,
      le_antisymm ((reflTransGen_iff a b).1 hab) ((reflTransGen_iff b a).1 hba)]

theorem le_iff_reflTransGen {a b : RootConfig t} :
    a ≤ b ↔ Relation.ReflTransGen (CoalescenceStep t) a.1 b.1 :=
  Iff.rfl

/-- **Root configurations are lower sets of non-root internal nodes.** Let $t$ be the common
labeled topology of a species tree $S$ and a gene tree $G$. Sending a root configuration to the
set of non-root internal nodes of $G$ at or below its lineages is an order isomorphism from the
root configurations (`RootConfig t`), ordered by coalescence, onto the lattice of lower sets of the
non-root internal nodes of $G$ ordered by descent; its inverse sends a lower set $D$ to its cut
(`cutOf`), the lineages just below the root of $S$ when exactly the nodes of $D$ coalesce below
it. This holds for every $t$; it concerns the source's $C(S)$ when the root of $t$ is internal,
while for a single leaf both sides have one element, the empty configuration and the empty lower
set. -/
noncomputable def orderIso (t : PlaneTree α) : RootConfig t ≃o LowerSet (NonRootNode t) where
  toFun a := lowerSetOf a.1
  invFun D := ⟨cutOf D, mem_rootConfigs_iff.2 ⟨D, rfl⟩⟩
  left_inv a := ext a.cutOf_lowerSetOf
  right_inv D := lowerSetOf_cutOf D
  map_rel_iff' := (reflTransGen_iff _ _).symm

theorem coe_orderIso_symm (D : LowerSet (NonRootNode t)) : ((orderIso t).symm D).1 = cutOf D :=
  rfl

instance : Finite (RootConfig t) :=
  Finite.of_equiv _ (orderIso t).symm.toEquiv

/-- **Root configurations form a lattice**, with the lattice operations transported from the
lower sets of non-root internal nodes (`RootConfig.orderIso`). -/
noncomputable instance instLattice : Lattice (RootConfig t) :=
  (orderIso t).symm.toGaloisInsertion.liftLattice

/-- **Root configurations form a bounded lattice**, with least and greatest elements transported
from the lower sets of non-root internal nodes (`RootConfig.orderIso`). -/
noncomputable instance instBoundedOrder : BoundedOrder (RootConfig t) :=
  (orderIso t).symm.toGaloisInsertion.liftBoundedOrder

-- The join of two root configurations is the cut of the union of their lower sets of non-root
-- internal nodes: coalesce, below the root, every node that either configuration has coalesced.
theorem coe_sup (a b : RootConfig t) :
    (a ⊔ b).1 = cutOf (lowerSetOf (t := t) a.1 ⊔ lowerSetOf b.1) :=
  rfl

theorem coe_bot_node (l r : PlaneTree α) :
    (⊥ : RootConfig (.node l r)).1 = leafNodes (.node l r) := by
  rw [← (orderIso _).symm.map_bot, coe_orderIso_symm]
  ext x
  rw [mem_cutOf]
  have h0 : addrSet (⊥ : LowerSet (NonRootNode (.node l r))) = ∅ := by
    ext x
    simp [addrSet]
  simp only [h0, Set.mem_empty_iff_false, or_false, not_false_eq_true, and_true]
  constructor
  · exact fun h => h.2.2
  · intro h
    exact ⟨mem_nodes_of_mem_leafNodes h, fun h0 => nil_notMem_leafNodes_node l r (h0 ▸ h), h⟩

theorem coe_top_node (l r : PlaneTree α) :
    (⊤ : RootConfig (.node l r)).1 = {[false], [true]} := by
  rw [← (orderIso _).symm.map_top, coe_orderIso_symm]
  ext x
  rw [mem_cutOf]
  have h1 : addrSet (⊤ : LowerSet (NonRootNode (.node l r))) =
      {x | x ∈ internalNodes (.node l r) ∧ x ≠ []} := by
    ext x
    constructor
    · rintro ⟨u, -, rfl⟩
      exact ⟨u.1.2, u.2⟩
    · rintro ⟨hx, hx0⟩
      exact ⟨⟨⟨x, hx⟩, hx0⟩, LowerSet.mem_top, rfl⟩
  simp only [h1, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hn, hx0, -, hd⟩
    have hd0 : x.dropLast = [] := by
      by_contra h
      exact hd ⟨dropLast_mem_internalNodes hn hx0, h⟩
    rw [← dropLast_append_getLast hx0, hd0]
    cases x.getLast hx0 <;> simp
  · rintro (rfl | rfl) <;>
      exact ⟨singleton_mem_nodes_node l r _, by simp,
        (mem_nodes_iff_or.1 (singleton_mem_nodes_node l r _)).symm.imp_right fun h => ⟨h, by simp⟩,
        by simp⟩

end RootConfig

/-! ### Labeled histories and maximal chains -/

/-- **Labeled histories.** Let $t$ be a planar rooted binary tree. A labeled history of $t$ is a
linear ordering of its internal nodes compatible with ancestry: a list of the internal nodes of
$t$ in which every internal node occurs exactly once and no node occurs before one of its proper
descendants (if $u$ comes before $v$, then $v$ is not a proper descendant of $u$). The list
records the order of the coalescences forward from the leaves: if $t$ has an internal root, that
root comes last; for a single leaf the history is empty. These lists are the linear extensions
(`linearExtensionLists`) of the internal nodes ordered by descent (`PlaneTree.InternalNode`). -/
abbrev labeledHistories (t : PlaneTree α) : Set (List (InternalNode t)) :=
  linearExtensionLists (InternalNode t)

theorem mem_labeledHistories {t : PlaneTree α} {h : List (InternalNode t)} :
    h ∈ labeledHistories t ↔ h.Nodup ∧ (∀ u, u ∈ h) ∧ h.Pairwise fun u v => ¬ v < u :=
  Iff.rfl

namespace RootConfig

/-- **Maximal chains of root configurations are Hasse paths.** Let $t$ be the common labeled
topology of a species tree $S$ and a gene tree. The maximal chains of the lattice of root
configurations (`RootConfig t`) are in bijection with the directed paths from its least to its
greatest element in its Hasse diagram, a maximal chain being the set of vertices of its path. When
the root of $t$ is internal, this lattice is the source's $C(S)$; for a single leaf it has one
element, the empty configuration, and both sides have one element. -/
noncomputable def flagEquivHassePaths (t : PlaneTree α) :
    Flag (RootConfig t) ≃ hassePaths (RootConfig t) :=
  Flag.equivHassePaths

/-- **Hasse paths of root configurations are labeled histories.** Let $S$ be a species tree with
at least two leaves and labeled topology `node l r`, with a gene tree of the same topology. The
directed paths from the least to the greatest element in the Hasse diagram of the lattice $C(S)$
of root configurations are in bijection with the labeled histories of $S$: each step of a path
coalesces two sibling lineages into their parent, a non-root internal node, and the path lists
these nodes, each after its descendants; the root comes last. -/
noncomputable def hassePathsEquivLabeledHistories (l r : PlaneTree α) :
    hassePaths (RootConfig (.node l r)) ≃ labeledHistories (.node l r) :=
  (flagEquivHassePaths _).symm.trans <|
    (Flag.map (orderIso _)).trans <|
      Flag.equivHassePaths.trans <|
        LowerSet.linearExtensionListsEquivHassePaths.symm.trans <|
          linearExtensionListsEquivOfIsTop (InternalNode.isTop_root l r) _
            InternalNode.ne_nil_iff_ne_root

end RootConfig

/-- **Root ancestral configurations form a lattice whose maximal chains are labeled histories**
(Lappo and Rosenberg, Proposition 1, Proposition 2 and Theorem 3). Let $S$ be a rooted binary
leaf-labeled species tree topology with at least two leaves, given as `node l r`, and let a gene
tree $G$ with the same labeled topology evolve in $S$, one gene copy per species. Order the set
$C(S)$ of root ancestral configurations by coalescence: $a \preceq b$ when $b$ is obtained from
$a$ by coalescing some (possibly no) lineages, each coalescence replacing the two lineages above
the children of an internal node of $G$ by the lineage above that node. Then

* $(C(S), \preceq)$ is a lattice: any two root configurations have a least upper bound and a
  greatest lower bound;
* it is bounded, its least element is the configuration of all leaf lineages, and its greatest
  element is the configuration of the two lineages immediately descended from the root;
* the maximal chains of $C(S)$ are in bijection with the directed paths from the least to the
  greatest element in the Hasse diagram of $C(S)$, and these paths are in bijection with the
  labeled histories of $S$, the linear orderings of its internal nodes compatible with
  ancestry. -/
theorem rootConfig_lattice_maxChains_labeledHistories (l r : PlaneTree α) :
    (∀ a b : RootConfig (.node l r),
      a ≤ b ↔ Relation.ReflTransGen (CoalescenceStep (.node l r)) a.1 b.1) ∧
    (∀ a b : RootConfig (.node l r), IsLUB {a, b} (a ⊔ b) ∧ IsGLB {a, b} (a ⊓ b)) ∧
    (⊥ : RootConfig (.node l r)).1 = leafNodes (.node l r) ∧
    (⊤ : RootConfig (.node l r)).1 = {[false], [true]} ∧
    Nonempty (Flag (RootConfig (.node l r)) ≃ hassePaths (RootConfig (.node l r))) ∧
    Nonempty (hassePaths (RootConfig (.node l r)) ≃ labeledHistories (.node l r)) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => ⟨isLUB_pair, isGLB_pair⟩, RootConfig.coe_bot_node l r,
    RootConfig.coe_top_node l r, ⟨RootConfig.flagEquivHassePaths _⟩,
    ⟨RootConfig.hassePathsEquivLabeledHistories l r⟩⟩

/-! ### Root configurations of the root subtrees -/

-- A tree with at least two leaves has no empty root configuration: the least one is the set of its
-- leaves, and a coalescence step leaves a lineage.
theorem RootConfig.nonempty_node {l r : PlaneTree α} (a : RootConfig (.node l r)) :
    a.1.Nonempty := by
  have key : ∀ c, Relation.ReflTransGen (CoalescenceStep (.node l r))
      (⊥ : RootConfig (.node l r)).1 c → c.Nonempty := by
    intro c h
    induction h with
    | refl =>
      rw [RootConfig.coe_bot_node]
      obtain ⟨x, hx, -⟩ := exists_mem_leafNodes_of_mem_nodes (t := .node l r) (p := [])
        (by simp [nodes])
      exact ⟨x, hx⟩
    | tail _ hbc _ =>
      obtain ⟨p, -, -, -, rfl⟩ := hbc
      exact Finset.insert_nonempty _ _
  exact key _ (RootConfig.le_iff_reflTransGen.1 bot_le)

-- The only root configuration of a single leaf is the empty one.
theorem RootConfig.eq_empty_leaf {b : α} (a : RootConfig (.leaf b)) : a.1 = ∅ := by
  obtain ⟨D, hD⟩ := a.exists_cutOf_eq
  rw [← hD]
  ext x
  simp only [mem_cutOf, nodes, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨h, h', -⟩
  exact h' h

/-- **Root configurations of a tree, with none for a single leaf.** Let $t$ be a planar rooted
binary tree, the common labeled topology of a species tree $S$ and a gene tree. These are the
nonempty root configurations of the matching pair (`RootConfig t`), ordered by coalescence: all
of them when the root of $t$ is internal, and none when $t$ is a single leaf, whose only root
configuration is the empty one. This is the set $C(S)$ of Lappo and Rosenberg (Section 7), who,
after Disanto and Rosenberg (Section 2.3.1), define $C(S)$ to be empty for a tree with one leaf;
its Hasse diagram is their $D(S)$, the empty digraph for a single leaf. -/
def SubtreeRootConfig (t : PlaneTree α) : Type :=
  {a : RootConfig t // a.1.Nonempty}

namespace SubtreeRootConfig

variable {t : PlaneTree α}

instance : PartialOrder (SubtreeRootConfig t) :=
  Subtype.partialOrder _

instance : Finite (SubtreeRootConfig t) :=
  Subtype.finite

instance {b : α} : IsEmpty (SubtreeRootConfig (.leaf b)) :=
  ⟨fun x => by simpa [RootConfig.eq_empty_leaf x.1] using x.2⟩

-- For a tree with at least two leaves, these are all its root configurations, with the same order.
def orderIsoNode (l r : PlaneTree α) : SubtreeRootConfig (.node l r) ≃o RootConfig (.node l r) where
  toFun a := a.1
  invFun a := ⟨a, a.nonempty_node⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end SubtreeRootConfig

/-! ### Diagrams generated by hat-box products -/

/-- **Diagrams generated by hat-box products.** The finite partial orders whose Hasse diagrams are
obtained, up to isomorphism, from the empty digraph and the one-node digraph by repeated use of
Lappo and Rosenberg's operation $D_1 \mathbin{\widehat\square} D_2 = \widehat{D_1} \mathbin\square
\widehat{D_2}$ (Section 7). Here $\widehat D$ is the digraph $D$ with a new node $m'$ and an edge
$m \to m'$ from its maximal node $m$ (a single node when $D$ is empty), and $G \mathbin\square H$
is the Cartesian product of digraphs: its vertices are the pairs $(u, v)$ of vertices of $G$ and
$H$, with an edge $(u, v) \to (u', v')$ when $u = u'$ and $v \to v'$ in $H$, or $v = v'$ and
$u \to u'$ in $G$. For partial orders $P$ and $Q$, the Hasse diagram of `WithTop P × WithTop Q`
is the Cartesian product of those of `WithTop P` and `WithTop Q` (`Prod.covBy_iff`), and that of
`WithTop P` has the edges of the diagram of $P$ and one from each maximal element of $P$ to the
new top (`WithTop.coe_covBy_coe`, `WithTop.coe_covBy_top`); so a partial order isomorphic to
`WithTop P × WithTop Q` has the diagram $D(P) \mathbin{\widehat\square} D(Q)$ when $P$ and $Q$
have at most one maximal element each, as the empty and one-element orders do, and so does
`WithTop P × WithTop Q`, whose greatest element is `(⊤, ⊤)`. Partial orders are taken up to order
isomorphism, which for finite partial orders is isomorphism of their Hasse diagrams: the order of
a finite partial order is the reflexive transitive closure of its covering relation
(`le_iff_reflTransGen_covBy`). -/
inductive HatBoxGenerated : (P : Type) → [PartialOrder P] → Prop
  /-- The empty digraph, the Hasse diagram of an empty partial order. -/
  | empty (P : Type) [PartialOrder P] [IsEmpty P] : HatBoxGenerated P
  /-- The one-node digraph, the Hasse diagram of a one-element partial order. -/
  | single (P : Type) [PartialOrder P] [Unique P] : HatBoxGenerated P
  /-- A partial order isomorphic to `WithTop P × WithTop Q`, whose Hasse diagram is
  $D(P) \mathbin{\widehat\square} D(Q)$, for `P` and `Q` in the class. -/
  | hatBox (P Q R : Type) [PartialOrder P] [PartialOrder Q] [PartialOrder R] :
      HatBoxGenerated P → HatBoxGenerated Q → (R ≃o WithTop P × WithTop Q) → HatBoxGenerated R

/-! ### Realizations of a gene tree in a species tree with another topology -/

/-- **Leaf labels below a node.** Let $t$ be a planar rooted binary tree with leaves labeled by
$\alpha$. This is the multiset of the labels of the leaves of $t$ at or below its node with address
$p$, and the empty multiset when $t$ has no node with address $p$. -/
def labelsBelow (t : PlaneTree α) (p : List Bool) : Multiset α :=
  ((subtreeAt t p).map leaves).getD 0

theorem labelsBelow_nil (t : PlaneTree α) : labelsBelow t [] = t.leaves := by
  cases t <;> rfl

theorem labelsBelow_node_false (l r : PlaneTree α) (p : List Bool) :
    labelsBelow (.node l r) (false :: p) = labelsBelow l p :=
  rfl

theorem labelsBelow_node_true (l r : PlaneTree α) (p : List Bool) :
    labelsBelow (.node l r) (true :: p) = labelsBelow r p :=
  rfl

theorem labelsBelow_le_leaves : ∀ (t : PlaneTree α) (p : List Bool), labelsBelow t p ≤ t.leaves
  | t, [] => (labelsBelow_nil t).le
  | .leaf _, _ :: _ => Multiset.zero_le _
  | .node l r, false :: p =>
    (labelsBelow_le_leaves l p).trans (Multiset.le_add_right l.leaves r.leaves)
  | .node l r, true :: p =>
    (labelsBelow_le_leaves r p).trans (Multiset.le_add_left r.leaves l.leaves)

-- The labels below a node are labels below each of its ancestors.
theorem labelsBelow_le_of_prefix {t : PlaneTree α} {p q : List Bool} (h : p <+: q) :
    labelsBelow t q ≤ labelsBelow t p := by
  obtain ⟨s, rfl⟩ := h
  unfold labelsBelow
  rw [subtreeAt_append]
  cases subtreeAt t p with
  | none => exact le_rfl
  | some u => exact labelsBelow_le_leaves u s

/-- **Realizations of a gene tree in a species tree.** Let $G$ and $S$ be planar rooted binary
trees, a gene tree and a species tree whose leaves carry the same labels, one gene copy per
species. A realization of $G$ in $S$, a coalescent history in the sense of Degnan and Salter,
places each internal node $u$ of $G$ (a coalescence of gene lineages) on a branch of $S$, named by
the address $b(u)$ of the species node at its lower end, the empty address naming the root branch
above the root of $S$, so that (a) the label of every leaf below $u$ in $G$ is the label of a leaf
below the branch $b(u)$ in $S$, and (b) whenever $v$ descends from $u$ in $G$, the branch $b(v)$
lies at or below the branch $b(u)$ in $S$: $b(u)$ is a prefix of $b(v)$. -/
def Realization (G S : PlaneTree α) : Type :=
  {b : internalNodes G → nodes S //
    (∀ u, ∀ x ∈ labelsBelow G u.1, x ∈ labelsBelow S (b u).1) ∧
      ∀ u v : internalNodes G, u.1 <+: v.1 → (b u).1 <+: (b v).1}

open Classical in
/-- **Root ancestral configurations of a gene tree in a species tree.** Let $G$ and $S$ be planar
rooted binary trees, a gene tree and a species tree whose leaves carry the same labels. This is
the set $C(G, S)$ of the root configurations of all realizations of $G$ in $S$ (`Realization`).
The root configuration of a realization is the set of gene lineages present just below the root
of $S$, each named by the address of its immediate descendant node of $G$: the nodes $x$ of $G$
other than its root whose lineage is formed below the root of $S$, because $x$ is a leaf or is
placed on a branch other than the root branch, while the parent of $x$ is placed on the root
branch. -/
noncomputable def rootConfigsIn (G S : PlaneTree α) : Set (Finset (List Bool)) :=
  Set.range fun R : Realization G S =>
    let formedBelow : List Bool → Prop := fun x =>
      x ∈ leafNodes G ∨ ∃ h : x ∈ internalNodes G, (R.1 ⟨x, h⟩).1 ≠ []
    (nodes G).filter fun x => x ≠ [] ∧ formedBelow x ∧ ¬ formedBelow x.dropLast

/-- **Antipodal leaves.** Let $S$ be a planar rooted binary tree, a species tree, with leaves
labeled by $\alpha$. Two labels $x$ and $y$ are antipodal in $S$ when one labels a leaf below the
left child of the root of $S$ and the other a leaf below its right child, that is, when the leaves
they label lie in different subtrees of the root. For a gene tree $G$ whose leaves carry the same
labels, two leaves of $G$ are antipodal for the pair $(G, S)$ when their labels are antipodal in
$S$ (Lappo and Rosenberg, Definition 9). A single leaf has no antipodal pair. -/
def Antipodal (S : PlaneTree α) (x y : α) : Prop :=
  x ∈ labelsBelow S [false] ∧ y ∈ labelsBelow S [true] ∨
    x ∈ labelsBelow S [true] ∧ y ∈ labelsBelow S [false]

-- Antipodality is decidable for labels with decidable equality.
instance [DecidableEq α] (S : PlaneTree α) : DecidableRel (Antipodal S) :=
  fun x y => by
    unfold Antipodal
    infer_instance

-- The non-root internal nodes of `G` below which no two leaves are antipodal in `S`: those that
-- have coalesced below the root in `antipodalConfig G S`.
def nonAntipodalNodes (G S : PlaneTree α) : LowerSet (NonRootNode G) :=
  ⟨{u | ∀ x ∈ labelsBelow G u.1.1, ∀ y ∈ labelsBelow G u.1.1, ¬ Antipodal S x y},
    fun _ _ hvu hu x hx y hy =>
      hu x (Multiset.mem_of_le (labelsBelow_le_of_prefix hvu) hx) y
        (Multiset.mem_of_le (labelsBelow_le_of_prefix hvu) hy)⟩

/-- **The configuration in which exactly the non-antipodal lineages have coalesced.** Let $G$ and
$S$ be planar rooted binary trees, a gene tree and a species tree whose leaves carry the same
labels. This is the root configuration of the matching pair $(G, G)$ (`RootConfig G`) in which a
non-root internal node $u$ of $G$ has coalesced below the root exactly when no two leaves below
$u$ are antipodal for $(G, S)$ (`Antipodal`): every coalescence of two non-antipodal lineages, and
no other, has happened, two lineages being antipodal when some leaf below one and some leaf below
the other are antipodal (Lappo and Rosenberg, Definition 9). Its lineages are the maximal such
nodes and the leaves below none of them, as `cutOf` gives them. This is the configuration
$\mathbf c$ of Lappo and Rosenberg's Theorem 11, whose statement speaks of the coalescence of the
non-antipodal pairs of leaves; their Definition 9 also defines antipodal lineages, and their proof
of Theorem 11 reads the statement with lineages, as here. -/
noncomputable def antipodalConfig (G S : PlaneTree α) : RootConfig G :=
  (RootConfig.orderIso G).symm (nonAntipodalNodes G S)

end Domains.Biology.PopulationGenetics.AncestralConfiguration
