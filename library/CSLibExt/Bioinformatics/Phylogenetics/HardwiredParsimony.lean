/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph

/-!
# Hardwired parsimony as a minimum multiterminal cut

A phylogenetic network on a finite set `X` of taxa is modelled by its multigraph: an edge-indexed
multigraph `N : EdgeIndexedMultigraph (I ⊕ X) E` whose nodes are the elements of `I`, the nodes
that are not leaves, and the leaves, identified with their labels in `X`. For a rooted network,
`N` is the underlying undirected multigraph: the score below compares the states at the two ends
of each edge, so the orientation of the edges plays no role. `IsRootedPhylogeneticNetwork` and
`IsUnrootedPhylogeneticNetwork` record the two kinds of phylogenetic network.

A character with states `S` is a map `α : X → S`. An extension of `α` assigns a state to every
node and agrees with `α` on the leaves (`IsExtension`), and the **hardwired parsimony score**
`hardwiredScore N α` is the least number of edges whose ends receive different states under an
extension (`changeCount`). Merging, for each state `s`, all leaves of state `s` into one terminal
gives the multigraph `mergeLeaves N α` on `I ⊕ S`, with the same edges as `N`. Fischer, van
Iersel, Kelk and Scornavacca show (their Theorem 3.1, p. 7, for phylogenetic networks) that this
score equals the least size of a multiterminal cut of this multigraph, a set of edges whose
removal leaves the terminals in pairwise different connected components (`IsMultiterminalCut`,
`minMultiterminalCut`).

On a rooted binary tree `t` of `FelsensteinPruning`, with internal nodes `TreeInternal t`, leaves
`TreeLeaf t` labelled by `treeLeafLabel t`, and multigraph `treeNetwork t`, the hardwired
parsimony score is the small-parsimony score of `Parsimony`: the minimum over root states of
Sankoff's cost for unit costs, which Fitch's algorithm also computes (`fitch_score_eq`).

## Main results

* `hardwiredScore_eq_minMultiterminalCut`: for a finite multigraph on `I ⊕ X` and a character with
  at least one state, the hardwired parsimony score equals the minimum size of a multiterminal cut
  of the terminal-merged multigraph (Theorem 3.1 of the source).
* `hardwiredScore_treeNetwork`: on a rooted binary tree whose edges all carry the unit cost, the
  hardwired parsimony score is the minimum over root states of Sankoff's cost.

## Implementation notes

The terminal-merged multigraph is given by the ends of its edges, so that an edge joining two
leaves of the same state joins their terminal to itself. Connectivity after the removal of a set
`F` of edges is read in the simple graph whose edges are the pairs of distinct ends of the edges
outside `F`. The source states Theorem 3.1 for phylogenetic networks and observes, in the proof of
its Corollary 3.3, that the proof also holds for networks that are not connected; the statement
here is for every finite edge-indexed multigraph on `I ⊕ X`. Scores and cut sizes take values in
`WithTop ℕ`, as costs do in `Parsimony`.

For comparison, the definition `charLength` of the module
`Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted` is, for
a character on a simple graph whose leaves are given by a map from the labels to the vertices, the
least number of edges of that simple graph whose ends receive different states under an
extension. It is a natural number defined as an infimum, so it is `0` when no extension exists.
`hardwiredScore` counts the edges of an edge-indexed multigraph, parallel edges separately, and is
`⊤` when no extension exists.

## References

* [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum parsimony
  score of a phylogenetic network*][fischer2014parsimony]
-/

public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Phylogenetics.HardwiredParsimony

open SimpleGraph

section Score

variable {V I X E S W : Type*}

/-- **Number of changes of a state assignment.** Let $N$ be an edge-indexed multigraph with node
set $V$ and finite edge set $E$, in which every edge $e$ joins two distinct nodes $u_e$ and $v_e$
(distinct edges may join the same two nodes), and let $\tau : V \to S$ give a state to every
node. The number of changes of $\tau$ on $N$ is the number of edges whose two ends receive
different states:

$$
\sum_{e \in E} \mathbf{1}[\tau(u_e) \neq \tau(v_e)].
$$

Source: introduced here, for the sum of the changes $c_\tau(e)$ over the edges $e$ in
[M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum parsimony score
of a phylogenetic network* (§2, p. 4)][fischer2014parsimony], where the change on an edge is
defined for a phylogenetic network on a finite set $X$ and an assignment $\tau$ of the states
$1, \dots, p$ to its nodes. -/
def changeCount [Fintype E] [DecidableEq S] (N : EdgeIndexedMultigraph V E) (τ : V → S) : ℕ :=
  ∑ e, if ((N.ends e).map τ).IsDiag then 0 else 1

-- Unfolding the number of changes.
theorem changeCount_def [Fintype E] [DecidableEq S] (N : EdgeIndexedMultigraph V E) (τ : V → S) :
    changeCount N τ = ∑ e, if ((N.ends e).map τ).IsDiag then 0 else 1 := by
  simp only [changeCount]

/-- **Extension of a character.** Let $I$ and $X$ be sets, the elements of the disjoint union
$I \sqcup X$ being read as the nodes of a network whose leaves are the elements of $X$, and let
$\alpha : X \to S$ be a character, a map giving a state to every leaf. A state assignment
$\tau : I \sqcup X \to S$ is an extension of $\alpha$ when $\tau(x) = \alpha(x)$ for every
$x \in X$.

Source: introduced here, for the extensions of [M. Fischer, L. van Iersel, S. Kelk and
C. Scornavacca, *On computing the maximum parsimony score of a phylogenetic network* (§2,
p. 4)][fischer2014parsimony], which are defined there for a character with the states
$1, \dots, p$ on the leaves of a phylogenetic network whose leaf set $X$ is finite. -/
def IsExtension (α : X → S) (τ : I ⊕ X → S) : Prop :=
  ∀ x, τ (Sum.inr x) = α x

-- Unfolding extensions.
theorem isExtension_iff {α : X → S} {τ : I ⊕ X → S} :
    IsExtension α τ ↔ ∀ x, τ (Sum.inr x) = α x :=
  Iff.rfl

/-- Whether a state assignment extends a character $\alpha : X \to S$ is decidable when $X$ is
finite and equality of states is decidable. -/
instance instDecidablePredIsExtension [Fintype X] [DecidableEq S] (α : X → S) :
    DecidablePred (IsExtension (I := I) α) :=
  fun τ => inferInstanceAs (Decidable (∀ x, τ (Sum.inr x) = α x))

/-- **Hardwired parsimony score.** Let $I$ and $X$ be finite sets, let $N$ be an edge-indexed
multigraph with node set $I \sqcup X$ and finite edge set $E$, in which every edge $e$ joins two
distinct nodes $u_e$ and $v_e$ (distinct edges may join the same two nodes), the elements of $X$
being read as the leaves, and let $\alpha : X \to S$ be a character with states in a finite set
$S$. The hardwired parsimony score of $N$ and $\alpha$ is

$$
PS_{\mathrm{hw}}(N, \alpha) = \min_{\tau} \sum_{e \in E} \mathbf{1}[\tau(u_e) \neq \tau(v_e)],
$$

the minimum, over the extensions $\tau : I \sqcup X \to S$ of $\alpha$ (the maps with
$\tau(x) = \alpha(x)$ for every $x \in X$), of the number of edges whose two ends receive
different states. It is an element of $\mathbb{N} \cup \{\infty\}$, the minimum over no extension
being $\infty$.

Source: introduced here, for the hardwired parsimony score of [M. Fischer, L. van Iersel, S. Kelk
and C. Scornavacca, *On computing the maximum parsimony score of a phylogenetic network* (§2,
p. 4)][fischer2014parsimony], which is defined there for phylogenetic networks on $X$, rooted or
unrooted, and characters with the states $1, \dots, p$. -/
def hardwiredScore [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X] [Fintype S]
    [DecidableEq S] [Fintype E] (N : EdgeIndexedMultigraph (I ⊕ X) E) (α : X → S) :
    WithTop ℕ :=
  (Finset.univ.filter (IsExtension α)).inf fun τ => (changeCount N τ : WithTop ℕ)

-- Unfolding the hardwired parsimony score.
theorem hardwiredScore_def [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X] [Fintype S]
    [DecidableEq S] [Fintype E] (N : EdgeIndexedMultigraph (I ⊕ X) E) (α : X → S) :
    hardwiredScore N α =
      (Finset.univ.filter (IsExtension α)).inf fun τ => (changeCount N τ : WithTop ℕ) := by
  simp only [hardwiredScore]

/-- **Terminal-merged multigraph.** Let $N$ be an edge-indexed multigraph with node set
$I \sqcup X$ and edge set $E$, the elements of $X$ being read as the leaves, and let
$\alpha : X \to S$ be a character. The terminal-merged multigraph of $N$ and $\alpha$ has node set
$I \sqcup S$, where the node $s \in S$ is the terminal $\gamma_s$, and the same edge set $E$: an
edge of $N$ with ends $u$ and $v$ has ends $m(u)$ and $m(v)$, where $m$ is the identity on $I$ and
$m(x) = \gamma_{\alpha(x)}$ for $x \in X$. Thus, for each state $s$, the leaves of state $s$ become
the single terminal $\gamma_s$.

Source: introduced here, for the graph of [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca,
*On computing the maximum parsimony score of a phylogenetic network* (Theorem 3.1,
p. 7)][fischer2014parsimony], which is defined there for phylogenetic networks and characters with
the states $1, \dots, p$. -/
def mergeLeaves (N : EdgeIndexedMultigraph (I ⊕ X) E) (α : X → S) (e : E) : Sym2 (I ⊕ S) :=
  (N.ends e).map (Sum.map id α)

-- Ends of the edges of the terminal-merged multigraph.
@[simp]
theorem mergeLeaves_apply (N : EdgeIndexedMultigraph (I ⊕ X) E) (α : X → S) (e : E) :
    mergeLeaves N α e = (N.ends e).map (Sum.map id α) := by
  simp only [mergeLeaves]

/-- **Multiterminal cut.** Let $G$ be a multigraph with node set $W$ and edge set $E$, given by the
unordered pair $G(e)$ of ends of each edge $e$ (the two ends may coincide), let $T \subseteq W$ be
a set of terminals, and let $F$ be a finite set of edges. Then $F$ is a multiterminal cut of
$(G, T)$ when any two distinct terminals lie in different connected components of the multigraph
left when the edges in $F$ are deleted from $G$: no two distinct terminals are joined by a walk in
the simple graph on $W$ whose edges are the pairs $\{u, v\}$ with $u \neq v$ that are the ends of
an edge of $G$ outside $F$.

Source: introduced here, for the multiterminal cuts of [M. Fischer, L. van Iersel, S. Kelk and
C. Scornavacca, *On computing the maximum parsimony score of a phylogenetic network* (§3,
pp. 6–7)][fischer2014parsimony], which are defined there for an undirected graph and a set of its
nodes as terminals. -/
def IsMultiterminalCut (G : E → Sym2 W) (T : Set W) (F : Finset E) : Prop :=
  T.Pairwise fun u v => ¬ (fromEdgeSet (G '' {e | e ∉ F})).Reachable u v

-- Unfolding multiterminal cuts.
theorem isMultiterminalCut_iff {G : E → Sym2 W} {T : Set W} {F : Finset E} :
    IsMultiterminalCut G T F ↔
      T.Pairwise fun u v => ¬ (fromEdgeSet (G '' {e | e ∉ F})).Reachable u v :=
  Iff.rfl

open Classical in
/-- **Minimum size of a multiterminal cut.** Let $G$ be a multigraph with node set $W$ and finite
edge set $E$, given by the unordered pair of ends of each edge (the two ends may coincide), and
let $T \subseteq W$ be a set of terminals. The minimum multiterminal cut size of $(G, T)$ is the
least number of edges $|F|$ of a multiterminal cut $F$ of $(G, T)$, that is, of a set of edges
whose removal leaves any two distinct terminals in different connected components. It is an
element of $\mathbb{N} \cup \{\infty\}$, the minimum over no multiterminal cut being $\infty$.

Source: introduced here, for the minimum multiterminal cuts of [M. Fischer, L. van Iersel, S. Kelk
and C. Scornavacca, *On computing the maximum parsimony score of a phylogenetic network* (§3,
p. 7)][fischer2014parsimony], which are defined there for undirected graphs. -/
noncomputable def minMultiterminalCut [Fintype E] (G : E → Sym2 W) (T : Set W) : WithTop ℕ :=
  (Finset.univ.filter (IsMultiterminalCut G T)).inf fun F => (F.card : WithTop ℕ)

-- Unfolding the minimum multiterminal cut size.
open Classical in
theorem minMultiterminalCut_def [Fintype E] (G : E → Sym2 W) (T : Set W) :
    minMultiterminalCut G T =
      (Finset.univ.filter (IsMultiterminalCut G T)).inf fun F => (F.card : WithTop ℕ) := by
  simp only [minMultiterminalCut]

private lemma changeCount_eq_card [Fintype E] [DecidableEq S] (N : EdgeIndexedMultigraph V E)
    (τ : V → S) :
    changeCount N τ = (Finset.univ.filter fun e => ¬ ((N.ends e).map τ).IsDiag).card := by
  rw [Finset.card_filter, changeCount]
  exact Finset.sum_congr rfl fun e _ => (ite_not _ _ _).symm

/-- An extension, read on the terminal-merged multigraph (the state `s` on the terminal `s`),
gives every edge the same pair of states as on `N`. -/
private lemma map_mergeLeaves (N : EdgeIndexedMultigraph (I ⊕ X) E) {α : X → S}
    {τ : I ⊕ X → S} (hτ : IsExtension α τ) (e : E) :
    (mergeLeaves N α e).map (Sum.elim (τ ∘ Sum.inl) id) = (N.ends e).map τ := by
  rw [mergeLeaves, Sym2.map_map]
  congr 1
  funext v
  cases v with
  | inl i => rfl
  | inr x => exact (hτ x).symm

/-- The edges whose ends receive different states under an extension form a multiterminal cut of
the terminal-merged multigraph. -/
private lemma isMultiterminalCut_changed [Fintype E] [DecidableEq S]
    (N : EdgeIndexedMultigraph (I ⊕ X) E) {α : X → S} {τ : I ⊕ X → S}
    (hτ : IsExtension α τ) :
    IsMultiterminalCut (mergeLeaves N α) (Set.range Sum.inr)
      (Finset.univ.filter fun e => ¬ ((N.ends e).map τ).IsDiag) := by
  rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ hss' hr
  have hconst : ∀ a b, (fromEdgeSet (mergeLeaves N α ''
      {e | e ∉ Finset.univ.filter fun e => ¬ ((N.ends e).map τ).IsDiag})).Adj a b →
      Sum.elim (τ ∘ Sum.inl) id a = Sum.elim (τ ∘ Sum.inl) id b := by
    intro a b hab
    obtain ⟨⟨e, he, hea⟩, -⟩ := fromEdgeSet_adj _ |>.1 hab
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at he
    rw [← map_mergeLeaves N hτ, hea, Sym2.map_mk, Sym2.mk_isDiag_iff] at he
    exact he
  have hlift := ((reachable_iff_reflTransGen _ _).1 hr).lift (p := Eq)
    (Sum.elim (τ ∘ Sum.inl) id) hconst
  rw [Relation.reflTransGen_eq_self] at hlift
  exact hss' (congrArg Sum.inr hlift)

/-- For a multiterminal cut of the terminal-merged multigraph, there is an extension with at
most as many changed edges as the cut has edges. -/
private lemma exists_extension_of_isMultiterminalCut [Fintype E] [DecidableEq S] [Nonempty S]
    (N : EdgeIndexedMultigraph (I ⊕ X) E) (α : X → S) {F : Finset E}
    (hF : IsMultiterminalCut (mergeLeaves N α) (Set.range Sum.inr) F) :
    ∃ τ, IsExtension α τ ∧ changeCount N τ ≤ F.card := by
  classical
  -- Each node takes the state of a terminal joined to it once the cut is removed, and a fixed
  -- state when there is none; the changed edges then all lie in the cut.
  set H := fromEdgeSet (mergeLeaves N α '' {e | e ∉ F}) with hH
  let g : I ⊕ S → S := fun w =>
    if h : ∃ s, H.Reachable (Sum.inr s) w then h.choose else Classical.arbitrary S
  have hterm : ∀ {s s' : S}, H.Reachable (Sum.inr s) (Sum.inr s') → s = s' := by
    intro s s' h
    by_contra hne
    exact hF ⟨s, rfl⟩ ⟨s', rfl⟩ (fun h' => hne (Sum.inr_injective h')) h
  have hg : ∀ {w w' : I ⊕ S}, H.Reachable w w' → g w = g w' := by
    intro w w' hww'
    have hiff : (∃ s, H.Reachable (Sum.inr s) w) ↔ ∃ s, H.Reachable (Sum.inr s) w' :=
      ⟨fun ⟨s, hs⟩ => ⟨s, hs.trans hww'⟩, fun ⟨s, hs⟩ => ⟨s, hs.trans hww'.symm⟩⟩
    by_cases h : ∃ s, H.Reachable (Sum.inr s) w
    · have h' := hiff.1 h
      simp only [g, dite_eq_left h, dite_eq_left h']
      exact hterm ((h.choose_spec.trans hww').trans h'.choose_spec.symm)
    · have h' : ¬ ∃ s, H.Reachable (Sum.inr s) w' := fun h' => h (hiff.2 h')
      simp only [g, dite_eq_right h, dite_eq_right h']
  refine ⟨g ∘ Sum.map id α, fun x => ?_, ?_⟩
  · have h : ∃ s, H.Reachable (Sum.inr s) (Sum.inr (α x)) := ⟨α x, Reachable.refl _⟩
    change g (Sum.inr (α x)) = α x
    simp only [g]
    rw [dite_eq_left h]
    exact hterm h.choose_spec
  · rw [changeCount_eq_card]
    refine Finset.card_le_card fun e he => ?_
    by_contra heF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    apply he
    induction hends : N.ends e using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      have hreach : H.Reachable (Sum.map id α a) (Sum.map id α b) := by
        by_cases hab : Sum.map id α a = Sum.map id α b
        · rw [hab]
        · refine Adj.reachable ((fromEdgeSet_adj _).2 ⟨⟨e, heF, ?_⟩, hab⟩)
          rw [mergeLeaves, hends, Sym2.map_mk]
      exact hg hreach

/-- **The hardwired parsimony score is a minimum multiterminal cut.** Let $I$ and $X$ be finite
sets, let $N$ be an edge-indexed multigraph with node set $I \sqcup X$ and finite edge set, in
which every edge joins two distinct nodes (distinct edges may join the same two nodes), the
elements of $X$ being read as the leaves, and let $\alpha : X \to S$ be a character with states in
a finite nonempty set $S$. Let $G$ be the multigraph obtained from $N$ by merging, for each state
$s$, the leaves of state $s$ into a single terminal $\gamma_s$, keeping every edge of $N$. Then

$$
PS_{\mathrm{hw}}(N, \alpha) = \min\{|F| : F \text{ a multiterminal cut of } G
\text{ for the terminals } \gamma_s,\ s \in S\},
$$

where $PS_{\mathrm{hw}}(N, \alpha)$ is the least number of edges whose two ends receive different
states, over the extensions of $\alpha$ (the state assignments to all nodes that agree with
$\alpha$ on $X$), and a multiterminal cut is a set of edges whose removal leaves any two distinct
terminals in different connected components. Here $S$ is nonempty: with no state at all, a network
with a node has no extension.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Theorem 3.1, p. 7)][fischer2014parsimony], which is
stated there for phylogenetic networks on $X$, rooted or unrooted, and characters with the states
$1, \dots, p$. -/
theorem hardwiredScore_eq_minMultiterminalCut [Fintype I] [Fintype X] [DecidableEq I]
    [DecidableEq X] [Fintype S] [DecidableEq S] [Nonempty S] [Fintype E]
    (N : EdgeIndexedMultigraph (I ⊕ X) E) (α : X → S) :
    hardwiredScore N α = minMultiterminalCut (mergeLeaves N α) (Set.range Sum.inr) := by
  unfold hardwiredScore minMultiterminalCut
  classical
  apply le_antisymm
  · refine Finset.le_inf fun F hF => ?_
    obtain ⟨τ, hτ, hle⟩ :=
      exists_extension_of_isMultiterminalCut N α (Finset.mem_filter.1 hF).2
    exact (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ τ, hτ⟩)).trans
      (WithTop.coe_le_coe.2 hle)
  · refine Finset.le_inf fun τ hτ => ?_
    refine (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      isMultiterminalCut_changed N (Finset.mem_filter.1 hτ).2⟩)).trans ?_
    rw [changeCount_eq_card]

private lemma changeCount_le_card [Fintype E] [DecidableEq S] (N : EdgeIndexedMultigraph V E)
    (τ : V → S) : changeCount N τ ≤ Fintype.card E := by
  rw [changeCount_eq_card]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- **The hardwired parsimony score is at most the number of edges.** Let $I$ and $X$ be finite
sets, let $N$ be an edge-indexed multigraph with node set $I \sqcup X$ and finite edge set $E$, in
which every edge joins two distinct nodes, the elements of $X$ being read as the leaves, and let
$\alpha : X \to S$ be a character with states in a finite set $S$ that has an extension, a state
assignment $\tau : I \sqcup X \to S$ with $\tau(x) = \alpha(x)$ for every $x \in X$. Then the
hardwired parsimony score of $N$ and $\alpha$ is at most the number $|E|$ of edges.

Source: derived here. -/
theorem hardwiredScore_le_card [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    [Fintype S] [DecidableEq S] [Fintype E] (N : EdgeIndexedMultigraph (I ⊕ X) E) {α : X → S}
    {τ : I ⊕ X → S} (hτ : IsExtension α τ) : hardwiredScore N α ≤ Fintype.card E := by
  unfold hardwiredScore
  exact (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ τ, hτ⟩)).trans
    (WithTop.coe_le_coe.2 (changeCount_le_card N τ))

/-- **Rooted phylogenetic network.** Let $I$ and $X$ be sets and let $E$ be a set of arcs between
the elements of $I \sqcup X$, the arc $e$ going from its tail $\mathrm{src}(e)$ to its head
$\mathrm{tgt}(e)$. These arcs form a rooted phylogenetic network whose leaves are the elements of
$X$ when there is no directed cycle, no two arcs have the same tail and the same head, exactly one
node is the head of no arc (the root), no node is the head of exactly one arc and the tail of
exactly one arc, and the nodes that are the tail of no arc are exactly the elements of $X$.

Source: introduced here, for the rooted phylogenetic networks of [M. Fischer, L. van Iersel,
S. Kelk and C. Scornavacca, *On computing the maximum parsimony score of a phylogenetic network*
(§2, p. 3; Appendix A, p. 28)][fischer2014parsimony], which are defined there on a finite set $X$,
with each leaf identified with its label and without multiple arcs between two nodes. -/
def IsRootedPhylogeneticNetwork (src tgt : E → I ⊕ X) : Prop :=
  (∀ v, ¬ Relation.TransGen (fun a b => ∃ e, src e = a ∧ tgt e = b) v v) ∧
    (∀ e e', src e = src e' → tgt e = tgt e' → e = e') ∧
    (∃! v, ∀ e, tgt e ≠ v) ∧
    (∀ v, ¬ ((∃! e, tgt e = v) ∧ ∃! e, src e = v)) ∧
    ∀ v, (∀ e, src e ≠ v) ↔ v ∈ Set.range Sum.inr

-- Unfolding rooted phylogenetic networks.
theorem isRootedPhylogeneticNetwork_iff {src tgt : E → I ⊕ X} :
    IsRootedPhylogeneticNetwork src tgt ↔
      (∀ v, ¬ Relation.TransGen (fun a b => ∃ e, src e = a ∧ tgt e = b) v v) ∧
        (∀ e e', src e = src e' → tgt e = tgt e' → e = e') ∧
        (∃! v, ∀ e, tgt e ≠ v) ∧
        (∀ v, ¬ ((∃! e, tgt e = v) ∧ ∃! e, src e = v)) ∧
        ∀ v, (∀ e, src e ≠ v) ↔ v ∈ Set.range Sum.inr :=
  Iff.rfl

/-- **Unrooted phylogenetic network.** Let $I$ and $X$ be sets and let $N$ be an edge-indexed
multigraph with node set $I \sqcup X$, in which every edge joins two distinct nodes. Then $N$ is an
unrooted phylogenetic network whose leaves are the elements of $X$ when it is connected, no two
edges join the same two nodes, no node has degree $2$, and the nodes of degree $1$ are exactly the
elements of $X$. Here the degree of a node is the number of edges meeting it, taken to be $0$ when
there are infinitely many.

Source: introduced here, for the unrooted phylogenetic networks of [M. Fischer, L. van Iersel,
S. Kelk and C. Scornavacca, *On computing the maximum parsimony score of a phylogenetic network*
(§2, p. 3; Appendix A, p. 28)][fischer2014parsimony], which are defined there on a finite set $X$,
with each leaf identified with its label and without multiple edges between two nodes. -/
def IsUnrootedPhylogeneticNetwork (N : EdgeIndexedMultigraph (I ⊕ X) E) : Prop :=
  N.underlying.Connected ∧ Function.Injective N.ends ∧ (∀ v, N.degree v ≠ 2) ∧
    ∀ v, N.degree v = 1 ↔ v ∈ Set.range Sum.inr

-- Unfolding unrooted phylogenetic networks.
theorem isUnrootedPhylogeneticNetwork_iff {N : EdgeIndexedMultigraph (I ⊕ X) E} :
    IsUnrootedPhylogeneticNetwork N ↔
      N.underlying.Connected ∧ Function.Injective N.ends ∧ (∀ v, N.degree v ≠ 2) ∧
        ∀ v, N.degree v = 1 ↔ v ∈ Set.range Sum.inr :=
  Iff.rfl

end Score

section Tree

open FelsensteinPruning FelsensteinPruning.Tree Parsimony MinTropical

variable {L : Type*} {S : Type*} {R : Type*}

/-- **Internal nodes of a rooted binary tree.** For a rooted binary tree $t$ with leaf labels in
$L$ and edge weights in $R$, the type of internal nodes of $t$: empty when $t$ is a single leaf,
and, when $t$ has a root with subtrees $l$ and $r$, that root together with the internal nodes of
$l$ and those of $r$.

Source: introduced here. -/
abbrev TreeInternal : Tree L S R → Type
  | leaf _ => Empty
  | node _ l _ r => Option (TreeInternal l ⊕ TreeInternal r)

/-- **Leaves of a rooted binary tree.** For a rooted binary tree $t$ with leaf labels in $L$ and
edge weights in $R$, the type of leaves of $t$: one leaf when $t$ is a single leaf, and, when $t$
has a root with subtrees $l$ and $r$, the leaves of $l$ together with those of $r$.

Source: introduced here. -/
abbrev TreeLeaf : Tree L S R → Type
  | leaf _ => Unit
  | node _ l _ r => TreeLeaf l ⊕ TreeLeaf r

/-- **Edges of a rooted binary tree.** For a rooted binary tree $t$ with leaf labels in $L$ and
edge weights in $R$, the type of edges of $t$: empty when $t$ is a single leaf, and, when $t$ has
a root with subtrees $l$ and $r$, the edge from the root to the root of $l$, the edges of $l$, the
edge from the root to the root of $r$ and the edges of $r$.

Source: introduced here. -/
abbrev TreeEdge : Tree L S R → Type
  | leaf _ => Empty
  | node _ l _ r => Option (TreeEdge l) ⊕ Option (TreeEdge r)

/-- The internal nodes of a rooted binary tree form a finite type. -/
instance instFintypeTreeInternal : (t : Tree L S R) → Fintype (TreeInternal t)
  | leaf _ => inferInstanceAs (Fintype Empty)
  | node _ l _ r =>
    letI := instFintypeTreeInternal l
    letI := instFintypeTreeInternal r
    inferInstanceAs (Fintype (Option (TreeInternal l ⊕ TreeInternal r)))

/-- Equality of internal nodes of a rooted binary tree is decidable. -/
instance instDecidableEqTreeInternal : (t : Tree L S R) → DecidableEq (TreeInternal t)
  | leaf _ => inferInstanceAs (DecidableEq Empty)
  | node _ l _ r =>
    letI := instDecidableEqTreeInternal l
    letI := instDecidableEqTreeInternal r
    inferInstanceAs (DecidableEq (Option (TreeInternal l ⊕ TreeInternal r)))

/-- The leaves of a rooted binary tree form a finite type. -/
instance instFintypeTreeLeaf : (t : Tree L S R) → Fintype (TreeLeaf t)
  | leaf _ => inferInstanceAs (Fintype Unit)
  | node _ l _ r =>
    letI := instFintypeTreeLeaf l
    letI := instFintypeTreeLeaf r
    inferInstanceAs (Fintype (TreeLeaf l ⊕ TreeLeaf r))

/-- Equality of leaves of a rooted binary tree is decidable. -/
instance instDecidableEqTreeLeaf : (t : Tree L S R) → DecidableEq (TreeLeaf t)
  | leaf _ => inferInstanceAs (DecidableEq Unit)
  | node _ l _ r =>
    letI := instDecidableEqTreeLeaf l
    letI := instDecidableEqTreeLeaf r
    inferInstanceAs (DecidableEq (TreeLeaf l ⊕ TreeLeaf r))

/-- The edges of a rooted binary tree form a finite type. -/
instance instFintypeTreeEdge : (t : Tree L S R) → Fintype (TreeEdge t)
  | leaf _ => inferInstanceAs (Fintype Empty)
  | node _ l _ r =>
    letI := instFintypeTreeEdge l
    letI := instFintypeTreeEdge r
    inferInstanceAs (Fintype (Option (TreeEdge l) ⊕ Option (TreeEdge r)))

/-- **Root of a rooted binary tree.** For a rooted binary tree $t$, its root as a node of $t$: the
leaf itself when $t$ is a single leaf, and the root internal node otherwise.

Source: introduced here. -/
def treeRoot : (t : Tree L S R) → TreeInternal t ⊕ TreeLeaf t
  | leaf _ => Sum.inr ()
  | node _ _ _ _ => Sum.inl none

-- Root of a single leaf.
@[simp]
theorem treeRoot_leaf (l : L) : treeRoot (leaf l : Tree L S R) = Sum.inr () := by
  simp only [treeRoot]

-- Root of a tree with two subtrees.
@[simp]
theorem treeRoot_node (P Q : S → S → R) (l r : Tree L S R) :
    treeRoot (node P l Q r) = Sum.inl none := by
  simp only [treeRoot]

/-- **Ends of the edges of a rooted binary tree.** For a rooted binary tree $t$, the unordered pair
of nodes of $t$ joined by each edge of $t$: when $t$ has a root with subtrees $l$ and $r$, the edge
from the root to the root of $l$ joins these two nodes, the edge from the root to the root of $r$
joins those two, and every edge of $l$ or of $r$ joins the same nodes as in that subtree.

Source: introduced here. -/
def treeEnds : (t : Tree L S R) → TreeEdge t → Sym2 (TreeInternal t ⊕ TreeLeaf t)
  | leaf _, e => nomatch e
  | node _ l _ _, Sum.inl none =>
    s(Sum.inl none, Sum.map (fun i => some (Sum.inl i)) Sum.inl (treeRoot l))
  | node _ l _ _, Sum.inl (some e) =>
    (treeEnds l e).map (Sum.map (fun i => some (Sum.inl i)) Sum.inl)
  | node _ _ _ r, Sum.inr none =>
    s(Sum.inl none, Sum.map (fun i => some (Sum.inr i)) Sum.inr (treeRoot r))
  | node _ _ _ r, Sum.inr (some e) =>
    (treeEnds r e).map (Sum.map (fun i => some (Sum.inr i)) Sum.inr)

-- The edge to the root of the left subtree.
@[simp]
theorem treeEnds_inl_none (P Q : S → S → R) (l r : Tree L S R) :
    treeEnds (node P l Q r) (Sum.inl none) =
      s(Sum.inl none, Sum.map (fun i => some (Sum.inl i)) Sum.inl (treeRoot l)) := by
  simp only [treeEnds]

-- An edge of the left subtree.
@[simp]
theorem treeEnds_inl_some (P Q : S → S → R) (l r : Tree L S R) (e : TreeEdge l) :
    treeEnds (node P l Q r) (Sum.inl (some e)) =
      (treeEnds l e).map (Sum.map (fun i => some (Sum.inl i)) Sum.inl) := by
  simp only [treeEnds]

-- The edge to the root of the right subtree.
@[simp]
theorem treeEnds_inr_none (P Q : S → S → R) (l r : Tree L S R) :
    treeEnds (node P l Q r) (Sum.inr none) =
      s(Sum.inl none, Sum.map (fun i => some (Sum.inr i)) Sum.inr (treeRoot r)) := by
  simp only [treeEnds]

-- An edge of the right subtree.
@[simp]
theorem treeEnds_inr_some (P Q : S → S → R) (l r : Tree L S R) (e : TreeEdge r) :
    treeEnds (node P l Q r) (Sum.inr (some e)) =
      (treeEnds r e).map (Sum.map (fun i => some (Sum.inr i)) Sum.inr) := by
  simp only [treeEnds]

/-- **The edges of a rooted binary tree join distinct nodes.** For a rooted binary tree $t$, the two
ends of every edge of $t$ are different nodes of $t$.

Source: derived here. -/
theorem not_isDiag_treeEnds : ∀ (t : Tree L S R) (e : TreeEdge t),
    ¬ (treeEnds t e).IsDiag
  | leaf _, e => nomatch e
  | node _ l _ _, Sum.inl none => by
    rw [treeEnds, Sym2.mk_isDiag_iff]
    cases treeRoot l <;> simp
  | node _ l _ _, Sum.inl (some e) => by
    rw [treeEnds, Sym2.isDiag_map (Function.Injective.sumMap
      (fun _ _ h => Sum.inl_injective (Option.some_injective _ h)) Sum.inl_injective)]
    exact not_isDiag_treeEnds l e
  | node _ _ _ r, Sum.inr none => by
    rw [treeEnds, Sym2.mk_isDiag_iff]
    cases treeRoot r <;> simp
  | node _ _ _ r, Sum.inr (some e) => by
    rw [treeEnds, Sym2.isDiag_map (Function.Injective.sumMap
      (fun _ _ h => Sum.inr_injective (Option.some_injective _ h)) Sum.inr_injective)]
    exact not_isDiag_treeEnds r e

/-- **The multigraph of a rooted binary tree.** For a rooted binary tree $t$, the edge-indexed
multigraph whose nodes are the internal nodes and the leaves of $t$ and whose edges are the edges
of $t$, each edge joining a node to one of its two children; the edge weights of $t$ play no
role.

Source: introduced here. -/
def treeNetwork (t : Tree L S R) :
    EdgeIndexedMultigraph (TreeInternal t ⊕ TreeLeaf t) (TreeEdge t) where
  ends := treeEnds t
  loopless e _ h := not_isDiag_treeEnds t e (h ▸ Sym2.mk_isDiag_iff.2 rfl)

-- Ends of the edges of the multigraph of a tree.
@[simp]
theorem treeNetwork_ends (t : Tree L S R) : (treeNetwork t).ends = treeEnds t := by
  simp only [treeNetwork]

/-- **Leaf labels of a rooted binary tree.** For a rooted binary tree $t$ with leaf labels in $L$,
the label in $L$ of each leaf of $t$.

Source: introduced here. -/
def treeLeafLabel : (t : Tree L S R) → TreeLeaf t → L
  | leaf l, _ => l
  | node _ l _ _, Sum.inl x => treeLeafLabel l x
  | node _ _ _ r, Sum.inr x => treeLeafLabel r x

-- Label of a single leaf.
@[simp]
theorem treeLeafLabel_leaf (l : L) (x : TreeLeaf (leaf l : Tree L S R)) :
    treeLeafLabel (leaf l) x = l := by
  simp only [treeLeafLabel]

-- Labels of the leaves of the left subtree.
@[simp]
theorem treeLeafLabel_inl (P Q : S → S → R) (l r : Tree L S R) (x : TreeLeaf l) :
    treeLeafLabel (node P l Q r) (Sum.inl x) = treeLeafLabel l x := by
  simp only [treeLeafLabel]

-- Labels of the leaves of the right subtree.
@[simp]
theorem treeLeafLabel_inr (P Q : S → S → R) (l r : Tree L S R) (x : TreeLeaf r) :
    treeLeafLabel (node P l Q r) (Sum.inr x) = treeLeafLabel r x := by
  simp only [treeLeafLabel]

private lemma changeCount_treeNetwork_node {S' : Type*} [DecidableEq S']
    (P Q : S → S → R) (l r : Tree L S R)
    (τ : TreeInternal (node P l Q r) ⊕ TreeLeaf (node P l Q r) → S') :
    changeCount (treeNetwork (node P l Q r)) τ =
      ((if τ (Sum.inl none) = τ (Sum.map (fun i => some (Sum.inl i)) Sum.inl (treeRoot l))
          then 0 else 1) +
        changeCount (treeNetwork l) (τ ∘ Sum.map (fun i => some (Sum.inl i)) Sum.inl)) +
      ((if τ (Sum.inl none) = τ (Sum.map (fun i => some (Sum.inr i)) Sum.inr (treeRoot r))
          then 0 else 1) +
        changeCount (treeNetwork r) (τ ∘ Sum.map (fun i => some (Sum.inr i)) Sum.inr)) := by
  unfold changeCount
  change ∑ e : Option (TreeEdge l) ⊕ Option (TreeEdge r), _ = _
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp only [treeNetwork, treeEnds, Sym2.map_mk, Sym2.mk_isDiag_iff, Sym2.map_map]
  rfl

/-- Joins a state at the root of `node P l Q r` with state assignments of its two subtrees. -/
private def joinStates {S' : Type*} (P Q : S → S → R) (l r : Tree L S R) (s : S')
    (τl : TreeInternal l ⊕ TreeLeaf l → S') (τr : TreeInternal r ⊕ TreeLeaf r → S') :
    TreeInternal (node P l Q r) ⊕ TreeLeaf (node P l Q r) → S'
  | Sum.inl none => s
  | Sum.inl (some (Sum.inl i)) => τl (Sum.inl i)
  | Sum.inl (some (Sum.inr i)) => τr (Sum.inl i)
  | Sum.inr (Sum.inl y) => τl (Sum.inr y)
  | Sum.inr (Sum.inr y) => τr (Sum.inr y)

private lemma joinStates_comp_left {S' : Type*} (P Q : S → S → R) (l r : Tree L S R) (s : S')
    (τl : TreeInternal l ⊕ TreeLeaf l → S') (τr : TreeInternal r ⊕ TreeLeaf r → S') :
    joinStates P Q l r s τl τr ∘ Sum.map (fun i => some (Sum.inl i)) Sum.inl = τl := by
  funext v
  cases v <;> rfl

private lemma joinStates_comp_right {S' : Type*} (P Q : S → S → R) (l r : Tree L S R) (s : S')
    (τl : TreeInternal l ⊕ TreeLeaf l → S') (τr : TreeInternal r ⊕ TreeLeaf r → S') :
    joinStates P Q l r s τl τr ∘ Sum.map (fun i => some (Sum.inr i)) Sum.inr = τr := by
  funext v
  cases v <;> rfl

private lemma untrop_unitCost [DecidableEq S] (a b : S) :
    untrop (unitCost a b) = ((if a = b then 0 else 1 : ℕ) : WithTop ℕ) := by
  by_cases h : a = b <;> simp [unitCost, h]

/-- From a labeling that agrees with the leaf states, an extension with as many changes as the
labeling's cost. -/
private lemma exists_extension_of_agrees [DecidableEq S] (σ : L → S) :
    ∀ t : Tree L S Cost, IsUnitCost t → ∀ (s : S) (x : Labeling t), Agrees σ t s x →
      ∃ τ, IsExtension (σ ∘ treeLeafLabel t) τ ∧ τ (treeRoot t) = s ∧
        (changeCount (treeNetwork t) τ : WithTop ℕ) = edgeCost t s x
  | leaf l, _, s, x, hx => by
    refine ⟨fun _ => s, fun _ => hx, rfl, ?_⟩
    simp [changeCount, edgeCost]
  | node P l Q r, ht, s, x, hx => by
    obtain ⟨rfl, rfl, hl, hr⟩ := ht
    obtain ⟨hxl, hxr⟩ := hx
    obtain ⟨τl, hτl, hτl0, hτle⟩ := exists_extension_of_agrees σ l hl _ _ hxl
    obtain ⟨τr, hτr, hτr0, hτre⟩ := exists_extension_of_agrees σ r hr _ _ hxr
    refine ⟨joinStates unitCost unitCost l r s τl τr, ?_, rfl, ?_⟩
    · rintro (y | y)
      · exact hτl y
      · exact hτr y
    · rw [changeCount_treeNetwork_node, joinStates_comp_left, joinStates_comp_right]
      have h1 : joinStates unitCost unitCost l r s τl τr
          (Sum.map (fun i => some (Sum.inl i)) Sum.inl (treeRoot l)) = x.1.1 :=
        (congrFun (joinStates_comp_left unitCost unitCost l r s τl τr) _).trans hτl0
      have h2 : joinStates unitCost unitCost l r s τl τr
          (Sum.map (fun i => some (Sum.inr i)) Sum.inr (treeRoot r)) = x.2.1 :=
        (congrFun (joinStates_comp_right unitCost unitCost l r s τl τr) _).trans hτr0
      rw [h1, h2]
      change _ = (untrop (unitCost s x.1.1) + edgeCost l x.1.1 x.1.2) +
        (untrop (unitCost s x.2.1) + edgeCost r x.2.1 x.2.2)
      rw [untrop_unitCost, untrop_unitCost, ← hτle, ← hτre]
      push_cast
      rfl

/-- From an extension, a labeling that agrees with the leaf states and whose cost is the number
of changes of the extension. -/
private lemma exists_agrees_of_extension [DecidableEq S] (σ : L → S) :
    ∀ t : Tree L S Cost, IsUnitCost t → ∀ τ, IsExtension (σ ∘ treeLeafLabel t) τ →
      ∃ x, Agrees σ t (τ (treeRoot t)) x ∧
        edgeCost t (τ (treeRoot t)) x = (changeCount (treeNetwork t) τ : WithTop ℕ)
  | leaf l, _, τ, hτ => ⟨PUnit.unit, hτ (), by simp [changeCount, edgeCost]⟩
  | node P l Q r, ht, τ, hτ => by
    obtain ⟨rfl, rfl, hl, hr⟩ := ht
    obtain ⟨xl, hxl, hxle⟩ := exists_agrees_of_extension σ l hl
      (τ ∘ Sum.map (fun i => some (Sum.inl i)) Sum.inl) (fun y => hτ (Sum.inl y))
    obtain ⟨xr, hxr, hxre⟩ := exists_agrees_of_extension σ r hr
      (τ ∘ Sum.map (fun i => some (Sum.inr i)) Sum.inr) (fun y => hτ (Sum.inr y))
    refine ⟨((τ (Sum.map (fun i => some (Sum.inl i)) Sum.inl (treeRoot l)), xl),
      (τ (Sum.map (fun i => some (Sum.inr i)) Sum.inr (treeRoot r)), xr)), ⟨hxl, hxr⟩, ?_⟩
    rw [changeCount_treeNetwork_node]
    change (untrop (unitCost _ _) + edgeCost l _ xl) + (untrop (unitCost _ _) + edgeCost r _ xr) =
      _
    rw [untrop_unitCost, untrop_unitCost]
    simp only [Function.comp_apply] at hxle hxre
    rw [hxle, hxre]
    push_cast
    rfl

/-- **On a tree, the hardwired parsimony score is the small-parsimony score.** Let $t$ be a rooted
binary tree with leaf labels in $L$ whose edges all carry the unit cost, $0$ between equal states
and $1$ between different states; let $S$ be a finite set of states, and let $\sigma : L \to S$
give the observed state of each leaf label. Then the hardwired parsimony score of the multigraph of
$t$ for the character that gives each leaf the state $\sigma$ of its label is the minimum, over
the states $s$ of the root, of Sankoff's cost of $t$ with root state $s$, the least total cost of a
labeling of the nodes of $t$ with root state $s$ that agrees with $\sigma$ at the leaves.

Source: the ATLAS roadmap page *Hardwired parsimony score as a minimum multiterminal cut*, which
states this for trees in general. -/
theorem hardwiredScore_treeNetwork [DecidableEq S] [Fintype S] (σ : L → S) (t : Tree L S Cost)
    (ht : IsUnitCost t) :
    hardwiredScore (treeNetwork t) (σ ∘ treeLeafLabel t) = Finset.univ.inf (sankoff σ t) := by
  unfold hardwiredScore
  apply le_antisymm
  · refine Finset.le_inf fun s _ => ?_
    by_cases hs : sankoff σ t s = ⊤
    · rw [hs]
      exact le_top
    · obtain ⟨x, hx, hxe⟩ := exists_edgeCost_eq_sankoff σ t s hs
      obtain ⟨τ, hτ, -, hτe⟩ := exists_extension_of_agrees σ t ht s x hx
      exact (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩)).trans
        (le_of_eq (hτe.trans hxe))
  · refine Finset.le_inf fun τ hτ => ?_
    obtain ⟨x, hx, hxe⟩ := exists_agrees_of_extension σ t ht τ (Finset.mem_filter.1 hτ).2
    calc Finset.univ.inf (sankoff σ t) ≤ sankoff σ t (τ (treeRoot t)) :=
          Finset.inf_le (Finset.mem_univ _)
      _ ≤ edgeCost t (τ (treeRoot t)) x := sankoff_le_edgeCost σ t _ x hx
      _ = changeCount (treeNetwork t) τ := hxe

end Tree

end Cslib.Bioinformatics.Phylogenetics.HardwiredParsimony
