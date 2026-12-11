/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Sublists
public import Mathlib.Order.Lattice.Nat

/-!
# Agreement digraphs and weighted subnet prune and regraft

We represent the disjoint union of the components by a directed edge list. The root is `0`, the
nonempty taxon set is `1, …, n`, and all larger vertex names are immaterial. The root and taxa
are present even when isolated. Other vertices are exactly the endpoints of edges. Repeated
edges have multiplicity: in particular, smoothing a subdivision does not discard parallel edges.
This presentation covers every finite labelled network by numbering its internal vertices.

To list the shapes displayed at a given cut size, select the omitted edges first. Test that the
remaining subgraph is terminal for (E1)/(E2); undo all possible sequences of growth steps, then
suppress subdivision vertices and check the degree conditions. A reverse step removes one edge,
so the number of remaining edges bounds the recursion. The components of a single subgraph
are vertex-disjoint, not merely edge-disjoint.

Sources: S. Kelk, S. Linz and C. Semple, *Bounding the SNPR Distance Between Two Tree-Child
Networks Using Generalised Agreement Forests*, Electron. J. Combin. 32(3) (2025), P3.46,
§§2–5, https://doi.org/10.37236/13976.
-/

@[expose] public section

namespace Phylogenetics.SNPR

/-- A finite directed multigraph presentation by pairs `(tail, head)`. With `n` taxa, the vertex
set consists of the endpoints together with `0` (root) and `1, …, n` (leaf labels).

Sources: Kelk, Linz and Semple, §§2–3, https://doi.org/10.37236/13976. -/
abbrev Arcs := List (ℕ × ℕ)

/-- Root, all `n` taxon names, and all endpoints of arcs of `g`, each exactly once.

Sources: Kelk, Linz and Semple, §§2–3, https://doi.org/10.37236/13976. -/
def vertices (n : ℕ) (g : Arcs) : List ℕ :=
  ((List.range (n + 1)) ++ g.flatMap (fun (u, v) => [u, v])).eraseDups

/-- The tails of all arcs of `g` entering `v`, counting parallel arcs separately.

Sources: Kelk, Linz and Semple, §2, https://doi.org/10.37236/13976. -/
def parents (g : Arcs) (v : ℕ) := (g.filter (fun e => e.2 == v)).map Prod.fst
/-- The heads of all arcs of `g` leaving `v`, counting parallel arcs separately.

Sources: Kelk, Linz and Semple, §2, https://doi.org/10.37236/13976. -/
def children (g : Arcs) (v : ℕ) := (g.filter (fun e => e.1 == v)).map Prod.snd

/-- `shortPaths g k v` tests that every directed walk from `v` has length at most `k`.

Sources: Kelk, Linz and Semple, §2; bounded acyclicity test derived here,
https://doi.org/10.37236/13976. -/
def shortPaths (g : Arcs) : ℕ → ℕ → Bool
  | 0, v => (children g v).isEmpty
  | k + 1, v => (children g v).all (shortPaths g k)

/-- On a digraph with the binary degree patterns, every non-leaf in `vs` has a child
of in-degree one (a tree vertex or a leaf).

Sources: Kelk, Linz and Semple, §§2–3, https://doi.org/10.37236/13976. -/
def treeChild (vs : List ℕ) (g : Arcs) :=
  vs.all fun v =>
    let ws := children g v
    ws.isEmpty || ws.any fun w => (parents g w).length == 1

/-- A rooted binary tree-child network on `1, …, n`: `n > 0`, there is no directed cycle,
`0` has degrees `(0,1)`, every labelled leaf has degrees `(1,0)`, every other vertex has
degrees `(1,2)` or `(2,1)`, and each non-leaf has a child of in-degree one. A finite DAG with
this unique source is connected. Acyclicity is tested by bounding all directed walk lengths.

Sources: Kelk, Linz and Semple, §2, https://doi.org/10.37236/13976. -/
def isNetwork (n : ℕ) (g : Arcs) : Bool :=
  let vs := vertices n g
  0 < n && vs.all (shortPaths g vs.length) && treeChild vs g && vs.all fun v =>
    let i := (parents g v).length
    let o := (children g v).length
    if v == 0 then i == 0 && o == 1 else if v ≤ n then i == 1 && o == 0
    else (i == 1 && o == 2) || (i == 2 && o == 1)

/-- Replace `a → v → b` by `a → b` if `v` has exactly one incoming and one outgoing
arc. Otherwise leave `g` unchanged.

Sources: Kelk, Linz and Semple, §§2–3, https://doi.org/10.37236/13976. -/
def smooth (g : Arcs) (v : ℕ) : Arcs :=
  match parents g v, children g v with
  | [a], [b] => (a, b) :: ((g.erase (a, v)).erase (v, b))
  | _, _ => g

/-- Suppress every unlabelled vertex of degrees `(1,1)` in an acyclic subgraph on `n`
taxa; keep the root and taxon labels fixed.

Sources: Kelk, Linz and Semple, §3, https://doi.org/10.37236/13976. -/
def reduced (n : ℕ) (g : Arcs) : Arcs :=
  ((vertices n g).filter (fun v => n < v)).foldl smooth g

-- A smoothed subgraph of a network inherits acyclicity. If it passes `validShape`, a
-- component without taxa is necessarily the isolated root: every other sink is a taxon.
/-- On a smoothed acyclic subgraph with `n` taxa, `validShape` tests that the root has degrees
`(0,0)` or `(0,1)`, each taxon `(0,0)` or `(1,0)`, and each unlabelled vertex `(0,2)`,
`(1,2)` or `(2,1)`.

Sources: Kelk, Linz and Semple, §3, https://doi.org/10.37236/13976. -/
def validShape (n : ℕ) (g : Arcs) : Bool :=
  (vertices n g).all fun v =>
    let i := (parents g v).length
    let o := (children g v).length
    if v == 0 then i == 0 && o ≤ 1 else if v ≤ n then i ≤ 1 && o == 0
    else (i ≤ 1 && o == 2) || (i == 2 && o == 1)

/-- For an `n`-taxon network `net` and its embedded subgraph `g`, an arc `e` of `net` can grow
`g` when its tail is outside and its head inside, and the head has in-degree zero in `g` (E1),
or degrees `(1,1)` in `g` and is a reticulation of `net` (E2).

Sources: Kelk, Linz and Semple, §3, (E1)–(E2), https://doi.org/10.37236/13976. -/
def canGrow (n : ℕ) (net g : Arcs) (e : ℕ × ℕ) : Bool :=
  let vs := vertices n g
  net.contains e && !vs.contains e.1 && vs.contains e.2 &&
    ((parents g e.2).isEmpty || ((parents g e.2).length == 1 && (children g e.2).length == 1 &&
      (parents net e.2).length == 2))

/-- Each permitted extension step adds exactly one vertex as well as its new arc: for an edge
`e` of `net` that can grow the `n`-taxon subgraph `g`, the support size increases by one.

Sources: Kelk, Linz and Semple, §3 (E1)/(E2) and proof of Proposition 7,
https://doi.org/10.37236/13976. -/
theorem card_vertices_grow {n : ℕ} {net g : Arcs} {e : ℕ × ℕ} (hg : canGrow n net g e = true) :
    (vertices n (e :: g)).toFinset.card = (vertices n g).toFinset.card + 1 := by
  have ht : e.1 ∉ vertices n g := by
    intro hmem
    have ⟨hpre, _⟩ := Bool.and_eq_true_iff.mp hg
    have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hpre).1).2
    rw [List.contains_iff_mem.mpr hmem] at hn
    exact Bool.noConfusion hn
  have hh : e.2 ∈ vertices n g := by
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).2
  have hs : (vertices n (e :: g)).toFinset = insert e.1 (vertices n g).toFinset := by
    ext v
    have hv : v ∈ vertices n (e :: g) ↔ v = e.1 ∨ v = e.2 ∨ v ∈ vertices n g := by
      simp [vertices, or_comm, or_left_comm]
    simp only [List.mem_toFinset, Finset.mem_insert, hv]
    aesop
  rw [hs, Finset.card_insert_of_notMem (by simpa using ht)]

/-- Starting with `g`, prepend the edges of `es` in order, requiring each to satisfy (E1) or
(E2) in the subgraph already grown, for a fixed network `net` on `n` taxa.

Sources: Kelk, Linz and Semple, §3, https://doi.org/10.37236/13976. -/
def GrowsAlong (n : ℕ) (net : Arcs) : Arcs → Arcs → Prop
  | _, [] => True
  | g, e :: es => canGrow n net g e = true ∧ GrowsAlong n net (e :: g) es

/-- Two growth sequences from the same embedded `n`-taxon subgraph `g` in `net` which reach
equally many vertices omit equally many network edges, irrespective of the order and length
of the sequences. In particular this applies when both extensions span the network.

Sources: Kelk, Linz and Semple, §4, Proposition 7 (same-embedding case),
https://doi.org/10.37236/13976. -/
theorem cutSize_eq_of_equal_growth_support {n : ℕ} {net g p q : Arcs}
    (hp : GrowsAlong n net g p) (hq : GrowsAlong n net g q)
    (heq : (vertices n (p.reverse ++ g)).toFinset.card =
      (vertices n (q.reverse ++ g)).toFinset.card) :
    net.length - (p.reverse ++ g).length = net.length - (q.reverse ++ g).length := by
  have counts (es a : Arcs) (he : GrowsAlong n net a es) :
      (vertices n (es.reverse ++ a)).toFinset.card = (vertices n a).toFinset.card + es.length := by
    induction es generalizing a with
    | nil => simp
    | cons e es ih =>
      obtain ⟨he, hes⟩ := he
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
        Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] using
        (ih (e :: a) hes).trans (congrArg (· + es.length) (card_vertices_grow he))
  rw [counts p g hp, counts q g hq] at heq
  simp only [List.length_append, List.length_reverse]
  omega

/-- For a subgraph `g` of a network `net` on `n` taxa, list the valid smoothed digraphs
obtained by reversing up to `k` extension steps. Each reverse step removes an arc from an
unlabelled unary source, provided its re-insertion is an (E1) or (E2) step.

Sources: Kelk, Linz and Semple, §3; reverse enumeration derived here,
https://doi.org/10.37236/13976. -/
def ungrow (n : ℕ) (net : Arcs) : ℕ → Arcs → List Arcs
  | 0, g => let d := reduced n g; if validShape n d then [d] else []
  | k + 1, g =>
    let d := reduced n g
    let here := if validShape n d then [d] else []
    here ++ g.flatMap fun e =>
      if e.1 ≤ n || !(parents g e.1).isEmpty || (children g e.1).length != 1 then []
      else
        let prev := g.erase e
        if canGrow n net prev e then ungrow n net k prev else []

/-- For a rooted binary network `net` on `n` taxa, enumerate embedded phylogenetic digraphs
with cut size `k`, up to subdivision (possibly with repetitions). Their weak components give
the pieces; the taxon sets partition `1, …, n`, with the exceptional isolated root allowed.
Only `0` can be a source of out-degree **one**; other sources of out-degree **two** may occur
even in its component. An embedding is a subgraph which suppresses to the given pieces;
its extension grows by (E1)/(E2) until neither applies and omits exactly `k` network edges.

Sources: Kelk, Linz and Semple, §§3–4, Proposition 7, https://doi.org/10.37236/13976. -/
def displayedAtCut (n : ℕ) (net : Arcs) (k : ℕ) : List Arcs :=
  (net.sublistsLen k).flatMap fun cut =>
    let r := cut.foldl List.erase net
    if net.any (canGrow n net r) then [] else ungrow n net r.length r

/-- Given two arc lists and an injective partial matching `f`, test whether it extends by
bijecting the still-unmatched source and target vertices (two duplicate-free lists disjoint
from the domain and range of `f`) and carries one arc multiset onto the other.

Sources: Kelk, Linz and Semple, §2; bijection search derived here,
https://doi.org/10.37236/13976. -/
def assign (g h : Arcs) : List ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], bs, f => bs.isEmpty && List.isPerm (g.map fun (u, v) =>
      ((f.lookup u).getD u, (f.lookup v).getD v)) h
  | u :: us, bs, f => bs.any fun v =>
    (parents g u).length == (parents h v).length &&
      (children g u).length == (children h v).length &&
      f.all (fun (a, b) => g.count (u, a) == h.count (v, b) &&
        g.count (a, u) == h.count (b, v)) && assign g h us (bs.erase v) ((u, v) :: f)

/-- Two `n`-taxon presentations are isomorphic when a bijection fixes `0, …, n` and preserves
the multiset of directed edges. The search bijects their unlabelled endpoints, pruning choices
only by degrees and edge multiplicities to already paired vertices.

Sources: Kelk, Linz and Semple, §§2–3, https://doi.org/10.37236/13976. -/
def labelledIso (n : ℕ) (g h : Arcs) : Bool :=
  g.length == h.length && (List.isPerm g h ||
    assign g h ((vertices n g).filter (n < ·)) ((vertices n h).filter (n < ·))
      ((List.range (n + 1)).map fun x => (x, x)))

/-- Starting from a duplicate-free vertex list, return the vertices reachable in at most
the specified number of directed steps, including zero steps.

Sources: Kelk, Linz and Semple, §2; bounded reachability test derived here,
https://doi.org/10.37236/13976. -/
def forward (g : Arcs) : ℕ → List ℕ → List ℕ
  | 0, vs => vs
  | k + 1, vs =>
    let ws := (vs ++ vs.flatMap (children g)).eraseDups
    if ws.length == vs.length then vs else forward g k ws

/-- The extra condition that the weak component containing `0` has no other source, for an
acyclic digraph with root `0`. Equivalently, the vertices reachable from `0` are closed under
parents. This is **not** a condition on agreement digraphs in the paper.

Sources: comparison with Kelk, Linz and Semple, §3, https://doi.org/10.37236/13976;
the stronger predicate is introduced here. -/
def uniqueRootSource (g : Arcs) : Bool :=
  let vs := forward g g.length [0]
  vs.all fun v => (parents g v).all vs.contains

/-- For rooted binary tree-child networks `g,h` on `n` taxa, there exists an agreement tree-child
digraph with respective cut sizes `a,b` if their lists of displayed shapes contain isomorphic
pieces (the entire disjoint union is matched), each non-leaf having a tree or leaf child.
`strict = false` is the published definition; `strict = true` additionally requires the root
component to have only one source.

Sources: Kelk, Linz and Semple, §§3–5, https://doi.org/10.37236/13976. -/
def agreementAtCuts (n : ℕ) (g h : Arcs) (strict : Bool) (a b : ℕ) : Bool :=
  let right := displayedAtCut n h b
  (displayedAtCut n g a).any fun d => treeChild (vertices n d) d &&
    (!strict || uniqueRootSource d) && right.any (labelledIso n d)

/-- A specified leaf-labelled digraph `d` is an agreement digraph of binary networks `g,h`
on `n` taxa if a root- and label-preserving copy of its entire disjoint union occurs as a
phylogenetic digraph of each. The two embeddings and their cut sizes are independent.

Sources: Kelk, Linz and Semple, §§3–5, https://doi.org/10.37236/13976. -/
def IsAgreementDigraph (n : ℕ) (g h d : Arcs) : Prop :=
  (∃ a, (displayedAtCut n g a).any (labelledIso n d) = true) ∧
  (∃ b, (displayedAtCut n h b).any (labelledIso n d) = true)

/-- For rooted binary networks on `n` taxa, a specified agreement digraph is tree-child if
in the smoothed digraph itself every non-leaf has a tree or leaf child. This tests the given
digraph, not one of its subdivisions inside either network.

Sources: Kelk, Linz and Semple, §§3 and 5, https://doi.org/10.37236/13976. -/
def IsAgreementTreeChildDigraph (n : ℕ) (g h d : Arcs) : Prop :=
  IsAgreementDigraph n g h d ∧ treeChild (vertices n d) d = true

/-- For arbitrary arc lists `g,h`, if `agreementAtCuts n g h strict a b` succeeds, its
enumeration yields a witness `d` satisfying `IsAgreementTreeChildDigraph n g h d`.
This holds with or without the extra unique-source restriction. To interpret `d` as an agreement
digraph of two rooted binary tree-child networks on the same `n` taxa, both inputs must be valid:
`isNetwork n g = true` and `isNetwork n h = true`.

Sources: Kelk, Linz and Semple, §§3 and 5, https://doi.org/10.37236/13976; derived here. -/
theorem exists_agreement_of_agreementAtCuts {n a b : ℕ} {g h : Arcs} {strict : Bool}
    (hw : agreementAtCuts n g h strict a b = true) : ∃ d, IsAgreementTreeChildDigraph n g h d := by
  obtain ⟨d, hd, hw⟩ := List.any_eq_true.mp hw
  obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp hw
  have hi : d.isPerm d = true := List.isPerm_iff.mpr (List.Perm.refl _)
  have hrefl : labelledIso n d d = true := by simp [labelledIso, hi]
  exact ⟨d, ⟨⟨a, List.any_eq_true.mpr ⟨d, hd, hrefl⟩⟩, b, hr⟩, (Bool.and_eq_true_iff.mp hc).1⟩

/-- If two arc lists have a tree-child agreement at cut sizes `a,b` with a unique source
in the root component, the same witness passes the published test at those cut sizes.
This implication of tests does not need a separate network-validity hypothesis.

Sources: Kelk, Linz and Semple, §3 and §5, https://doi.org/10.37236/13976; derived here. -/
theorem agreementAtCuts_of_uniqueRootSource {n a b : ℕ} {g h : Arcs}
    (hw : agreementAtCuts n g h true a b = true) : agreementAtCuts n g h false a b = true := by
  unfold agreementAtCuts at hw ⊢
  obtain ⟨d, hd, hw⟩ := List.any_eq_true.mp hw
  refine List.any_eq_true.mpr ⟨d, hd, ?_⟩
  obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp hw
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hc).1, rfl⟩, hr⟩

/-- For two binary tree-child networks on `n` taxa, test whether some agreement tree-child
digraph has total cut size `w`, by considering every split `a + b = w`. Set `strict` only
to require a unique source in the root component.

Sources: Kelk, Linz and Semple, §§3–5, https://doi.org/10.37236/13976. -/
def attainable (n : ℕ) (g h : Arcs) (strict : Bool) (w : ℕ) : Bool :=
  (List.range (w + 1)).any fun a => agreementAtCuts n g h strict a (w - a)

/-- For two rooted binary tree-child networks on `n` taxa, the least cut-size sum among all
agreement tree-child digraphs. `strict = false` gives `m_tc`; `true` restricts the root component
to a single source. The natural-valued minimum defaults to zero if the family is empty.

Sources: Kelk, Linz and Semple, §5, https://doi.org/10.37236/13976. -/
noncomputable def agreementMinimum (n : ℕ) (g h : Arcs) (strict : Bool := false) : ℕ :=
  sInf {w | attainable n g h strict w = true}

private theorem agreementMinimum_eq {n w : ℕ} {g h : Arcs} {strict : Bool}
    (hw : attainable n g h strict w = true)
    (hl : ∀ j < w, ¬attainable n g h strict j = true) : agreementMinimum n g h strict = w := by
  let s : Set ℕ := {j | attainable n g h strict j = true}
  have hmem : w ∈ s := hw
  change sInf s = w
  exact le_antisymm (Nat.sInf_le hmem) (Nat.le_of_not_gt fun hj =>
    hl _ hj (Nat.sInf_mem ⟨w, hmem⟩))

/-- For an edge `e` of `g` and a fresh vertex `z`, replace one occurrence of `e` by
`e.1 → z → e.2`.

Sources: Kelk, Linz and Semple, §5, https://doi.org/10.37236/13976. -/
def subdivide (g : Arcs) (e : ℕ × ℕ) (z : ℕ) : Arcs :=
  (e.1, z) :: (z, e.2) :: g.erase e

-- The inverse of SNPR− is SNPR+: subdivide two edges and add the new reticulation arc.
/-- For binary tree-child networks `g,h` on `n` taxa, deleting a tree-to-reticulation
arc of `g` and suppressing its two endpoints gives a graph isomorphic to `h`.

Sources: Kelk, Linz and Semple, §5, SNPR⁻, https://doi.org/10.37236/13976. -/
def DeletesReticulation (n : ℕ) (g h : Arcs) : Prop :=
  ∃ e ∈ g, (parents g e.1).length = 1 ∧ (children g e.1).length = 2 ∧
    (parents g e.2).length = 2 ∧ (children g e.2).length = 1 ∧
    labelledIso n (smooth (smooth (g.erase e) e.1) e.2) h = true

/-- For binary tree-child networks `g,h` on `n` taxa, prune an arc with tree-vertex tail,
suppress the tail, subdivide an edge not descended from the pruned head, and connect the new
vertex to that head, obtaining `h` up to labelled isomorphism.

Sources: Kelk, Linz and Semple, §5, SNPR±, https://doi.org/10.37236/13976. -/
def MovesTail (n : ℕ) (g h : Arcs) : Prop :=
  ∃ e ∈ g, (parents g e.1).length = 1 ∧ (children g e.1).length = 2 ∧
    let pruned := smooth (g.erase e) e.1
    ∃ f ∈ pruned, ∃ z, z ∉ vertices n pruned ∧
      f.1 ∉ forward pruned pruned.length [e.2] ∧
      labelledIso n ((z, e.2) :: subdivide pruned f z) h = true

/-- Between tree-child networks `g,h` on `n` taxa, a tree-child SNPR sequence of total weight
`w`: start at an isomorphic presentation at weight zero; at each step stay in the class, either
delete a tree-to-reticulation arc and suppress its endpoints, do the inverse insertion (weight
one), or prune at a tree vertex, suppress it, and reattach to a subdivision of an edge not
below the pruned head (weight two). All comparisons fix the root and leaf labels.

Sources: Kelk, Linz and Semple, §5 (SNPR⁻, SNPR⁺, SNPR±), https://doi.org/10.37236/13976. -/
inductive Sequence (n : ℕ) (g : Arcs) : Arcs → ℕ → Prop where
  /-- A tree-child starting network and a label-preserving isomorphism give weight zero.

Sources: Kelk, Linz and Semple, §5, https://doi.org/10.37236/13976. -/
  | nil {h} : isNetwork n g = true → labelledIso n g h = true → Sequence n g h 0
  /-- Extend a sequence by one reticulation deletion or its inverse, ending in another
  tree-child network and increasing the weight by one.

Sources: Kelk, Linz and Semple, §5, https://doi.org/10.37236/13976. -/
  | reticulation {h j w} : Sequence n g h w → isNetwork n j = true →
      (DeletesReticulation n h j ∨ DeletesReticulation n j h) → Sequence n g j (w + 1)
  /-- Extend a sequence by a single tail move to a tree-child network, adding two to its weight.

Sources: Kelk, Linz and Semple, §5, https://doi.org/10.37236/13976. -/
  | regraft {h j w} : Sequence n g h w → isNetwork n j = true →
      MovesTail n h j → Sequence n g j (w + 2)

/-- For rooted binary tree-child networks `g,h` on the same `n` taxa, the minimum total weight
of a tree-child SNPR sequence from `g` to `h`; the natural-valued minimum defaults to zero
when there is no such sequence.

Sources: Kelk, Linz and Semple, §5, https://doi.org/10.37236/13976. -/
noncomputable def distance (n : ℕ) (g h : Arcs) : ℕ := sInf {w | Sequence n g h w}

/-- The two five-leaf networks formed from the common digraph `0 → t → u → p`, `t → C`, `u → D`,
`p → A,h`, `q → B,h`, `h → H`. For `false`, subdivide `u → p`; for `true`, subdivide `0 → t`.
In either case add an arc from the new vertex to `q`. The taxa `A,B,C,D,H` are `1,…,5`.

Sources: original example for the definitions of Kelk, Linz and Semple, §§3–5,
https://doi.org/10.37236/13976. -/
def fiveLeafNetwork (above : Bool) : Arcs :=
  let common : Arcs := [(6, 3), (6, 7), (7, 4), (8, 1), (8, 10), (9, 2), (9, 10), (10, 5)]
  if above then [(0, 11), (11, 6), (11, 9), (7, 8)] ++ common
  else [(0, 6), (7, 11), (11, 8), (11, 9)] ++ common

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
-- The kernel checks finite edge cuts and all smaller feasible weights by reduction.
/-- Both five-leaf presentations are binary tree-child networks. Over the published agreement
tree-child digraphs their minimum cut-size sum is two; imposing a unique source in the root
component changes it to four. This distinguishes the definitions, not the truth of Theorem 1.

Sources: original finite example using Kelk, Linz and Semple, §§3–5,
https://doi.org/10.37236/13976. -/
theorem fiveLeaf_separation :
    isNetwork 5 (fiveLeafNetwork false) = true ∧ isNetwork 5 (fiveLeafNetwork true) = true ∧
    agreementMinimum 5 (fiveLeafNetwork false) (fiveLeafNetwork true) false = 2 ∧
    agreementMinimum 5 (fiveLeafNetwork false) (fiveLeafNetwork true) true = 4 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · apply agreementMinimum_eq (w := 2)
    · exact List.any_eq_true.mpr ⟨1, by decide, by decide +kernel⟩
    · intro j hj
      have h : j = 0 ∨ j = 1 := by omega
      rcases h with rfl | rfl <;> decide +kernel
  · apply agreementMinimum_eq (w := 4)
    · exact List.any_eq_true.mpr ⟨2, by decide, by decide +kernel⟩
    · intro j hj
      have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

end Phylogenetics.SNPR
