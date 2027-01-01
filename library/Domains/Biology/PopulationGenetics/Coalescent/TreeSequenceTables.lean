/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Valid tree sequence tables define a forest at every genomic position

A tree sequence stores the genealogies of a set of genomes along a genome `[0, L)` in tables
(Kelleher, Thornton, Ashander and Ralph 2018, section "Tables for succinct tree sequences").
Here `Tables S`, for a type `S` of allelic states, has

* a node table, a finite list of birth times: row `u` holds the birth time `τ(u)` of node `u`,
  a real number measured backwards (time ago);
* an edge table, a finite list of edges `(ℓ, r, p, c)` with `0 ≤ ℓ < r ≤ L`, each recording that
  on the half-open genomic interval `[ℓ, r)` the node `c` inherits from the parent node `p`;
* a site table, of sites with a position and an ancestral state, and a mutation table, of
  mutations naming a site, the first node to carry the mutation and a derived state.

Nodes are named by their rows: every edge names a parent and a child among the rows of the node
table, every mutation names a row of the site table and a row of the node table, and every site
has a position in `[0, L)`.

The tables are valid (`Tables.IsValid`, section "Validity of a set of tables") when (1) parents
are older than children, `τ(c) < τ(p)` for every edge `(ℓ, r, p, c)`, and (2) for each node `c`,
the intervals `[ℓ, r)` of the edges with child `c` are pairwise disjoint. The parent graph
`Tables.graphAt T x` at a position `x` is the digraph on the nodes with an arc `p → c` for each
edge `(ℓ, r, p, c)` with `ℓ ≤ x < r`.

## Main results

`valid_tables_define_forests` states the page:

* if `T` is valid, then for every `x ∈ [0, L)` each node has at most one parent in `T.graphAt x`,
  every parent is born strictly earlier than its child, `T.graphAt x` has no directed cycle
  (`Digraph.IsAcyclic`) and every chain of parents is finite (`WellFounded`): the active edges
  form the parent map of a forest. The edge endpoints form a finite set, and for `x ≤ y` with no
  edge endpoint in `(x, y]` the parent graphs at `x` and `y` are equal: the forest changes only at
  edge endpoints;
* tables recorded forwards in time (`Tables.IsRecorded`; Algorithm W and section "Essential steps
  in tree sequence recording") are valid. Recording starts from tables with no edges, such as a
  founding population, and appends one row per new genome: its birth time `t` to the node table,
  as a new node `u`, and one edge `(ℓ, r, p, u)` per segment `[ℓ, r)` that `u` inherits from a
  parent `p`, where each parent is born before `u` (`t < τ(p)`) and the segments are pairwise
  disjoint. New sites and mutations may be appended at any step, at any nodes, so also after the
  last birth;
* a haploid birth with one crossover at `x`, `0 < x < L`, as in the source's Wright–Fisher
  Algorithm W, records the newborn `u` with parents `a` and `b` by the edges `(0, x, a, u)` and
  `(x, L, b, u)` (`Tables.addCrossover`); when both parents are born before `u` it is a
  recording step;
* tables with the same node and edge tables are both valid or both not, and have the same parent
  graphs: sites and mutations play no role.

Converting the birth times by a strictly decreasing map, such as forward clock times to times ago,
turns the clock form of condition (1), parents born at earlier clock times, into condition (1) and
keeps condition (2) (`Tables.isValid_mapTimes_iff`).

Whether the forest at a position is a single tree is a separate condition: the tests give valid
tables whose forest has two roots.

## Implementation notes

Nodes are numbered by `ℕ` and the parent graphs are digraphs on `ℕ`; numbers past the end of the
node table are isolated nodes. `Tables.time T u` reads row `u` of the node table, and is `0` past
its end, where no edge points. Condition (2) compares rows of the edge table: two equal rows with
child `c` overlap, as `ℓ < r`, so valid tables repeat no edge.

The source draws the crossover `x` from the open interval `(0, L)` (step W3). At `x = 0` or
`x = L` one of the two edges would have an empty interval, which an edge table excludes, so
`Tables.addCrossover` asks for `0 < x < L`. The source's steps W1 and W2 give the founders and the
first generation of offspring the same birth time `T`, so the first generation's edges join nodes
of equal times; the recording here asks for parents born strictly earlier, as condition (1) needs.

## References

* J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, *Efficient pedigree recording for fast
  population genetics simulation*, PLoS Comput. Biol. 14(11) (2018), e1006581, sections "Tables
  for succinct tree sequences" (with its subsection "Validity of a set of tables"), "Recording the
  pedigree in forwards time" (Algorithm W) and "Essential steps in tree sequence recording".
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceTables

/-- **Edge of an edge table.** An edge $(\ell, r, p, c)$: on the half-open genomic interval
$[\ell, r)$, node $c$ inherits from parent node $p$.

In the definition below the nodes $p$ and $c$ are named by their rows in the node table. Allowing
any real ends $\ell$ and $r$ is introduced here; the page's setting $0 \le \ell < r \le L$ on the
genome $[0, L)$, which the tables impose on every edge they list, is the intended one.

Source: as defined on the repository page `valid-node-and-edge-tables.md` in the folder
`tree-sequence-recording-and-simplification/` of
`graph/roadmap/Biology/coalescent-theory/genomic-inference-of-genealogies-and-demography/`, which
credits [J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, *Efficient pedigree recording for
fast population genetics simulation*][kelleher2018efficient] (sections "Tables for succinct tree
sequences" (subsection "Validity of a set of tables"), "Recording the pedigree in forwards time"
(Algorithm W) and "Essential steps in tree sequence recording") (not read; unverified). -/
structure Edge where
  /-- The left end `ℓ` of the genomic interval. -/
  left : ℝ
  /-- The right end `r` of the genomic interval. -/
  right : ℝ
  /-- The parent node `p`. -/
  parent : ℕ
  /-- The child node `c`. -/
  child : ℕ

/-- **Site.** A site of a site table has a position on the genome and an ancestral state, an
element of a type $S$ of allelic states.

Source: as defined on the repository page `valid-node-and-edge-tables.md` in the folder
`tree-sequence-recording-and-simplification/` of
`graph/roadmap/Biology/coalescent-theory/genomic-inference-of-genealogies-and-demography/`, which
credits [J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, *Efficient pedigree recording for
fast population genetics simulation*][kelleher2018efficient] (sections "Tables for succinct tree
sequences" (subsection "Validity of a set of tables"), "Recording the pedigree in forwards time"
(Algorithm W) and "Essential steps in tree sequence recording") (not read; unverified). -/
structure Site (S : Type*) where
  /-- The position of the site. -/
  position : ℝ
  /-- The ancestral state. -/
  ancestralState : S

/-- **Mutation.** A mutation of a mutation table names a site, the first node to carry it, and a
derived state, an element of a type $S$ of allelic states.

In the definition below the site and the node are named by their rows in the site table and the
node table.

Source: as defined on the repository page `valid-node-and-edge-tables.md` in the folder
`tree-sequence-recording-and-simplification/` of
`graph/roadmap/Biology/coalescent-theory/genomic-inference-of-genealogies-and-demography/`, which
credits [J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, *Efficient pedigree recording for
fast population genetics simulation*][kelleher2018efficient] (sections "Tables for succinct tree
sequences" (subsection "Validity of a set of tables"), "Recording the pedigree in forwards time"
(Algorithm W) and "Essential steps in tree sequence recording") (not read; unverified). -/
structure Mutation (S : Type*) where
  /-- The site of the mutation, as a row of the site table. -/
  site : ℕ
  /-- The first node to carry the mutation, as a row of the node table. -/
  node : ℕ
  /-- The derived state. -/
  derivedState : S

/-- **Tree sequence tables.** Tables on a genome `[0, L)`, for a type `S` of allelic states
(Kelleher, Thornton, Ashander and Ralph 2018, section "Tables for succinct tree sequences"): a node
table, a finite list of birth times, where row `u` holds the birth time `τ(u)` of node `u`,
measured backwards (time ago); an edge table, a finite list of edges `(ℓ, r, p, c)` with
`0 ≤ ℓ < r ≤ L`, meaning that on the half-open interval `[ℓ, r)` the node `c` inherits from the
parent node `p`, where `p` and `c` are rows of the node table; a site table, a finite list of
sites, each with a position in `[0, L)` and an ancestral state; and a mutation table, a finite list
of mutations, each naming a row of the site table, a row of the node table (the first node to carry
the mutation) and a derived state. -/
structure Tables (S : Type*) where
  /-- The length `L` of the genome `[0, L)`. -/
  seqLength : ℝ
  /-- The node table: row `u` holds the birth time of node `u`, measured backwards (time ago). -/
  nodes : List ℝ
  /-- The edge table. -/
  edges : List Edge
  /-- The site table. -/
  sites : List (Site S)
  /-- The mutation table. -/
  mutations : List (Mutation S)
  /-- Every edge `(ℓ, r, p, c)` has `0 ≤ ℓ < r ≤ L`. -/
  edge_interval : ∀ e ∈ edges, 0 ≤ e.left ∧ e.left < e.right ∧ e.right ≤ seqLength
  /-- Every edge names a parent and a child among the rows of the node table. -/
  edge_node : ∀ e ∈ edges, e.parent < nodes.length ∧ e.child < nodes.length
  /-- Every site has a position in `[0, L)`. -/
  site_position : ∀ s ∈ sites, 0 ≤ s.position ∧ s.position < seqLength
  /-- Every mutation names a row of the site table and a row of the node table. -/
  mutation_row : ∀ m ∈ mutations, m.site < sites.length ∧ m.node < nodes.length

namespace Tables

variable {S : Type*}

-- The birth time `τ(u)` of node `u`: row `u` of the node table, and `0` past its end, where no
-- edge points.
def time (T : Tables S) (u : ℕ) : ℝ := T.nodes.getD u 0

/-- **Valid tree sequence tables.** Tree sequence tables are valid (Kelleher, Thornton, Ashander
and Ralph 2018, section "Validity of a set of tables") when (1) parents are older than children:
`τ(c) < τ(p)` for every edge `(ℓ, r, p, c)`, where `τ(u)` is the birth time of node `u`; and
(2) for each node `c`, the intervals `[ℓ, r)` of the edges with child `c`, one for each such row of
the edge table, are pairwise disjoint. -/
def IsValid (T : Tables S) : Prop :=
  (∀ e ∈ T.edges, T.time e.child < T.time e.parent) ∧
    ∀ c : ℕ, (T.edges.filter fun e => e.child = c).Pairwise fun e f =>
      Disjoint (Set.Ico e.left e.right) (Set.Ico f.left f.right)

/-- **Parent graph of tree sequence tables at a position.** For tree sequence tables `T` and a
real number `x`, the digraph on the natural numbers, which name the nodes, with an arc from `p` to
`c` when some edge `(ℓ, r, p, c)` of `T` has `ℓ ≤ x < r`. -/
def graphAt (T : Tables S) (x : ℝ) : Digraph ℕ where
  Adj p c := ∃ e ∈ T.edges, e.parent = p ∧ e.child = c ∧ x ∈ Set.Ico e.left e.right

/-! ### The forest at a position -/

theorem graphAt_adj {T : Tables S} {x : ℝ} {p c : ℕ} :
    (T.graphAt x).Adj p c ↔
      ∃ e ∈ T.edges, e.parent = p ∧ e.child = c ∧ e.left ≤ x ∧ x < e.right :=
  Iff.rfl

namespace IsValid

variable {T : Tables S}

-- A parent is born strictly earlier than its child.
theorem time_lt (hT : T.IsValid) {x : ℝ} {p c : ℕ} (h : (T.graphAt x).Adj p c) :
    T.time c < T.time p := by
  obtain ⟨e, he, rfl, rfl, -⟩ := h
  exact hT.1 e he

-- Each node has at most one parent at a position.
theorem parent_unique (hT : T.IsValid) {x : ℝ} {p q c : ℕ} (hp : (T.graphAt x).Adj p c)
    (hq : (T.graphAt x).Adj q c) : p = q := by
  obtain ⟨e, he, rfl, rfl, hxe⟩ := hp
  obtain ⟨f, hf, rfl, hfc, hxf⟩ := hq
  by_contra hne
  have hef : e ≠ f := by
    rintro rfl
    exact hne rfl
  have : Std.Symm fun e f : Edge => Disjoint (Set.Ico e.left e.right) (Set.Ico f.left f.right) :=
    ⟨fun _ _ h => h.symm⟩
  have hd := (hT.2 e.child).forall (List.mem_filter.2 ⟨he, by simp⟩)
    (List.mem_filter.2 ⟨hf, by simp [hfc]⟩) hef
  exact Set.disjoint_left.1 hd hxe hxf

-- Birth times strictly increase along every chain of parents.
theorem time_lt_of_transGen (hT : T.IsValid) {x : ℝ} {u v : ℕ}
    (h : Relation.TransGen (T.graphAt x).Adj u v) : T.time v < T.time u := by
  induction h with
  | single h => exact hT.time_lt h
  | tail _ h ih => exact (hT.time_lt h).trans ih

-- There is no directed cycle.
theorem isAcyclic (hT : T.IsValid) (x : ℝ) : (T.graphAt x).IsAcyclic :=
  fun _ h => lt_irrefl _ (hT.time_lt_of_transGen h)

-- Every chain of parents is finite: fewer of the finitely many birth times of parents are
-- earlier than a parent's birth time than are earlier than its child's.
theorem wellFounded (hT : T.IsValid) (x : ℝ) : WellFounded (T.graphAt x).Adj := by
  classical
  let above : ℕ → ℕ := fun v =>
    ((T.edges.map fun e => T.time e.parent).toFinset.filter (T.time v < ·)).card
  refine Subrelation.wf (r := InvImage (· < ·) above) (fun {p c} h => ?_)
    (InvImage.wf above wellFounded_lt)
  obtain ⟨e, he, rfl, rfl, -⟩ := h
  have hlt := hT.1 e he
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨T.time e.parent, ?_, ?_⟩)
  · intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hlt.trans hy.2⟩
  · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map]
    exact ⟨⟨e, he, rfl⟩, hlt⟩
  · simp

end IsValid

-- The edge endpoints form a finite set.
theorem finite_endpoints (T : Tables S) :
    {b : ℝ | ∃ e ∈ T.edges, b = e.left ∨ b = e.right}.Finite := by
  refine (List.finite_toSet (T.edges.map Edge.left ++ T.edges.map Edge.right)).subset ?_
  rintro b ⟨e, he, rfl | rfl⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem he)
  · exact List.mem_append_right _ (List.mem_map_of_mem he)

-- The parent graph changes only at edge endpoints.
theorem graphAt_eq_of_forall_notMem_Ioc (T : Tables S) {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ e ∈ T.edges, e.left ∉ Set.Ioc x y ∧ e.right ∉ Set.Ioc x y) :
    T.graphAt x = T.graphAt y := by
  ext p c
  simp only [graphAt_adj]
  constructor
  · rintro ⟨e, he, hp, hc, h₁, h₂⟩
    exact ⟨e, he, hp, hc, h₁.trans hxy, lt_of_not_ge fun hry => (h e he).2 ⟨h₂, hry⟩⟩
  · rintro ⟨e, he, hp, hc, h₁, h₂⟩
    exact ⟨e, he, hp, hc, le_of_not_gt fun hlx => (h e he).1 ⟨hlx, h₁⟩, hxy.trans_lt h₂⟩

-- Validity depends only on the node and edge tables.
theorem isValid_congr {S' : Type*} {T : Tables S} {T' : Tables S'} (hn : T.nodes = T'.nodes)
    (he : T.edges = T'.edges) : T.IsValid ↔ T'.IsValid := by
  simp only [IsValid, time, hn, he]

-- The parent graphs depend only on the edge table.
theorem graphAt_congr {S' : Type*} {T : Tables S} {T' : Tables S'} (he : T.edges = T'.edges)
    (x : ℝ) : T.graphAt x = T'.graphAt x := by
  ext p c
  simp only [graphAt_adj, he]

-- Relabelling every birth time by a map `g`, such as the conversion of forward clock times to
-- times ago.
def mapTimes (T : Tables S) (g : ℝ → ℝ) : Tables S where
  seqLength := T.seqLength
  nodes := T.nodes.map g
  edges := T.edges
  sites := T.sites
  mutations := T.mutations
  edge_interval := T.edge_interval
  edge_node := by simpa only [List.length_map] using T.edge_node
  site_position := T.site_position
  mutation_row := by simpa only [List.length_map] using T.mutation_row

theorem time_mapTimes {T : Tables S} {g : ℝ → ℝ} {u : ℕ} (hu : u < T.nodes.length) :
    (T.mapTimes g).time u = g (T.time u) := by
  simp [time, mapTimes, List.getD_eq_getElem?_getD, hu]

-- Converting birth times by a strictly decreasing map, such as forward clock times to times ago,
-- turns the clock form of condition (1), parents born at earlier clock times, into condition (1),
-- and keeps condition (2).
theorem isValid_mapTimes_iff {T : Tables S} {g : ℝ → ℝ} (hg : StrictAnti g) :
    (T.mapTimes g).IsValid ↔ (∀ e ∈ T.edges, T.time e.parent < T.time e.child) ∧
      ∀ c : ℕ, (T.edges.filter fun e => e.child = c).Pairwise fun e f =>
        Disjoint (Set.Ico e.left e.right) (Set.Ico f.left f.right) := by
  refine and_congr ⟨fun h e he => ?_, fun h e he => ?_⟩ Iff.rfl
  · have := h e he
    rw [time_mapTimes (T.edge_node e he).2, time_mapTimes (T.edge_node e he).1] at this
    exact hg.lt_iff_gt.1 this
  · rw [time_mapTimes (T.edge_node e he).2, time_mapTimes (T.edge_node e he).1]
    exact hg (h e he)

/-! ### Forward-time recording -/

/-- **Recording a new genome.** In forward-time recording, tree sequence tables on a genome
$[0, L)$ record a new genome by appending one row: its birth time $t$ to the node table, as the new
node $u$ (the next row), and one edge $(\ell, r, p, u)$ per parental segment it inherits to the
edge table, each with a parent $p$ among the existing nodes and $0 \le \ell < r \le L$.

Allowing any real birth time $t$ and any list of such edges is introduced here; the page's setting,
one edge per parental segment that the new genome inherits, is the intended one.

Source: as defined on the repository page `valid-node-and-edge-tables.md` in the folder
`tree-sequence-recording-and-simplification/` of
`graph/roadmap/Biology/coalescent-theory/genomic-inference-of-genealogies-and-demography/`, which
credits [J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, *Efficient pedigree recording for
fast population genetics simulation*][kelleher2018efficient] (sections "Tables for succinct tree
sequences" (subsection "Validity of a set of tables"), "Recording the pedigree in forwards time"
(Algorithm W) and "Essential steps in tree sequence recording") (not read; unverified). -/
def addGenome (T : Tables S) (t : ℝ) (newEdges : List Edge)
    (h : ∀ e ∈ newEdges, e.child = T.nodes.length ∧ e.parent < T.nodes.length ∧
      0 ≤ e.left ∧ e.left < e.right ∧ e.right ≤ T.seqLength) : Tables S where
  seqLength := T.seqLength
  nodes := T.nodes ++ [t]
  edges := T.edges ++ newEdges
  sites := T.sites
  mutations := T.mutations
  edge_interval e he := by
    rcases List.mem_append.1 he with he | he
    · exact T.edge_interval e he
    · obtain ⟨-, -, h₁, h₂, h₃⟩ := h e he
      exact ⟨h₁, h₂, h₃⟩
  edge_node e he := by
    rw [List.length_append, List.length_singleton]
    rcases List.mem_append.1 he with he | he
    · obtain ⟨h₁, h₂⟩ := T.edge_node e he
      omega
    · obtain ⟨h₁, h₂, -⟩ := h e he
      omega
  site_position := T.site_position
  mutation_row m hm := by
    rw [List.length_append, List.length_singleton]
    obtain ⟨h₁, h₂⟩ := T.mutation_row m hm
    exact ⟨h₁, by omega⟩

/-- **Recording new mutations.** In forward-time recording, new mutations go in the site and
mutation tables at the node where they arise: tree sequence tables on a genome $[0, L)$ record new
sites, each at a position in $[0, L)$, by appending them to the site table, and new mutations, each
naming a site of the extended site table, the node where it arises and a derived state, by
appending them to the mutation table. The node and edge tables are unchanged.

In the definition below the sites and nodes are named by their rows in the site table and the node
table.

Source: as defined on the repository page `valid-node-and-edge-tables.md` in the folder
`tree-sequence-recording-and-simplification/` of
`graph/roadmap/Biology/coalescent-theory/genomic-inference-of-genealogies-and-demography/`, which
credits [J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, *Efficient pedigree recording for
fast population genetics simulation*][kelleher2018efficient] (sections "Tables for succinct tree
sequences" (subsection "Validity of a set of tables"), "Recording the pedigree in forwards time"
(Algorithm W) and "Essential steps in tree sequence recording") (not read; unverified). -/
def addMutations (T : Tables S) (newSites : List (Site S)) (newMutations : List (Mutation S))
    (hs : ∀ s ∈ newSites, 0 ≤ s.position ∧ s.position < T.seqLength)
    (hm : ∀ m ∈ newMutations,
      m.site < T.sites.length + newSites.length ∧ m.node < T.nodes.length) : Tables S where
  seqLength := T.seqLength
  nodes := T.nodes
  edges := T.edges
  sites := T.sites ++ newSites
  mutations := T.mutations ++ newMutations
  edge_interval := T.edge_interval
  edge_node := T.edge_node
  site_position s hs' := by
    rcases List.mem_append.1 hs' with hs' | hs'
    · exact T.site_position s hs'
    · exact hs s hs'
  mutation_row m hm' := by
    rw [List.length_append]
    rcases List.mem_append.1 hm' with hm' | hm'
    · obtain ⟨h₁, h₂⟩ := T.mutation_row m hm'
      exact ⟨by omega, h₂⟩
    · exact hm m hm'

/-- **Wright–Fisher birth in tree sequence tables.** For tree sequence tables `T` on `[0, L)`, a
time `t`, a crossover position `x` with `0 < x < L` and rows `a` and `b` of the node table, the
tables obtained from `T` by appending a new node `u`, the next row of the node table, with birth
time `t`, and the two edges `(0, x, a, u)` and `(x, L, b, u)`: `u` inherits `[0, x)` from `a` and
`[x, L)` from `b` (Kelleher, Thornton, Ashander and Ralph 2018, Algorithm W, step W4). The site and
mutation tables are unchanged. -/
def addCrossover (T : Tables S) (t x : ℝ) (a b : ℕ) (ha : a < T.nodes.length)
    (hb : b < T.nodes.length) (hx : 0 < x ∧ x < T.seqLength) : Tables S :=
  T.addGenome t [⟨0, x, a, T.nodes.length⟩, ⟨x, T.seqLength, b, T.nodes.length⟩] (by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨rfl, ha, le_rfl, hx.1, hx.2.le⟩
    · exact ⟨rfl, hb, hx.1.le, hx.2, le_rfl⟩)

/-- **Forward-time recording of tree sequence tables.** The tree sequence tables recorded forwards
in time (Kelleher, Thornton, Ashander and Ralph 2018, sections "Recording the pedigree in forwards
time" and "Essential steps in tree sequence recording") are those obtained from tables with no
edges by finitely many steps of two kinds. A birth appends a new node `u`, the next row of the node
table, with birth time `t`, and edges `(ℓ, r, p, u)` with `0 ≤ ℓ < r ≤ L`, one for each segment
`[ℓ, r)` that `u` inherits from a parent `p` among the existing rows, where every parent is born
before `u` (`t < τ(p)`) and the segments are pairwise disjoint. A mutation step appends new sites,
at positions in `[0, L)`, and new mutations, each naming a row of the extended site table and an
existing node. -/
inductive IsRecorded : Tables S → Prop
  /-- Tables with no edges, such as a founding population. -/
  | founders {T : Tables S} (h : T.edges = []) : IsRecorded T
  /-- A birth after the parents of its pairwise disjoint segments. -/
  | birth {T : Tables S} (hT : IsRecorded T) (t : ℝ) (newEdges : List Edge)
      (h : ∀ e ∈ newEdges, e.child = T.nodes.length ∧ e.parent < T.nodes.length ∧
        0 ≤ e.left ∧ e.left < e.right ∧ e.right ≤ T.seqLength)
      (older : ∀ e ∈ newEdges, t < T.time e.parent)
      (disjoint : newEdges.Pairwise fun e f =>
        Disjoint (Set.Ico e.left e.right) (Set.Ico f.left f.right)) :
      IsRecorded (T.addGenome t newEdges h)
  /-- New sites and mutations. -/
  | mutations {T : Tables S} (hT : IsRecorded T) (newSites : List (Site S))
      (newMutations : List (Mutation S))
      (hs : ∀ s ∈ newSites, 0 ≤ s.position ∧ s.position < T.seqLength)
      (hm : ∀ m ∈ newMutations,
        m.site < T.sites.length + newSites.length ∧ m.node < T.nodes.length) :
      IsRecorded (T.addMutations newSites newMutations hs hm)

theorem time_addGenome_self {T : Tables S} {t : ℝ} {newEdges : List Edge} {h} :
    (T.addGenome t newEdges h).time T.nodes.length = t := by
  simp [time, addGenome]

-- Recording a genome born after the parents of its pairwise disjoint segments keeps tables valid:
-- the new node is the child of no earlier edge.
theorem IsValid.addGenome {T : Tables S} (hT : T.IsValid) {t : ℝ} {newEdges : List Edge} {h}
    (older : ∀ e ∈ newEdges, t < T.time e.parent)
    (disjoint : newEdges.Pairwise fun e f =>
      Disjoint (Set.Ico e.left e.right) (Set.Ico f.left f.right)) :
    (T.addGenome t newEdges h).IsValid := by
  refine ⟨fun e he => ?_, fun c => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨hp, hc⟩ := T.edge_node e he
      simp only [time, Tables.addGenome]
      rw [List.getD_append _ _ _ _ hc, List.getD_append _ _ _ _ hp]
      exact hT.1 e he
    · obtain ⟨hc, hp, -⟩ := h e he
      rw [hc, time_addGenome_self]
      simp only [time, Tables.addGenome]
      rw [List.getD_append _ _ _ _ hp]
      exact older e he
  · change ((T.edges ++ newEdges).filter fun e => e.child = c).Pairwise _
    rw [List.filter_append, List.pairwise_append]
    refine ⟨hT.2 c, disjoint.filter _, fun e he f hf => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at he hf
    have h₁ := (T.edge_node e he.1).2
    have h₂ := (h f hf.1).1
    omega

-- Recorded tables are valid.
theorem IsRecorded.isValid {T : Tables S} (hT : T.IsRecorded) : T.IsValid := by
  induction hT with
  | founders h =>
    refine ⟨fun e he => by simp [h] at he, fun c => ?_⟩
    simp [h]
  | birth _ t newEdges h older disjoint ih => exact ih.addGenome older disjoint
  | mutations _ newSites newMutations hs hm ih => exact ih

-- A Wright–Fisher birth after both parents is a recording step.
theorem IsRecorded.addCrossover {T : Tables S} (hT : T.IsRecorded) {t x : ℝ} {a b : ℕ}
    {ha : a < T.nodes.length} {hb : b < T.nodes.length} {hx : 0 < x ∧ x < T.seqLength}
    (hta : t < T.time a) (htb : t < T.time b) :
    (T.addCrossover t x a b ha hb hx).IsRecorded := by
  refine IsRecorded.birth hT t _ _ ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hta
    · exact htb
  · rw [List.pairwise_pair]
    exact Set.Ico_disjoint_Ico_same

end Tables

open Tables

variable {S : Type*}

/-- **Valid node and edge tables define a forest at every genomic position.** For tree sequence
tables on a genome `[0, L)` (Kelleher, Thornton, Ashander and Ralph 2018, sections "Validity of a
set of tables" and "Recording the pedigree in forwards time"), write `τ(u)` for the birth time of
node `u`.

1. If tables `T` are valid, then for every `x ∈ [0, L)` the edges `(ℓ, r, p, c)` of `T` with
   `ℓ ≤ x < r` form the parent map of a forest: in the parent graph of `T` at `x`, each node has at
   most one parent, every parent is born strictly earlier than its child (`τ(c) < τ(p)`), there is
   no directed cycle, and every chain of parents is finite. Moreover the edge endpoints of `T` form
   a finite set, and for real numbers `x ≤ y` such that no edge endpoint of `T` lies in `(x, y]`
   the parent graphs of `T` at `x` and at `y` are equal.
2. Tables recorded forwards in time are valid.
3. If tables `T` are recorded forwards in time, `t` is a time, `x` is a crossover position with
   `0 < x < L`, and `a` and `b` are rows of the node table with `t < τ(a)` and `t < τ(b)`, then the
   tables obtained from `T` by recording a newborn `u` with birth time `t` and the edges
   `(0, x, a, u)` and `(x, L, b, u)` are recorded forwards in time.
4. Tables with the same node table and the same edge table are both valid or both not, and have the
   same parent graph at every position: the site and mutation tables affect neither. -/
theorem valid_tables_define_forests :
    (∀ T : Tables S, T.IsValid →
      (∀ x ∈ Set.Ico 0 T.seqLength,
        (∀ ⦃p q c : ℕ⦄, (T.graphAt x).Adj p c → (T.graphAt x).Adj q c → p = q) ∧
        (∀ ⦃p c : ℕ⦄, (T.graphAt x).Adj p c → T.time c < T.time p) ∧
        (T.graphAt x).IsAcyclic ∧ WellFounded (T.graphAt x).Adj) ∧
      {b : ℝ | ∃ e ∈ T.edges, b = e.left ∨ b = e.right}.Finite ∧
      ∀ x y : ℝ, x ≤ y → (∀ e ∈ T.edges, e.left ∉ Set.Ioc x y ∧ e.right ∉ Set.Ioc x y) →
        T.graphAt x = T.graphAt y) ∧
    (∀ T : Tables S, T.IsRecorded → T.IsValid) ∧
    (∀ (T : Tables S) (t x : ℝ) (a b : ℕ) (ha : a < T.nodes.length) (hb : b < T.nodes.length)
      (hx : 0 < x ∧ x < T.seqLength), T.IsRecorded → t < T.time a → t < T.time b →
        (T.addCrossover t x a b ha hb hx).IsRecorded) ∧
    ∀ T T' : Tables S, T.nodes = T'.nodes → T.edges = T'.edges →
      (T.IsValid ↔ T'.IsValid) ∧ ∀ x, T.graphAt x = T'.graphAt x :=
  ⟨fun T hT => ⟨fun x _ => ⟨fun _ _ _ => hT.parent_unique, fun _ _ => hT.time_lt,
      hT.isAcyclic x, hT.wellFounded x⟩, T.finite_endpoints,
      fun _ _ => T.graphAt_eq_of_forall_notMem_Ioc⟩,
    fun _ hT => hT.isValid,
    fun _ _ _ _ _ _ _ _ hT hta htb => hT.addCrossover hta htb,
    fun _ _ hn he => ⟨isValid_congr hn he, graphAt_congr he⟩⟩

end Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceTables
