/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Games.Parity
public import Cslib.Foundations.Semantics.FLTS.Basic
public import Mathlib.Combinatorics.Quiver.Path

/-!
# Arenas, strategies and memory structures

Edges, not just their endpoints, are observable. We use `Player.even` for Eve and
`Player.odd` for Adam, without imposing a parity condition. A qualitative condition can
be any set of infinite plays. Determinacy is a property, not an assumption.

## Reference

N. Fijalkow, “Introduction”, in *Games on Graphs: From Logic and Automata to Algorithms*,
[arXiv:2305.10546v2](https://arxiv.org/abs/2305.10546v2), §§1.1, 1.3, 1.8.
-/

@[expose] public section

namespace Cslib.Games

universe u v w

/-- A total directed multigraph with an owner at each vertex. `source` and `target`
are respectively the book's `In` and `Out`. -/
structure Arena where
  Vertex : Type u
  Edge : Type v
  source : Edge → Vertex
  target : Edge → Vertex
  total : ∀ x, ∃ e, source e = x
  owner : Vertex → Player

namespace Arena

variable (A : Arena.{u, v})

/-- A move at `x` is a choice of an edge out of `x`, not just of a successor. -/
abbrev Move (x : A.Vertex) := {e : A.Edge // A.source e = x}

/-- The homs of the arena quiver retain the identities of parallel edges. -/
@[reducible] def quiver : Quiver A.Vertex where
  Hom x y := {e : A.Edge // A.source e = x ∧ A.target e = y}

attribute [local instance] quiver

/-- Both boundaries are observable, including on paths of length zero. -/
structure History where
  first : A.Vertex
  last : A.Vertex
  path : @Quiver.Path A.Vertex A.quiver first last

/-- The zero-edge history at `x`. -/
def History.nil (x : A.Vertex) : A.History := ⟨x, x, .nil⟩

/-- Continue a history along the chosen outgoing edge. -/
def History.snoc {A : Arena} (h : A.History) (e : A.Move h.last) : A.History :=
  ⟨h.first, A.target e, h.path.cons ⟨e.val, e.property, rfl⟩⟩

/-- Number of traversed edges, with no quiver instance required of the caller. -/
def History.length {A : Arena} (h : A.History) : ℕ := h.path.length

/-- Join histories with matching endpoints, preserving all parallel-edge choices. -/
def History.append {A : Arena} (h k : A.History) (join : h.last = k.first) : A.History :=
  ⟨h.first, k.last, (join ▸ h.path).comp k.path⟩

/-- Concatenating three compatible histories does not depend on the grouping. -/
theorem History.append_assoc {A : Arena} (h k l : A.History) (hk : h.last = k.first)
    (kl : k.last = l.first) :
    (h.append k hk).append l kl = h.append (k.append l kl) hk := by
  rcases h with ⟨a, b, f⟩
  rcases k with ⟨c, d, g⟩
  rcases l with ⟨e, z, i⟩
  change b = c at hk
  change d = e at kl
  subst c e
  exact congrArg (History.mk a z) (Quiver.Path.comp_assoc f g i)

/-- An infinite edge stream with an initial vertex and matching successive endpoints. -/
@[ext] structure Play where
  start : A.Vertex
  edges : ωSequence A.Edge
  first_edge : A.source (edges 0) = start
  adjacent : ∀ n, A.target (edges n) = A.source (edges (n + 1))

variable {A}

/-- Prefix together with the source equality needed to attach its next edge. -/
def Play.prefixAux (π : A.Play) :
    (n : ℕ) → {h : A.History // A.source (π.edges n) = h.last}
  | 0 => ⟨History.nil A π.start, π.first_edge⟩
  | n + 1 =>
    let h := π.prefixAux n
    ⟨h.val.snoc ⟨π.edges n, h.property⟩, (π.adjacent n).symm⟩

/-- The history up to move `n`, containing exactly the preceding `n` edges. -/
def Play.prefix (π : A.Play) (n : ℕ) : A.History := (π.prefixAux n).val

/-- The next edge really is a move from the end of this prefix. -/
def Play.move (π : A.Play) (n : ℕ) : A.Move (π.prefix n).last :=
  ⟨π.edges n, (π.prefixAux n).property⟩

@[simp] theorem Play.prefix_zero (π : A.Play) : π.prefix 0 = History.nil A π.start := rfl

theorem Play.prefix_succ (π : A.Play) (n : ℕ) :
    π.prefix (n + 1) = (π.prefix n).snoc (π.move n) := rfl

@[simp] theorem Play.prefix_length (π : A.Play) (n : ℕ) : (π.prefix n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

/-- A strategy chooses an actual outgoing edge at each history owned by the player. -/
abbrev Strategy (A : Arena) (p : Player) := (h : A.History) → A.owner h.last = p → A.Move h.last

/-- The specified player's moves, with no constraint at the other player's vertices. -/
def Consistent {p : Player} (σ : A.Strategy p) (π : A.Play) : Prop :=
  ∀ n (owns : A.owner (π.prefix n).last = p), (σ (π.prefix n) owns).val = π.edges n

/-- The strategy of the owner supplies the move. -/
def turn (σ : A.Strategy .even) (τ : A.Strategy .odd) (h : A.History) : A.Move h.last :=
  match owns : A.owner h.last with
  | .even => σ h owns
  | .odd => τ h owns

/-- Successive histories obtained by playing a pair of strategies. -/
def run (σ : A.Strategy .even) (τ : A.Strategy .odd) (v : A.Vertex) : ℕ → A.History
  | 0 => History.nil A v
  | n + 1 => (run σ τ v n).snoc (turn σ τ (run σ τ v n))

/-- Play the pair from `v`, recording every chosen edge. -/
def outcome (σ : A.Strategy .even) (τ : A.Strategy .odd) (v : A.Vertex) : A.Play where
  start := v
  edges := ⟨fun n => (turn σ τ (run σ τ v n)).val⟩
  first_edge := (turn σ τ (run σ τ v 0)).property
  adjacent n := (turn σ τ (run σ τ v (n + 1))).property.symm

private theorem snoc_congr {h k : A.History} (hk : h = k) {e : A.Move h.last}
    {f : A.Move k.last} (ef : e.val = f.val) : h.snoc e = k.snoc f := by
  subst k
  rw [Subtype.ext ef]

@[simp] theorem outcome_prefix (σ : A.Strategy .even) (τ : A.Strategy .odd) (v : A.Vertex)
    (n : ℕ) : (outcome σ τ v).prefix n = run σ τ v n := by
  induction n with
  | zero => rfl
  | succ n ih => exact snoc_congr ih rfl

private theorem turn_even (σ : A.Strategy .even) (τ : A.Strategy .odd) (h : A.History)
    (owns : A.owner h.last = .even) : turn σ τ h = σ h owns := by
  unfold turn
  split <;> rename_i howner <;> first | rfl | cases owns.symm.trans howner

private theorem turn_odd (σ : A.Strategy .even) (τ : A.Strategy .odd) (h : A.History)
    (owns : A.owner h.last = .odd) : turn σ τ h = τ h owns := by
  unfold turn
  split <;> rename_i howner <;> first | rfl | cases owns.symm.trans howner

/-- Both strategies prescribe exactly their own edges of the constructed play. -/
theorem outcome_consistent (σ : A.Strategy .even) (τ : A.Strategy .odd) (v : A.Vertex) :
    Consistent σ (outcome σ τ v) ∧ Consistent τ (outcome σ τ v) := by
  constructor
  · intro n owns
    rw [← turn_even σ τ _ owns, outcome_prefix]
    rfl
  · intro n owns
    rw [← turn_odd σ τ _ owns, outcome_prefix]
    rfl

/-- No other play from the same vertex agrees with both strategies. -/
theorem outcome_unique {σ : A.Strategy .even} {τ : A.Strategy .odd} {π : A.Play}
    (hs : Consistent σ π) (ht : Consistent τ π) : π = outcome σ τ π.start := by
  have step (n : ℕ) : (turn σ τ (π.prefix n)).val = π.edges n := by
    cases h : A.owner (π.prefix n).last with
    | even => rw [turn_even σ τ _ h, hs n h]
    | odd => rw [turn_odd σ τ _ h, ht n h]
  have history (n : ℕ) : π.prefix n = run σ τ π.start n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply snoc_congr ih
      change π.edges n = (turn σ τ (run σ τ π.start n)).val
      rw [← ih, step]
  apply Play.ext
  · rfl
  apply DFunLike.ext
  intro n
  change π.edges n = (turn σ τ (run σ τ π.start n)).val
  rw [← history, step]

/-- Follow the edge of `π` at the history length whenever it is legal. On other
histories seriality supplies a legal move. Thus every play is realizable by strategies. -/
noncomputable def Play.follow (π : A.Play) (p : Player) : A.Strategy p := by
  classical
  exact fun h _ => if legal : A.source (π.edges h.length) = h.last then ⟨_, legal⟩
    else ⟨_, (A.total h.last).choose_spec⟩

theorem Play.consistent_follow (π : A.Play) (p : Player) : Consistent (π.follow p) π := by
  intro n _
  have legal : A.source (π.edges (π.prefix n).length) = (π.prefix n).last := by
    rw [π.prefix_length]
    exact (π.move n).property
  simp only [Play.follow, dite_eq_left legal, π.prefix_length]

/-- The play condition for Adam is exactly the complement of Eve's. -/
def WonBy (W : Set A.Play) : Player → A.Play → Prop
  | .even, π => π ∈ W
  | .odd, π => π ∉ W

/-- The two players have complementary conditions even when no determinacy is known. -/
theorem wonBy_opponent_iff (W : Set A.Play) (p : Player) (π : A.Play) :
    WonBy W p.opponent π ↔ ¬ WonBy W p π := by
  cases p <;> simp [WonBy]

/-- All legal infinite plays from `v` consistent with `σ` have its player's outcome. -/
def WinsFrom (W : Set A.Play) {p : Player} (σ : A.Strategy p) (v : A.Vertex) : Prop :=
  ∀ π : A.Play, π.start = v → Consistent σ π → WonBy W p π

/-- Starts from which the specified player has some winning strategy. -/
def winningRegion (W : Set A.Play) (p : Player) : Set A.Vertex :=
  {v | ∃ σ : A.Strategy p, WinsFrom W σ v}

/-- Pointwise coverage by the winning regions, not postulated for arbitrary `W`. -/
def Determined (W : Set A.Play) : Prop :=
  ∀ v, v ∈ winningRegion W .even ∨ v ∈ winningRegion W .odd

/-- A common start would make the joint outcome both satisfy and fail `W`. -/
theorem disjoint_winningRegion (W : Set A.Play) :
    Disjoint (winningRegion W .even) (winningRegion W .odd) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨σ, hs⟩ ⟨τ, ht⟩
  obtain ⟨he, ho⟩ := outcome_consistent σ τ v
  exact ht (outcome σ τ v) rfl ho (hs _ rfl he)

/-- Read the edges of a finite path in chronological order. -/
def edgeList {x : A.Vertex} : {y : A.Vertex} → @Quiver.Path A.Vertex A.quiver x y → List A.Edge
  | _, .nil => []
  | _, .cons h e => edgeList h ++ [e.val]

/-- The graph path and the sequence prefix describe the very same ordered edges. -/
theorem Play.edgeList_prefix (π : A.Play) (n : ℕ) :
    edgeList (π.prefix n).path = π.edges.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change edgeList (π.prefix n).path ++ [π.edges n] = π.edges.take (n + 1)
    rw [ih, ωSequence.take_succ']

@[simp] theorem edgeList_comp {x y z : A.Vertex} (h : @Quiver.Path A.Vertex A.quiver x y)
    (k : @Quiver.Path A.Vertex A.quiver y z) : edgeList (h.comp k) = edgeList h ++ edgeList k := by
  induction k with
  | nil => simp [edgeList]
  | cons k e ih => simp [edgeList, ih, List.append_assoc]

/-- Edge-labelled memory with an initial state, whether finite or infinite. -/
structure Memory (A : Arena) (M : Type w) extends FLTS M A.Edge where
  initial : M

/-- Interpret the complete edge history, including moves of the other player. -/
def Memory.read {M : Type w} (μ : A.Memory M) (h : A.History) : M :=
  μ.mtr μ.initial (edgeList h.path)

@[simp] theorem Memory.read_nil {M : Type w} (μ : A.Memory M) (v : A.Vertex) :
    μ.read (History.nil A v) = μ.initial := FLTS.mtr_nil_eq

@[simp] theorem Memory.read_snoc {M : Type w} (μ : A.Memory M) (h : A.History)
    (e : A.Move h.last) : μ.read (h.snoc e) = μ.tr (μ.read h) e := FLTS.mtr_concat_eq

/-- Continue the fold from the state reached after the first path. -/
theorem Memory.read_comp {M : Type w} (μ : A.Memory M) {x y z : A.Vertex}
    (h : @Quiver.Path A.Vertex A.quiver x y) (k : @Quiver.Path A.Vertex A.quiver y z) :
    μ.read ⟨x, z, h.comp k⟩ = μ.mtr (μ.read ⟨x, y, h⟩) (edgeList k) := by
  simp only [Memory.read, edgeList_comp, FLTS.mtr_append_eq]

/-- Joining two histories runs the second word from the memory reached by the first. -/
theorem Memory.read_append {M : Type w} (μ : A.Memory M) (h k : A.History)
    (join : h.last = k.first) :
    μ.read (h.append k join) = μ.mtr (μ.read h) (edgeList k.path) := by
  rcases h with ⟨x, y, h⟩
  rcases k with ⟨z, t, k⟩
  change y = z at join
  subst z
  exact μ.read_comp h k

/-- A local policy chooses a legal edge at each vertex owned by the player, reading the current
vertex and the current memory state. -/
abbrev Policy (A : Arena) (p : Player) (M : Type w) :=
  (v : A.Vertex) → A.owner v = p → M → A.Move v

/-- Execute a local policy as a history-dependent strategy. -/
def Memory.strategy {M : Type w} (μ : A.Memory M) {p : Player} (f : A.Policy p M) :
    A.Strategy p := fun h owns => f h.last owns (μ.read h)

/-- Equal last vertices give equal moves, irrespective of how the vertex was reached. -/
def IsPositional {p : Player} (σ : A.Strategy p) : Prop :=
  ∀ (h k : A.History) (a : A.owner h.last = p) (b : A.owner k.last = p),
    h.last = k.last → (σ h a).val = (σ k b).val

/-- Some memory machine with at most `m` states, numbered `Fin k` with `k ≤ m`, and some policy
over it realize exactly the strategy `σ`. Using this finite normal form prevents infinite carriers
from satisfying a size bound. -/
def UsesAtMost {p : Player} (σ : A.Strategy p) (m : ℕ) : Prop :=
  ∃ k ≤ m, ∃ (μ : A.Memory (Fin k)) (f : A.Policy p (Fin k)), μ.strategy f = σ

/-- The memory bound may depend on the particular strategy. -/
def FiniteMemory {p : Player} (σ : A.Strategy p) : Prop := ∃ m, UsesAtMost σ m

/-- Numbering any given machine's states preserves its strategy. -/
theorem Memory.usesAtMost_of_equiv {M : Type w} (μ : A.Memory M) {p : Player} (f : A.Policy p M)
    {k : ℕ} (e : M ≃ Fin k) : UsesAtMost (μ.strategy f) k := by
  let ν : A.Memory (Fin k) := ⟨⟨fun i a => e (μ.tr (e.symm i) a)⟩, e μ.initial⟩
  refine ⟨k, le_rfl, ν, fun v h i => f v h (e.symm i), ?_⟩
  have comm (l : List A.Edge) (s : M) : ν.mtr (e s) l = e (μ.mtr s l) := by
    induction l generalizing s with
    | nil => rfl
    | cons a as ih =>
      simpa only [FLTS.mtr, List.foldl_cons, ν, e.symm_apply_apply] using ih (μ.tr s a)
  funext h owns
  change f _ _ (e.symm (ν.mtr (e μ.initial) _)) = f _ _ (μ.mtr μ.initial _)
  rw [comm, e.symm_apply_apply]

/-- A strategy implemented on a finite carrier uses at most its actual cardinality. -/
theorem Memory.usesAtMost_card {M : Type w} [Fintype M] (μ : A.Memory M) {p : Player}
    (f : A.Policy p M) : UsesAtMost (μ.strategy f) (Fintype.card M) :=
  μ.usesAtMost_of_equiv f (Fintype.equivFin M)

/-- A machine must have an initial state, so no strategy uses zero states. -/
theorem not_usesAtMost_zero {p : Player} (σ : A.Strategy p) : ¬ UsesAtMost σ 0 := by
  rintro ⟨k, hk, μ, _, _⟩
  obtain rfl := Nat.eq_zero_of_le_zero hk
  exact Fin.elim0 μ.initial

/-- One-state memory is equivalent to dependence only on the last vertex. The reverse
construction queries the original strategy only on the zero-edge history at that vertex. -/
theorem usesAtMost_one_iff {p : Player} (σ : A.Strategy p) : UsesAtMost σ 1 ↔ IsPositional σ := by
  constructor
  · rintro ⟨k, hk, μ, f, rfl⟩ h j a b hj
    have same (s t : Fin k) : s = t := by
      apply Fin.ext
      have hs := s.isLt
      have ht := t.isLt
      omega
    change (f h.last a (μ.read h)).val = (f j.last b (μ.read j)).val
    rw [same (μ.read h) (μ.read j)]
    generalize μ.read j = s
    cases h with
    | mk x y h =>
      cases j with
      | mk x' y' j =>
        change y = y' at hj
        subst y'
        rfl
  · intro hp
    let μ : A.Memory (Fin 1) := ⟨⟨fun i _ => i⟩, 0⟩
    refine ⟨1, le_rfl, μ, fun v a _ => σ (History.nil A v) a, ?_⟩
    funext h a
    apply Subtype.ext
    exact hp (History.nil A h.last) h a a rfl

/-- A common objective on colors yields an arena-specific condition on actual plays. -/
def condition {C : Type w} (c : A.Edge → C) (Ω : Set (ωSequence C)) : Set A.Play :=
  {π | π.edges.map c ∈ Ω}

/-- Pointwise winning with an additional requirement on the strategy witness. -/
def winsWith (W : Set A.Play) (p : Player) (P : A.Strategy p → Prop) (v : A.Vertex) : Prop :=
  ∃ σ, P σ ∧ WinsFrom W σ v

/-- A change of names for vertices and edges. The two bijections preserve both endpoints
and the owner, but need not preserve the universe of either carrier. -/
structure Iso (A B : Arena) where
  vertex : A.Vertex ≃ B.Vertex
  edge : A.Edge ≃ B.Edge
  source_eq (e : A.Edge) : B.source (edge e) = vertex (A.source e)
  target_eq (e : A.Edge) : B.target (edge e) = vertex (A.target e)
  owner_eq (x : A.Vertex) : B.owner (vertex x) = A.owner x

namespace Iso

variable {B : Arena} (i : Iso A B)

/-- Undo a change of names. -/
def symm : Iso B A where
  vertex := i.vertex.symm
  edge := i.edge.symm
  source_eq e := i.vertex.injective <| by simpa using (i.source_eq (i.edge.symm e)).symm
  target_eq e := i.vertex.injective <| by simpa using (i.target_eq (i.edge.symm e)).symm
  owner_eq x := by simpa using (i.owner_eq (i.vertex.symm x)).symm

/-- The underlying quiver prefunctor maps arrows by edge identity, not by endpoints alone. -/
def prefunctor : Prefunctor A.Vertex B.Vertex where
  obj := i.vertex
  map e := ⟨i.edge e.val, (i.source_eq _).trans (congrArg i.vertex e.property.1),
    (i.target_eq _).trans (congrArg i.vertex e.property.2)⟩

/-- Relabel a finite history, including both endpoints. -/
def history (h : A.History) : B.History :=
  ⟨i.vertex h.first, i.vertex h.last, i.prefunctor.mapPath h.path⟩

/-- Relabel a legal infinite play, edge for edge. -/
def play (π : A.Play) : B.Play where
  start := i.vertex π.start
  edges := π.edges.map i.edge
  first_edge := (i.source_eq _).trans (congrArg i.vertex π.first_edge)
  adjacent n := (i.target_eq _).trans
    ((congrArg i.vertex (π.adjacent n)).trans (i.source_eq _).symm)

private theorem snoc_as {G : Arena} (h : G.History) (e : G.Move h.last) {y : G.Vertex}
    (endAt : G.target e.val = y) : h.snoc e =
    ⟨h.first, y, h.path.cons ⟨e.val, e.property, endAt⟩⟩ := by
  subst y
  rfl

/-- Mapping a prefix commutes with taking it. -/
theorem play_prefix (π : A.Play) (n : ℕ) : (i.play π).prefix n = i.history (π.prefix n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Play.prefix_succ, Play.prefix_succ]
    let f : B.Move (i.history (π.prefix n)).last :=
      ⟨i.edge (π.edges n), (i.source_eq _).trans (congrArg i.vertex (π.move n).property)⟩
    exact (snoc_congr ih (f := f) rfl).trans (snoc_as _ f (i.target_eq _))

/-- Pull a strategy back to the original names. Its argument is the relabeled history and
its result is the inverse image of the edge it selected. -/
def pull {p : Player} (σ : B.Strategy p) : A.Strategy p := fun h own =>
  let a := σ (i.history h) ((i.owner_eq h.last).trans own)
  ⟨i.edge.symm a.val, i.vertex.injective <| by
    rw [← i.source_eq, Equiv.apply_symm_apply]
    exact a.property⟩

/-- Every play following the pulled-back strategy follows the original after relabeling. -/
theorem consistent_play {p : Player} {σ : B.Strategy p} {π : A.Play} (h : Consistent (i.pull σ) π) :
    Consistent σ (i.play π) := by
  intro n
  rw [i.play_prefix]
  intro owns
  have own : A.owner (π.prefix n).last = p := (i.owner_eq _).symm.trans owns
  change _ = i.edge (π.edges n)
  simpa only [pull, Equiv.apply_symm_apply] using congrArg i.edge (h n own)

/-- Relabeling preserves winning for a pair of colorings that agree on corresponding edges. -/
theorem winsFrom_pull {C : Type*} {a : A.Edge → C} {b : B.Edge → C}
    (color : ∀ e, b (i.edge e) = a e) {Ω : Set (ωSequence C)} {p : Player} {σ : B.Strategy p}
    {v : A.Vertex} (h : WinsFrom (condition b Ω) σ (i.vertex v)) :
    WinsFrom (condition a Ω) (i.pull σ) v := by
  intro π start cons
  have winner := h (i.play π) (congrArg i.vertex start) (i.consistent_play cons)
  have colors : (i.play π).edges.map b = π.edges.map a :=
    DFunLike.ext _ _ fun n => color (π.edges n)
  cases p <;> simpa only [WonBy, condition, Set.mem_ofPred_eq, colors] using winner

/-- Vertex-only dependence survives a change of names. -/
theorem positional_pull {p : Player} {σ : B.Strategy p} (h : IsPositional σ) :
    IsPositional (i.pull σ) := by
  intro j k a b same
  exact congrArg i.edge.symm (h (i.history j) (i.history k) _ _ (congrArg i.vertex same))

/-- Transport memory by feeding the old update the renamed edge; keep the carrier and
initial state. In particular there is no increase in the number of states. -/
def pullMemory {M : Type*} (μ : B.Memory M) : A.Memory M where
  initial := μ.initial
  tr m e := μ.tr m (i.edge e)

private theorem list_mapPath {x y : A.Vertex} (h : @Quiver.Path A.Vertex A.quiver x y) :
    edgeList (i.prefunctor.mapPath h) = (edgeList h).map i.edge := by
  induction h with
  | nil => rfl
  | cons k e ih =>
    simp only [Prefunctor.mapPath_cons, edgeList, ih, List.map_append, List.map_cons, List.map_nil]
    rfl

/-- Reading a history with the pulled-back memory gives the same state as reading its image
in `B`: the memory sees the same chronological word after renaming the alphabet. -/
theorem read_pullMemory {M : Type*} (μ : B.Memory M) (h : A.History) :
    (i.pullMemory μ).read h = μ.read (i.history h) := by
  change _ = μ.mtr μ.initial (edgeList (i.prefunctor.mapPath h.path))
  rw [list_mapPath]
  simp only [Memory.read, pullMemory, FLTS.mtr, List.foldl_map]

/-- Pulling back a strategy keeps any bound on its memory. -/
theorem usesAtMost_pull {p : Player} {σ : B.Strategy p} {m : ℕ} (h : UsesAtMost σ m) :
    UsesAtMost (i.pull σ) m := by
  obtain ⟨k, hk, μ, f, rfl⟩ := h
  let g : A.Policy p (Fin k) := fun v a s =>
    let e := f (i.vertex v) ((i.owner_eq v).trans a) s
    ⟨i.edge.symm e.val, i.vertex.injective <| by
      rw [← i.source_eq, Equiv.apply_symm_apply]
      exact e.property⟩
  refine ⟨k, hk, i.pullMemory μ, g, ?_⟩
  funext ρ a
  apply Subtype.ext
  change i.edge.symm (f _ _ ((i.pullMemory μ).read ρ)).val = _
  rw [i.read_pullMemory]
  rfl

variable {C : Type*} {a : A.Edge → C} {b : B.Edge → C} {Ω : Set (ωSequence C)}

/-- Transport a winning witness and a property of that same witness along an isomorphism that
preserves the coloring on every edge (`b (i.edge e) = a e`). The property must transfer too:
`stable` turns `Q` of a strategy on `B` into `P` of its pullback. -/
theorem winsWith_pull (color : ∀ e, b (i.edge e) = a e) {p : Player} {v : A.Vertex}
    {P : A.Strategy p → Prop} {Q : B.Strategy p → Prop} (stable : ∀ σ, Q σ → P (i.pull σ))
    (h : winsWith (condition b Ω) p Q (i.vertex v)) : winsWith (condition a Ω) p P v := by
  obtain ⟨σ, hs, hw⟩ := h
  exact ⟨i.pull σ, stable σ hs, i.winsFrom_pull color hw⟩

/-- Along an isomorphism that preserves the coloring on every edge (`b (i.edge e) = a e`),
corresponding starts belong to the same player's winning region. -/
theorem winningRegion_iff (color : ∀ e, b (i.edge e) = a e) (p : Player) (v : A.Vertex) :
    v ∈ winningRegion (condition a Ω) p ↔ i.vertex v ∈ winningRegion (condition b Ω) p := by
  constructor
  · rintro ⟨σ, h⟩
    have back (e : B.Edge) : a (i.symm.edge e) = b e := by
      simpa [symm] using (color (i.edge.symm e)).symm
    exact ⟨i.symm.pull σ, i.symm.winsFrom_pull back (by simpa [symm] using h)⟩
  · rintro ⟨σ, h⟩
    exact ⟨i.pull σ, i.winsFrom_pull color h⟩

end Iso

/-- Reindex a graph along arbitrary vertex and edge bijections. -/
def reindex (A : Arena) {V E : Type*} (v : A.Vertex ≃ V) (e : A.Edge ≃ E) : Arena where
  Vertex := V
  Edge := E
  source x := v (A.source (e.symm x))
  target x := v (A.target (e.symm x))
  owner x := A.owner (v.symm x)
  total x := by
    obtain ⟨a, ha⟩ := A.total (v.symm x)
    exact ⟨e a, by simp [ha]⟩

/-- The change of carrier in `reindex` is an isomorphism of owned multigraphs. -/
def reindexIso (A : Arena) {V E : Type*} (v : A.Vertex ≃ V) (e : A.Edge ≃ E) :
    Iso A (A.reindex v e) where
  vertex := v
  edge := e
  source_eq x := congrArg (fun z => v (A.source z)) (e.symm_apply_apply x)
  target_eq x := congrArg (fun z => v (A.target z)) (e.symm_apply_apply x)
  owner_eq x := congrArg A.owner (v.symm_apply_apply x)

private theorem exists_smallIso (A : Arena) [Finite A.Vertex] [Finite A.Edge] :
    ∃ (B : Arena.{0, 0}), Finite B.Vertex ∧ Finite B.Edge ∧ Nonempty (Iso A B) := by
  let _ := Fintype.ofFinite A.Vertex
  let _ := Fintype.ofFinite A.Edge
  let v := Fintype.equivFin A.Vertex
  let e := Fintype.equivFin A.Edge
  exact ⟨A.reindex v e, inferInstanceAs (Finite (Fin _)), inferInstanceAs (Finite (Fin _)),
    ⟨A.reindexIso v e⟩⟩

/-- Quantification over edge colorings of finite arenas. Both sets must be finite.
The quantifier uses small representatives. `OnFiniteGames.ofIso` and the objective-specific
`onArena` lemmas recover witnesses on the supplied finite arena in any two universes. -/
def OnFiniteGames {C : Type w} (Ω : Set (ωSequence C))
    (P : (G : Arena.{0, 0}) → Set G.Play → G.Vertex → Prop) : Prop :=
  ∀ (G : Arena.{0, 0}), Finite G.Vertex → Finite G.Edge →
    ∀ (c : G.Edge → C) (v : G.Vertex), P G (condition c Ω) v

/-- Determinacy at every start of every finite colored game. -/
def ObjectiveDetermined {C : Type w} (Ω : Set (ωSequence C)) : Prop :=
  OnFiniteGames Ω fun _ W v => v ∈ winningRegion W .even ∨ v ∈ winningRegion W .odd

/-- Conditional positionality on finite colored arenas: on every arena with finitely many vertices
and finitely many edges, for every coloring and every start that `p` wins, `p` also wins there
with a positional strategy. Use `.even` for Eve. -/
def PositionalFor {C : Type w} (p : Player) (Ω : Set (ωSequence C)) : Prop :=
  OnFiniteGames Ω fun _ W v => v ∈ winningRegion W p → winsWith W p IsPositional v

/-- Both conditional upgrades on finite colored arenas: on every arena with finitely many vertices
and finitely many edges and for every coloring, whoever wins at a start also wins there
positionally. This does not assert coverage by the winning regions. -/
def BiPositional {C : Type w} (Ω : Set (ωSequence C)) : Prop :=
  PositionalFor .even Ω ∧ PositionalFor .odd Ω

/-- On every arena with finitely many vertices and finitely many edges, for every coloring and at
every start, Eve wins positionally or Adam wins without restriction. -/
def PositionallyDetermined {C : Type w} (Ω : Set (ωSequence C)) : Prop :=
  OnFiniteGames Ω fun _ W v => winsWith W .even IsPositional v ∨ v ∈ winningRegion W .odd

/-- On every arena with finitely many vertices and finitely many edges, for every coloring and at
every start, one player wins positionally (Definition 1.7). Unlike `BiPositional`, this includes
determinacy. -/
def BiPositionallyDetermined {C : Type w} (Ω : Set (ωSequence C)) : Prop :=
  OnFiniteGames Ω fun _ W v => winsWith W .even IsPositional v ∨ winsWith W .odd IsPositional v

/-- On every arena with finitely many vertices and finitely many edges, for every coloring and at
every start, Eve wins with at most `m` memory states or Adam wins. Only Eve's witness is bounded
by `m`; Adam may use arbitrary history. -/
def DeterminedWithMemory {C : Type w} (Ω : Set (ωSequence C)) (m : ℕ) : Prop :=
  OnFiniteGames Ω fun _ W v => winsWith W .even (UsesAtMost · m) v ∨ v ∈ winningRegion W .odd

/-- Specialize a property of small finite games to a finite arena in any two universes.
The last argument transports that particular property along vertex and edge bijections;
arbitrary predicates on the names themselves need not be invariant. -/
theorem OnFiniteGames.ofIso {C : Type*} {Ω : Set (ωSequence C)}
    {P : (B : Arena.{0, 0}) → Set B.Play → B.Vertex → Prop} (h : OnFiniteGames Ω P)
    (A : Arena) [Finite A.Vertex] [Finite A.Edge] (c : A.Edge → C) (x : A.Vertex) {Q : Prop}
    (transfer : ∀ (B : Arena.{0, 0}) (i : Iso A B),
      P B (condition (c ∘ i.edge.symm) Ω) (i.vertex x) → Q) : Q := by
  obtain ⟨B, hv, he, ⟨i⟩⟩ := exists_smallIso A
  exact transfer B i (h B hv he _ _)

private theorem color_back {C : Type*} {B : Arena} (i : Iso A B) (c : A.Edge → C) (e : A.Edge) :
    (c ∘ i.edge.symm) (i.edge e) = c e := congrArg c (i.edge.symm_apply_apply e)

/-- Assuming `ObjectiveDetermined Ω`, the game on the supplied arena with finitely many vertices
and edges, colored by `c`, is determined at every start, whatever its carrier universes. -/
theorem ObjectiveDetermined.onArena {C : Type*} {Ω : Set (ωSequence C)} (h : ObjectiveDetermined Ω)
    (A : Arena) [Finite A.Vertex] [Finite A.Edge] (c : A.Edge → C) :
    Determined (condition c Ω) := by
  intro x
  apply OnFiniteGames.ofIso h A c x
  intro B i win
  exact win.imp ((i.winningRegion_iff (color_back i c) .even x).mpr)
    ((i.winningRegion_iff (color_back i c) .odd x).mpr)

/-- Assuming `PositionalFor p Ω`, if `p` wins from `x` on the supplied arena with finitely many
vertices and edges, colored by `c`, then `p` wins from `x` positionally. The witness is pulled
back from a numbered copy of the arena. -/
theorem PositionalFor.onArena {C : Type*} {Ω : Set (ωSequence C)} {p : Player}
    (h : PositionalFor p Ω)
    (A : Arena) [Finite A.Vertex] [Finite A.Edge] (c : A.Edge → C) (x : A.Vertex)
    (win : x ∈ winningRegion (condition c Ω) p) : winsWith (condition c Ω) p IsPositional x := by
  apply OnFiniteGames.ofIso h A c x
  intro B i upgrade
  exact i.winsWith_pull (color_back i c) (fun _ => i.positional_pull)
    (upgrade ((i.winningRegion_iff (color_back i c) p x).mp win))

/-- Assuming `BiPositional Ω`, whichever player wins from `x` on the supplied arena with finitely
many vertices and edges, colored by `c`, also wins from `x` positionally. -/
theorem BiPositional.onArena {C : Type*} {Ω : Set (ωSequence C)} (h : BiPositional Ω)
    (A : Arena) [Finite A.Vertex] [Finite A.Edge] (c : A.Edge → C) (x : A.Vertex) (p : Player) :
    x ∈ winningRegion (condition c Ω) p → winsWith (condition c Ω) p IsPositional x := by
  cases p with
  | even => exact h.1.onArena A c x
  | odd => exact h.2.onArena A c x

/-- Assuming `PositionallyDetermined Ω`, on the supplied arena with finitely many vertices and
edges, colored by `c`, Eve wins from `x` positionally or Adam wins from `x`. -/
theorem PositionallyDetermined.onArena {C : Type*} {Ω : Set (ωSequence C)}
    (h : PositionallyDetermined Ω) (A : Arena) [Finite A.Vertex] [Finite A.Edge]
    (c : A.Edge → C) (x : A.Vertex) : winsWith (condition c Ω) .even IsPositional x ∨
      x ∈ winningRegion (condition c Ω) .odd := by
  apply OnFiniteGames.ofIso h A c x
  intro B i win
  exact win.imp (i.winsWith_pull (color_back i c) (fun _ => i.positional_pull))
    ((i.winningRegion_iff (color_back i c) .odd x).mpr)

/-- Assuming `BiPositionallyDetermined Ω`, on the supplied arena with finitely many vertices and
edges, colored by `c`, one of the players wins from `x` positionally. -/
theorem BiPositionallyDetermined.onArena {C : Type*} {Ω : Set (ωSequence C)}
    (h : BiPositionallyDetermined Ω) (A : Arena) [Finite A.Vertex] [Finite A.Edge]
    (c : A.Edge → C) (x : A.Vertex) : winsWith (condition c Ω) .even IsPositional x ∨
      winsWith (condition c Ω) .odd IsPositional x := by
  apply OnFiniteGames.ofIso h A c x
  intro B i win
  exact win.imp (i.winsWith_pull (color_back i c) (fun _ => i.positional_pull))
    (i.winsWith_pull (color_back i c) (fun _ => i.positional_pull))

/-- Assuming `DeterminedWithMemory Ω m`, on the supplied arena with finitely many vertices and
edges, colored by `c`, Eve wins from `x` with at most `m` memory states or Adam wins from `x`
without restriction. -/
theorem DeterminedWithMemory.onArena {C : Type*} {Ω : Set (ωSequence C)} {m : ℕ}
    (h : DeterminedWithMemory Ω m) (A : Arena) [Finite A.Vertex] [Finite A.Edge]
    (c : A.Edge → C) (x : A.Vertex) : winsWith (condition c Ω) .even (UsesAtMost · m) x ∨
      x ∈ winningRegion (condition c Ω) .odd := by
  apply OnFiniteGames.ofIso h A c x
  intro B i win
  exact win.imp (i.winsWith_pull (color_back i c) (fun _ => i.usesAtMost_pull))
    ((i.winningRegion_iff (color_back i c) .odd x).mpr)

private theorem mem_of_winsWith {W : Set A.Play} {p : Player} {P : A.Strategy p → Prop}
    {v : A.Vertex} : winsWith W p P v → v ∈ winningRegion W p :=
  fun ⟨σ, _, hσ⟩ => ⟨σ, hσ⟩

/-- Positional determinacy adds coverage to Eve's conditional upgrade. -/
theorem positionallyDetermined_iff {C : Type w} (Ω : Set (ωSequence C)) :
    PositionallyDetermined Ω ↔ PositionalFor .even Ω ∧ ObjectiveDetermined Ω := by
  constructor
  · intro h
    constructor
    · intro G hV hE c v he
      rcases h G hV hE c v with hp | ho
      · exact hp
      · exact (Set.disjoint_left.mp (disjoint_winningRegion _) he ho).elim
    · intro G hV hE c v
      exact (h G hV hE c v).imp_left mem_of_winsWith
  · rintro ⟨hp, hd⟩ G hV hE c v
    exact (hd G hV hE c v).imp_left (hp G hV hE c v)

/-- Both conditional upgrades give the two-sided winner alternative only with coverage. -/
theorem biPositionallyDetermined_iff {C : Type w} (Ω : Set (ωSequence C)) :
    BiPositionallyDetermined Ω ↔ BiPositional Ω ∧ ObjectiveDetermined Ω := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro G hV hE c v he
      rcases h G hV hE c v with hp | ho
      · exact hp
      · exact (Set.disjoint_left.mp (disjoint_winningRegion _) he (mem_of_winsWith ho)).elim
    · intro G hV hE c v ho
      rcases h G hV hE c v with he | hp
      · exact (Set.disjoint_left.mp (disjoint_winningRegion _) (mem_of_winsWith he) ho).elim
      · exact hp
    · intro G hV hE c v
      exact (h G hV hE c v).imp mem_of_winsWith mem_of_winsWith
  · rintro ⟨⟨he, ho⟩, hd⟩ G hV hE c v
    exact (hd G hV hE c v).imp (he G hV hE c v) (ho G hV hE c v)

/-- Bounding Eve by one state is precisely the positional winner alternative. -/
theorem determinedWithMemory_one_iff {C : Type w} (Ω : Set (ωSequence C)) :
    DeterminedWithMemory Ω 1 ↔ PositionallyDetermined Ω := by
  simp only [DeterminedWithMemory, PositionallyDetermined, winsWith, usesAtMost_one_iff]

/-- Bounded-memory determinacy is coverage plus a pointwise bounded-memory upgrade for Eve. -/
theorem determinedWithMemory_iff {C : Type w} (Ω : Set (ωSequence C)) (m : ℕ) :
    DeterminedWithMemory Ω m ↔ ObjectiveDetermined Ω ∧ OnFiniteGames Ω
      (fun _ W v => v ∈ winningRegion W .even → winsWith W .even (UsesAtMost · m) v) := by
  constructor
  · intro h
    constructor
    · intro G hV hE c v
      exact (h G hV hE c v).imp_left mem_of_winsWith
    · intro G hV hE c v he
      rcases h G hV hE c v with hm | ho
      · exact hm
      · exact (Set.disjoint_left.mp (disjoint_winningRegion _) he ho).elim
  · rintro ⟨hd, hm⟩ G hV hE c v
    exact (hd G hV hE c v).imp_left (hm G hV hE c v)

/-- Universal quantification over consistent plays agrees with quantification over all
opposing strategies and the actual play obtained from that pair. -/
theorem winsFrom_even_iff {W : Set A.Play} {σ : A.Strategy .even} {v : A.Vertex} :
    WinsFrom W σ v ↔ ∀ τ, outcome σ τ v ∈ W := by
  constructor
  · exact fun h τ => h _ rfl (outcome_consistent σ τ v).1
  · intro h π hv hs
    subst v
    exact (outcome_unique hs (π.consistent_follow .odd)) ▸ h (π.follow .odd)

/-- Adam's corresponding outcome test uses the complementary condition. -/
theorem winsFrom_odd_iff {W : Set A.Play} {τ : A.Strategy .odd} {v : A.Vertex} :
    WinsFrom W τ v ↔ ∀ σ, outcome σ τ v ∉ W := by
  constructor
  · exact fun h σ => h _ rfl (outcome_consistent σ τ v).2
  · intro h π hv ht
    subst v
    exact (outcome_unique (π.consistent_follow .even) ht) ▸ h (π.follow .even)

/-- The interface of a colored qualitative game. The fields from `playFrom` to `oneState` refer
to the given arena, its legal histories and its actual condition; neither regions nor winners
are inputs. The fields `positional`, `biPositional`, `bounded` and `memoryOne` do not mention
the arena: they characterize the objective `Ω` across all arenas with finitely many vertices
and edges and all their colorings. -/
structure MemoryGameSemantics (A : Arena) {C : Type w} (c : A.Edge → C)
    (Ω : Set (ωSequence C)) where
  /-- Construct the unique compatible legal play. -/
  playFrom (σ : A.Strategy .even) (τ : A.Strategy .odd) (v : A.Vertex) :
    {π : A.Play // π.start = v ∧ Consistent σ π ∧ Consistent τ π ∧
      ∀ ρ, ρ.start = v → Consistent σ ρ → Consistent τ ρ → ρ = π}
  /-- Eve's winning strategies are exactly those that meet the objective against every reply. -/
  eveWins (σ : A.Strategy .even) (v : A.Vertex) : WinsFrom (condition c Ω) σ v ↔
    ∀ τ, (playFrom σ τ v).val.edges.map c ∈ Ω
  /-- Adam's winning strategies are exactly those that avoid the objective against every reply. -/
  adamWins (τ : A.Strategy .odd) (v : A.Vertex) : WinsFrom (condition c Ω) τ v ↔
    ∀ σ, (playFrom σ τ v).val.edges.map c ∉ Ω
  /-- Coverage for this particular arena and coloring, expressed using strategy pairs. -/
  coverage : Determined (condition c Ω) ↔ ∀ v,
    (∃ σ, ∀ τ, (playFrom σ τ v).val.edges.map c ∈ Ω) ∨
    (∃ τ, ∀ σ, (playFrom σ τ v).val.edges.map c ∉ Ω)
  /-- Observable history, with an exact specification independent of any memory carrier. -/
  trace (h : A.History) : {es : List A.Edge // es = edgeList h.path}
  /-- Opposite winning strategies cannot share a starting vertex. -/
  exclusive : Disjoint (winningRegion (condition c Ω) .even) (winningRegion (condition c Ω) .odd)
  /-- One-state certificates are exactly the strategies that forget the past. -/
  oneState {p : Player} (σ : A.Strategy p) : UsesAtMost σ 1 ↔ IsPositional σ
  /-- Eve's positional upgrade plus coverage. -/
  positional : PositionallyDetermined Ω ↔ PositionalFor .even Ω ∧ ObjectiveDetermined Ω
  /-- Two conditional upgrades still require coverage for determinacy. -/
  biPositional : BiPositionallyDetermined Ω ↔ BiPositional Ω ∧ ObjectiveDetermined Ω
  /-- For any bound, Adam still has the unrestricted alternative. -/
  bounded (m : ℕ) : DeterminedWithMemory Ω m ↔ ObjectiveDetermined Ω ∧ OnFiniteGames Ω
    (fun _ W v => v ∈ winningRegion W .even → winsWith W .even (UsesAtMost · m) v)
  /-- Specialize the asymmetric memory bound to one state. -/
  memoryOne : DeterminedWithMemory Ω 1 ↔ PositionallyDetermined Ω

/-- **Arenas, strategies and memory structures.** Interpret the colored multigraph as a
qualitative game, constructing the unique outcome of every strategy pair. A player's winning
region consists of the starts where some strategy wins on every consistent play. The
regions are disjoint. The trace reads *every* edge, in order, and executes arbitrary
memory policies via `MemoryGameSemantics.strategyOf`. One state is exactly dependence on
the last vertex. Across finite arenas, positionality upgrades a winner at its given start;
(bi-)positional determinacy additionally requires a winner everywhere. A bound of `m` states
in `DeterminedWithMemory` restricts only Eve. Its `onArena` lemma, like those for the positional
properties, returns witnesses on the actual finite arena, independently of its carrier universes.
No determinacy hypothesis is imposed here. -/
def memoryGameSemantics (A : Arena) {C : Type w} (c : A.Edge → C) (Ω : Set (ωSequence C)) :
    MemoryGameSemantics A c Ω where
  playFrom σ τ v := ⟨outcome σ τ v, rfl, (outcome_consistent σ τ v).1,
    (outcome_consistent σ τ v).2, fun _ hv hs ht => hv ▸ outcome_unique hs ht⟩
  eveWins _ _ := winsFrom_even_iff
  adamWins _ _ := winsFrom_odd_iff
  coverage := by
    simp only [Determined, winningRegion, Set.mem_ofPred_eq, winsFrom_even_iff, winsFrom_odd_iff]
    rfl
  trace h := ⟨edgeList h.path, rfl⟩
  exclusive := disjoint_winningRegion _
  oneState := usesAtMost_one_iff
  positional := positionallyDetermined_iff Ω
  biPositional := biPositionallyDetermined_iff Ω
  bounded := determinedWithMemory_iff Ω
  memoryOne := determinedWithMemory_one_iff Ω

namespace MemoryGameSemantics

variable {C : Type w} {c : A.Edge → C} {Ω : Set (ωSequence C)}

/-- Read the certified trace and supply the resulting state to the local policy. -/
def strategyOf (S : MemoryGameSemantics A c Ω) {M : Type*} (μ : A.Memory M) {p : Player}
    (f : A.Policy p M) : A.Strategy p := fun h owns =>
  f h.last owns (μ.mtr μ.initial (S.trace h).val)

/-- Execution through the game interface implements the chronological memory strategy. -/
theorem strategyOf_eq (S : MemoryGameSemantics A c Ω) {M : Type*} (μ : A.Memory M) {p : Player}
    (f : A.Policy p M) : S.strategyOf μ f = μ.strategy f := by
  funext h owns
  simp only [strategyOf, (S.trace h).property, Memory.strategy, Memory.read]

end MemoryGameSemantics

end Arena
end Cslib.Games
