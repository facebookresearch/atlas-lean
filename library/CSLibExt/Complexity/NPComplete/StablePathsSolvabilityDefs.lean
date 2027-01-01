/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.GameTheory.StablePaths

/-!
# STABLE PATHS PROBLEM SOLVABILITY: definitions

The definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.StablePathsSolvabilityWanted` use.

INSTANCE: a stable paths problem, that is a finite simple graph with a destination, a set of
permitted simple paths to the destination at each other vertex, and positive ranks on them in
which permitted paths through different next hops never tie. QUESTION: is the instance
solvable, that is, does it have a stable path assignment?

The model is `MathlibExt.GameTheory.StablePaths.Instance`, and stability is
`MathlibExt.GameTheory.StablePaths.Instance.IsStable`. An encoded instance lists the number of
vertices `n` (vertices `Fin n`), the destination `d`, the edges, and each permitted path at a
nondestination vertex as its vertex list (from that vertex to `d`) with its rank. The trivial
path at the destination is always permitted and is not listed. `toInstance` reads a well-formed
encoded instance as an `Instance` on `Cslib.Complexity.Karp.edgeGraph`: the permitted walks at
`u ≠ d` are the simple walks whose vertex lists are listed, with the listed ranks.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source: T. G. Griffin, F. B. Shepherd and G. Wilfong, "The stable paths problem and interdomain
routing", IEEE/ACM Transactions on Networking 10(2) (2002), 232–243, Section V.A, Theorem V.1.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StablePathsSolvability

open SimpleGraph MathlibExt.GameTheory.StablePaths

/-- An instance: vertex count `n` (vertices `Fin n`), destination `d`, edge list, and the list
of permitted paths at nondestination vertices, each given by its vertex list from its first
vertex to `d` together with its rank. -/
abbrev StablePathsInstance := ℕ × ℕ × List (ℕ × ℕ) × List (List ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : StablePathsInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.2.1

/-- The edge list describes a simple graph on `Fin n`: no duplicate edges in either
orientation, no self-loops, endpoints in range. -/
def EdgesWellFormed (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

/-- The listed vertex list `e.1` is a simple path of the graph (no repeated vertex, vertices in
range, each pair of consecutive vertices joined by a listed edge in one of its orientations)
that ends at the destination and does not start there, and its rank `e.2` is positive. -/
def PathWellFormed (i : StablePathsInstance) (e : List ℕ × ℕ) : Prop :=
  e.1.Nodup ∧ (∀ v ∈ e.1, v < i.1) ∧
    (∀ ab ∈ e.1.zip e.1.tail, ab ∈ i.2.2.1 ∨ ab.swap ∈ i.2.2.1) ∧
    e.1.getLast? = some i.2.1 ∧ e.1.head? ≠ some i.2.1 ∧ 0 < e.2

/-- Two listed paths with the same first vertex and different second vertices (next hops) have
different ranks. -/
def NextHopRanksDistinct (i : StablePathsInstance) : Prop :=
  ∀ e ∈ i.2.2.2, ∀ e' ∈ i.2.2.2, e.1.head? = e'.1.head? → e.1[1]? ≠ e'.1[1]? → e.2 ≠ e'.2

/-- Well-formedness of an instance: the destination is a vertex (`d < n`), the edge list is
well formed (`EdgesWellFormed`), every listed path is well formed (`PathWellFormed`), no vertex
list is listed twice, and paths through different next hops have different ranks
(`NextHopRanksDistinct`). -/
def WellFormed (i : StablePathsInstance) : Prop :=
  i.2.1 < i.1 ∧ EdgesWellFormed i.1 i.2.2.1 ∧ (∀ e ∈ i.2.2.2, PathWellFormed i e) ∧
    (i.2.2.2.map Prod.fst).Nodup ∧ NextHopRanksDistinct i

instance instDecidableEdgesWellFormed (n : ℕ) (es : List (ℕ × ℕ)) :
    Decidable (EdgesWellFormed n es) := by
  dsimp only [EdgesWellFormed]; infer_instance

instance instDecidablePredPathWellFormed (i : StablePathsInstance) :
    DecidablePred (PathWellFormed i) := fun _ ↦ by
  dsimp only [PathWellFormed]; infer_instance

instance instDecidableNextHopRanksDistinct (i : StablePathsInstance) :
    Decidable (NextHopRanksDistinct i) := by
  dsimp only [NextHopRanksDistinct]; infer_instance

instance instDecidablePredWellFormed : DecidablePred WellFormed := fun _ ↦ by
  dsimp only [WellFormed]; infer_instance

/-- The destination of a well-formed instance, as a vertex of `Graph i`. -/
def dest (i : StablePathsInstance) (h : WellFormed i) : Fin i.1 := ⟨i.2.1, h.1⟩

/-- The vertex list `l` is listed as a permitted path, with some rank. -/
def Listed (i : StablePathsInstance) (l : List ℕ) : Prop :=
  ∃ r, (l, r) ∈ i.2.2.2

/-- The permitted walks at `u`: the simple walks from `u` to the destination that are trivial
(`u = d`) or whose vertex lists are listed. -/
def permittedSet (i : StablePathsInstance) (h : WellFormed i) (u : Fin i.1) :
    Set ((Graph i).Walk u (dest i h)) :=
  {p | p.IsPath ∧ (u = dest i h ∨ Listed i (p.support.map Fin.val))}

open Classical in
/-- The rank listed with the vertex list `l` (unique on well-formed instances), or `0` if `l`
is not listed. -/
noncomputable def listedRank (i : StablePathsInstance) (l : List ℕ) : ℕ :=
  if hl : Listed i l then Classical.choose hl else 0

/-- The rank of a permitted walk: `0` at the destination, and its listed rank elsewhere. -/
noncomputable def rankFn (i : StablePathsInstance) (h : WellFormed i) {u : Fin i.1}
    (p : {p // p ∈ permittedSet i h u}) : ℕ :=
  if u = dest i h then 0 else listedRank i (p.1.support.map Fin.val)

private theorem listedRank_mem {i : StablePathsInstance} {l : List ℕ} (hl : Listed i l) :
    (l, listedRank i l) ∈ i.2.2.2 := by
  classical
  unfold listedRank
  simp only [hl, ↓reduceDIte]
  exact Classical.choose_spec hl

private theorem support_map_val_head_snd {n : ℕ} {G : SimpleGraph (Fin n)} {u d : Fin n}
    (p : G.Walk u d) (hu : u ≠ d) :
    (p.support.map Fin.val).head? = some u.val ∧
      (p.support.map Fin.val)[1]? = some p.snd.val := by
  cases p with
  | nil => exact absurd rfl hu
  | cons h q =>
    cases q with
    | nil => simp [Walk.snd, Walk.getVert]
    | cons h' q' => simp [Walk.snd, Walk.getVert]

/-- A well-formed encoded instance read as a stable paths problem on `Graph i` with destination
`dest i h`. -/
noncomputable def toInstance (i : StablePathsInstance) (h : WellFormed i) :
    Instance (Graph i) (dest i h) where
  permitted := permittedSet i h
  isPath_of_mem hp := hp.1
  nil_mem := ⟨Walk.IsPath.nil, Or.inl rfl⟩
  rank := rankFn i h
  rank_pos := by
    intro u p hu
    have hl : Listed i (p.1.support.map Fin.val) := p.2.2.resolve_left hu
    simp only [rankFn, hu, ↓reduceIte]
    exact ((h.2.2.1 _ (listedRank_mem hl)).2.2.2.2.2)
  rank_nil := by simp [rankFn]
  rank_ne_of_snd_ne := by
    intro u p q hu hpq
    have hlp : Listed i (p.1.support.map Fin.val) := p.2.2.resolve_left hu
    have hlq : Listed i (q.1.support.map Fin.val) := q.2.2.resolve_left hu
    simp only [rankFn, hu, ↓reduceIte]
    obtain ⟨hp1, hp2⟩ := support_map_val_head_snd p.1 hu
    obtain ⟨hq1, hq2⟩ := support_map_val_head_snd q.1 hu
    refine h.2.2.2.2 _ (listedRank_mem hlp) _ (listedRank_mem hlq) ?_ ?_
    · dsimp only
      rw [hp1, hq1]
    · dsimp only
      rw [hp2, hq2]
      intro heq
      exact hpq (Fin.ext (Option.some.inj heq))

/-- The instance is well formed and its stable paths problem is solvable: some path assignment
is stable. -/
def StablePathsSolvable (i : StablePathsInstance) : Prop :=
  ∃ h : WellFormed i, ∃ π : (u : Fin i.1) → Option {p // p ∈ (toInstance i h).permitted u},
    (toInstance i h).IsStable π

open Classical in
/-- STABLE PATHS PROBLEM SOLVABILITY as a decision problem over bitstrings. -/
noncomputable def stablePathsSolvableDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := StablePathsInstance) x with
  | some i => decide (StablePathsSolvable i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.StablePathsSolvability
