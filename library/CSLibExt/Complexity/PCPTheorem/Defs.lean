/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import MathlibExt.Combinatorics.RotationMap

/-!
# Shared definitions for Dinur's proof of the PCP theorem

Shared finite-graph and constraint-satisfaction data structures connecting the expander family,
preprocessing, graph powering, alphabet reduction, and polynomial-time verification layers:

* `ExpanderFamily`: a constant-degree rotation-map expander family with concrete `ℕ`-indexed
  rotation maps and spectral parameter at most `2 / 5` on vertex counts `base ^ (level + 1)`.
* `Edge16` and `RawCSP16`: concrete binary constraint satisfaction instances over the 16-letter
  alphabet `Fin 16`, with well-formedness and rational unsatisfiability fraction `unsatFrac`.
* `PoweredEdge` and `PoweredCSP`: compact `t`-conjunction constraints over local-view assignments
  `Fin B → Fin 16`, serving as the exact interface between graph powering and Hadamard alphabet
  reduction.

## References

* [I. Dinur, *The PCP theorem by gap amplification* (Definition 2.1; Lemma 2.2;
  §3.2)][dinur2005pcp]: constraint graphs and their unsat value, an explicit constant-degree
  expander family, and the powered graph.
-/

@[expose] public section

namespace Cslib.Complexity.PCPTheorem

open MathlibExt.Combinatorics

/-- **Explicit constant-degree expander family.** A family of regular rotation-map expanders
indexed by a level `level : ℕ`, with vertex count `base ^ (level + 1)`, fixed degree `deg ≥ 1`,
a concrete `ℕ`-indexed rotation map `rot level v port` agreeing with the typed `RotationMap` on
`Fin (size level) × Fin deg`, and spectral expansion parameter at most `2 / 5`. -/
structure ExpanderFamily where
  /-- Base size factor; level `level` has `base ^ (level + 1)` vertices. -/
  base : ℕ
  /-- `base ≥ 2` so vertex counts grow exponentially. -/
  base_ge_two : 2 ≤ base
  /-- Constant regular degree of every graph in the family. -/
  deg : ℕ
  /-- Positive degree. -/
  deg_pos : 0 < deg
  /-- Concrete `ℕ`-indexed rotation map at each level. -/
  rot : ℕ → ℕ → ℕ → ℕ × ℕ
  /-- Range preservation of the concrete rotation map. -/
  rot_lt : ∀ level v p, v < base ^ (level + 1) → p < deg →
    (rot level v p).1 < base ^ (level + 1) ∧ (rot level v p).2 < deg
  /-- Involution property of the concrete rotation map. -/
  rot_inv : ∀ level v p, v < base ^ (level + 1) → p < deg →
    rot level (rot level v p).1 (rot level v p).2 = (v, p)
  /-- Typed rotation map at each level. -/
  graph : ∀ level, RotationMap (Fin (base ^ (level + 1))) (Fin deg)
  /-- Agreement between the concrete and typed rotation maps. -/
  graph_rot_eq : ∀ level (v : Fin (base ^ (level + 1))) (p : Fin deg),
    ((graph level).rot (v, p)).1.val = (rot level v.val p.val).1 ∧
    ((graph level).rot (v, p)).2.val = (rot level v.val p.val).2
  /-- Every graph in the family has spectral parameter at most `2 / 5`. -/
  isExpander : ∀ level, (graph level).IsNDLambdaGraph (2 / 5)

/-- **Vertex count at a level of an expander family.** -/
abbrev ExpanderFamily.size (E : ExpanderFamily) (level : ℕ) : ℕ :=
  E.base ^ (level + 1)

/-- **A binary constraint over the 16-letter alphabet `Fin 16`.** It names two variable indices
`u`, `v` and a Boolean predicate `pred` on `Fin 16 × Fin 16`. -/
structure Edge16 where
  /-- First endpoint variable index. -/
  u : ℕ
  /-- Second endpoint variable index. -/
  v : ℕ
  /-- Constraint acceptance predicate on label pairs. -/
  pred : Fin 16 → Fin 16 → Bool

/-- **A binary CSP instance over `Fin 16`.** -/
structure RawCSP16 where
  /-- Number of variables, indexed `0, …, numVars - 1`. -/
  numVars : ℕ
  /-- List of binary constraints (multiedges allowed). -/
  edges : List Edge16

/-- **Well-formedness of a `RawCSP16` instance.** Every constraint endpoint lies below `numVars`. -/
def RawCSP16.WellFormed (G : RawCSP16) : Prop :=
  ∀ e ∈ G.edges, e.u < G.numVars ∧ e.v < G.numVars

/-- **Whether an assignment `σ : ℕ → Fin 16` satisfies a `Fin 16` edge constraint.** -/
def Edge16.sat (σ : ℕ → Fin 16) (e : Edge16) : Bool :=
  e.pred (σ e.u) (σ e.v)

/-- **Number of edges of `G` violated by assignment `σ`.** -/
def RawCSP16.unsatCount (G : RawCSP16) (σ : ℕ → Fin 16) : ℕ :=
  (G.edges.filter fun e => !e.sat σ).length

/-- **Fraction of edges of `G` violated by assignment `σ`.** Defined as `0` when `G.edges` is
empty. -/
def RawCSP16.unsatFracOf (G : RawCSP16) (σ : ℕ → Fin 16) : ℚ :=
  if G.edges.isEmpty then 0
  else (G.unsatCount σ : ℚ) / (G.edges.length : ℚ)

/-- **Satisfiability of a `RawCSP16` instance.** -/
def RawCSP16.Satisfiable (G : RawCSP16) : Prop :=
  ∃ σ : ℕ → Fin 16, G.unsatCount σ = 0

/-- **Unsatisfiability lower bound on a `RawCSP16` instance.** Every assignment violates at least
a `δ` fraction of the edges. -/
def RawCSP16.UnsatAtLeast (G : RawCSP16) (δ : ℚ) : Prop :=
  ∀ σ : ℕ → Fin 16, δ ≤ G.unsatFracOf σ

/-- **One atomic check inside a powered constraint edge.** Given local views
`A, B : Fin B → Fin 16`, it checks `pred (A posU) (B posV)`. -/
structure LocalCheck (B : ℕ) where
  /-- Index into the first endpoint's local view. -/
  posU : Fin B
  /-- Index into the second endpoint's local view. -/
  posV : Fin B
  /-- Underlying `Fin 16` binary predicate. -/
  pred : Fin 16 → Fin 16 → Bool

/-- **A powered constraint edge.** It links two vertices `u`, `v` carrying local-view labels in
`Fin B → Fin 16` and demands that all `t` atomic checks hold simultaneously. -/
structure PoweredEdge (B t : ℕ) where
  /-- First endpoint vertex index. -/
  u : ℕ
  /-- Second endpoint vertex index. -/
  v : ℕ
  /-- The `t` atomic checks that must all pass. -/
  checks : Fin t → LocalCheck B

/-- **Whether a powered assignment `A : ℕ → Fin B → Fin 16` satisfies a `PoweredEdge`.** -/
def PoweredEdge.sat {B t : ℕ} (A : ℕ → Fin B → Fin 16) (e : PoweredEdge B t) : Bool :=
  (List.finRange t).all fun i =>
    let c := e.checks i
    c.pred (A e.u c.posU) (A e.v c.posV)

/-- **A powered CSP instance.** Variables carry local-view labels in `Fin B → Fin 16` and each
edge is a conjunction of `t` binary `Fin 16` checks. -/
structure PoweredCSP (B t : ℕ) where
  /-- Number of variables. -/
  numVars : ℕ
  /-- List of powered edges. -/
  edges : List (PoweredEdge B t)

/-- **Well-formedness of a `PoweredCSP` instance.** -/
def PoweredCSP.WellFormed {B t : ℕ} (P : PoweredCSP B t) : Prop :=
  ∀ e ∈ P.edges, e.u < P.numVars ∧ e.v < P.numVars

/-- **Number of powered edges violated by assignment `A`.** -/
def PoweredCSP.unsatCount {B t : ℕ} (P : PoweredCSP B t) (A : ℕ → Fin B → Fin 16) : ℕ :=
  (P.edges.filter fun e => !e.sat A).length

/-- **Fraction of powered edges violated by assignment `A`.** -/
def PoweredCSP.unsatFracOf {B t : ℕ} (P : PoweredCSP B t) (A : ℕ → Fin B → Fin 16) : ℚ :=
  if P.edges.isEmpty then 0
  else (P.unsatCount A : ℚ) / (P.edges.length : ℚ)

/-- **Satisfiability of a `PoweredCSP` instance.** -/
def PoweredCSP.Satisfiable {B t : ℕ} (P : PoweredCSP B t) : Prop :=
  ∃ A : ℕ → Fin B → Fin 16, P.unsatCount A = 0

/-- **Unsatisfiability lower bound on a `PoweredCSP` instance.** -/
def PoweredCSP.UnsatAtLeast {B t : ℕ} (P : PoweredCSP B t) (δ : ℚ) : Prop :=
  ∀ A : ℕ → Fin B → Fin 16, δ ≤ P.unsatFracOf A

/-- **Length of a `flatMap` whose fibers all have constant length `c`.** -/
theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, hc a List.mem_cons_self,
        ih (fun x hx => hc x (List.mem_cons_of_mem a hx)), List.length_cons, Nat.add_mul,
        Nat.one_mul, Nat.add_comm]

end Cslib.Complexity.PCPTheorem
