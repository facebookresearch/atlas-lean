/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.DynamicCellProbe
public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Dynamic graph problems

The logical state of a mixed prefix is `CellProbe.logicalState`. Online answers and costs
depend on the prefix and the current operation. The cost model counts word-RAM steps
separately for preprocessing, updates and queries.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DynamicGraph

open Cslib.Computability.Machines.WordRAM MeasureTheory
open CellProbe (logicalState)
open scoped NNReal

/-- An update adds or removes an edge, a switched vertex or another graph element. -/
inductive Change
  | add
  | remove

/-- **Dynamic graph problems.** A state in `G` specifies a graph with finite vertex and edge
types and may carry additional data such as a set of active vertices. The problem specifies
the initial states, the changes made by updates in `U`, and the answer in `A` to each
query in `Q` on the current state. Each update inserts or removes its target in the
maintained set, allowing an insertion or removal to leave the set unchanged.

Source: M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and
strengthening hardness for dynamic problems via the online matrix-vector multiplication
conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773,
<https://arxiv.org/abs/1511.06773>, Section 1: dynamic problems with preprocessing, update and
query time, amortized versus worst-case bounds, the definition of subgraph connectivity (after
Frigioni and Italiano), and the summary table with $p(m, n)$, $u(m, n)$ and $q(m, n)$.
(not read; unverified) -/
structure Problem (G U Q A : Type) where
  /-- Admissible initial graphs and their initial data. -/
  inputs : Set G
  /-- Vertex type of a graph state. -/
  Vertex : G → Type
  /-- Edge type of a graph state. -/
  Edge : G → Type
  /-- The incident vertices of each edge. -/
  endpoints : ∀ g, Edge g → Sym2 (Vertex g)
  /-- Both size parameters count finite sets. -/
  finite : ∀ g, Finite (Vertex g) ∧ Finite (Edge g)
  /-- Effect of an update. -/
  update : G → U → G
  /-- Direction of each allowed update. -/
  change : U → Change
  /-- Elements maintained by updates, for instance edges or active vertices. -/
  Element : Type
  /-- Elements present in the current state. -/
  elements : G → Set Element
  /-- Element named by an update. -/
  target : U → Element
  /-- The declared direction must agree with the update's effect. -/
  effect : ∀ g u, elements (update g u) = match change u with
    | .add => insert (target u) (elements g)
    | .remove => elements g \ {target u}
  /-- Required answer in the current state. -/
  answer : G → Q → A

variable {G U Q A R : Type} (D : Problem G U Q A)

/-- The possible update regimes, including the two forms of partial dynamics. -/
inductive Mode
  | fullyDynamic
  | partiallyDynamic
  | incremental
  | decremental

/-- A fully dynamic problem allows both additions and removals. A partially dynamic
problem is incremental (only additions) or decremental (only removals).

Source: M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and
strengthening hardness for dynamic problems via the online matrix-vector multiplication
conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773,
<https://arxiv.org/abs/1511.06773>, Section 1: dynamic problems with preprocessing, update and
query time, amortized versus worst-case bounds, the definition of subgraph connectivity (after
Frigioni and Italiano), and the summary table with $p(m, n)$, $u(m, n)$ and $q(m, n)$.
(not read; unverified) -/
def Problem.HasMode : Mode → Prop
  | .fullyDynamic => Function.Surjective D.change
  | .partiallyDynamic => (∀ u, D.change u = .add) ∨ (∀ u, D.change u = .remove)
  | .incremental => ∀ u, D.change u = .add
  | .decremental => ∀ u, D.change u = .remove

/-- Partial dynamics is precisely the absence of full dynamics. -/
theorem Problem.partiallyDynamic_iff :
    D.HasMode .partiallyDynamic ↔ ¬ D.HasMode .fullyDynamic := by
  simp only [HasMode, Function.Surjective]
  constructor
  · rintro (h | h) both
    · obtain ⟨u, hu⟩ := both .remove
      cases (h u).symm.trans hu
    · obtain ⟨u, hu⟩ := both .add
      cases (h u).symm.trans hu
  · intro h
    by_cases ha : ∃ u, D.change u = .add
    · left
      intro u
      cases e : D.change u with
      | add => rfl
      | remove =>
        apply False.elim
        apply h
        rintro (_ | _)
        · exact ha
        · exact ⟨u, e⟩
    · right
      intro u
      cases e : D.change u with
      | add => exact (ha ⟨u, e⟩).elim
      | remove => rfl

/-- Appending a query preserves the graph in `CellProbe.logicalState`, by
`List.foldl_append`. -/
theorem Problem.state_query (g : G) (l : List (U ⊕ Q)) (q : Q) :
    logicalState g D.update (l ++ [.inr q]) = logicalState g D.update l := by
  simp [logicalState]

/-- Appending an update applies it to the graph after the entire prefix, by
`List.foldl_append` for `CellProbe.logicalState`. -/
theorem Problem.state_update (g : G) (l : List (U ⊕ Q)) (u : U) :
    logicalState g D.update (l ++ [.inl u]) = D.update (logicalState g D.update l) u := by
  simp [logicalState]

/-- A fixed word-RAM interface for an online algorithm. Setup reads the length of the
graph code, the graph code and the seed words. The same service program handles every
operation. The codes for graphs, operations and answers are injective and independent
of the history. -/
structure RAMInterface (G U Q A R : Type) where
  /-- Program for preprocessing. -/
  setup : List Instruction
  /-- Program invoked on each operation. -/
  serve : List Instruction
  /-- Word width as a function of the setup input length. -/
  width : ℕ → ℕ
  /-- Number of memory cells at that length. -/
  space : ℕ → ℕ
  /-- Encoding of the initial graph and its data. -/
  graph : G ↪ List ℕ
  /-- Random choices supplied at setup, independently of the graph. -/
  seed : R → List ℕ
  /-- Input words for just the next operation. -/
  operation : (U ⊕ Q) ↪ List ℕ
  /-- Output words for a query answer. -/
  answer : A ↪ List ℕ

/-- Start the next call at instruction zero. Clear the return register, supply the
input length in register one and overwrite the initial memory segment with the input.
All remaining registers and memory cells persist. -/
def RAMInterface.startCall {w S : ℕ} (s : State w S) (xs : List ℕ) : State w S where
  pc := 0
  reg i := if i = 0 then 0 else if i = 1 then BitVec.ofNat w xs.length else s.reg i
  mem i := if h : i.val < xs.length then BitVec.ofNat w xs[i.val] else s.mem i

/-- Online behavior and charges. A seed in `R` fixes the random choices. After preprocessing,
each charge and answer sees the initial graph, earlier operations and the current operation.
A deterministic algorithm can use `Unit` for its seed. The timing predicates require
`Problem.Realized` for the reported step counts and answers.

Source: M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and
strengthening hardness for dynamic problems via the online matrix-vector multiplication
conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773,
<https://arxiv.org/abs/1511.06773>, Section 1: dynamic problems with preprocessing, update and
query time, amortized versus worst-case bounds, the definition of subgraph connectivity (after
Frigioni and Italiano), and the summary table with $p(m, n)$, $u(m, n)$ and $q(m, n)$.
(not read; unverified) -/
structure Algorithm (G U Q A R : Type) where
  /-- At least one seed is possible, so universal cost bounds have an execution to test. -/
  seeds : Nonempty R
  /-- Initial preprocessing cost. -/
  preprocess : R → G → ℕ
  /-- Charge for the current operation after the given prefix. -/
  cost : R → G → List (U ⊕ Q) → (U ⊕ Q) → ℕ
  /-- Answer to the current query after the given prefix. -/
  output : R → G → List (U ⊕ Q) → Q → A

variable (B : Algorithm G U Q A R)

/-- The fixed programs realize all reported times and answers. Setup runs on the graph
and seed. Each call runs from the preceding state with just its operation supplied.
The first memory cells of a query's final state must contain the answer code, and
register zero must report its length plus one. Zero means no answer has been returned.
All input words and operation lengths must fit the machine. -/
def Problem.Realized (I : RAMInterface G U Q A R) : Prop :=
  ∀ g ∈ D.inputs, ∀ r,
    let xs := (I.graph g).length :: (I.graph g ++ I.seed r)
    let w := I.width xs.length
    let S := I.space xs.length
    (∀ x ∈ xs, x < 2 ^ w) ∧
    ∃ state : List (U ⊕ Q) → State w S,
      RunsIn I.setup I.width I.space (n := xs.length) (fun i ↦ BitVec.ofNat w (xs.get i))
        (B.preprocess r g) (state []) ∧
      (∀ l op,
        let args := I.operation op
        args.length ≤ S ∧ args.length < 2 ^ w ∧ (∀ x ∈ args, x < 2 ^ w) ∧
          runExact I.serve (B.cost r g l op) (RAMInterface.startCall (state l) args) =
            some (state (l ++ [op]))) ∧
      ∀ l q,
        let out := state (l ++ [.inr q])
        let code := I.answer (B.output r g l q)
        (out.reg 0).toNat = code.length + 1 ∧
          (List.ofFn fun i ↦ (out.mem i).toNat).take code.length = code

/-- Every online answer agrees with the prescribed answer after the preceding updates.

Source: M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and
strengthening hardness for dynamic problems via the online matrix-vector multiplication
conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773,
<https://arxiv.org/abs/1511.06773>, Section 1: dynamic problems with preprocessing, update and
query time, amortized versus worst-case bounds, the definition of subgraph connectivity (after
Frigioni and Italiano), and the summary table with $p(m, n)$, $u(m, n)$ and $q(m, n)$.
(not read; unverified) -/
def Problem.Correct : Prop :=
  ∀ g ∈ D.inputs, ∀ r l q, B.output r g l q = D.answer (logicalState g D.update l) q

/-- For each input, mixed prefix and next query, the event of a correct answer is
measurable and has probability at least two thirds over the seed.

Source: M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and
strengthening hardness for dynamic problems via the online matrix-vector multiplication
conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773,
<https://arxiv.org/abs/1511.06773>, Section 1: dynamic problems with preprocessing, update and
query time, amortized versus worst-case bounds, the definition of subgraph connectivity (after
Frigioni and Italiano), and the summary table with $p(m, n)$, $u(m, n)$ and $q(m, n)$.
(not read; unverified) -/
def Problem.RandomizedCorrect [MeasurableSpace R] (μ : ProbabilityMeasure R) : Prop :=
  ∀ g ∈ D.inputs, ∀ l q,
    let success := {r | B.output r g l q = D.answer (logicalState g D.update l) q}
    MeasurableSet success ∧ 2 / 3 ≤ μ success

/-- Preprocessing, update and query bounds at given initial edge and vertex counts.

Source: M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and
strengthening hardness for dynamic problems via the online matrix-vector multiplication
conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773,
<https://arxiv.org/abs/1511.06773>, Section 1: dynamic problems with preprocessing, update and
query time, amortized versus worst-case bounds, the definition of subgraph connectivity (after
Frigioni and Italiano), and the summary table with $p(m, n)$, $u(m, n)$ and $q(m, n)$.
(not read; unverified) -/
structure Budget where
  /-- Preprocessing time. -/
  preprocessing : ℝ≥0
  /-- Update time. -/
  update : ℝ≥0
  /-- Query time. -/
  query : ℝ≥0

/-- The given RAM interface realizes the algorithm. Preprocessing and every single
operation meet their worst-case bounds for every seed.
The arguments of `bounds` are the initial numbers of edges and vertices, in that order.

Source: M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and
strengthening hardness for dynamic problems via the online matrix-vector multiplication
conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773,
<https://arxiv.org/abs/1511.06773>, Section 1: dynamic problems with preprocessing, update and
query time, amortized versus worst-case bounds, the definition of subgraph connectivity (after
Frigioni and Italiano), and the summary table with $p(m, n)$, $u(m, n)$ and $q(m, n)$.
(not read; unverified) -/
def Problem.WorstCase (I : RAMInterface G U Q A R) (bounds : ℕ → ℕ → Budget) : Prop :=
  D.Realized B I ∧ ∀ g ∈ D.inputs, ∀ r,
    let b := bounds (Nat.card (D.Edge g)) (Nat.card (D.Vertex g))
    B.preprocess r g ≤ b.preprocessing ∧
      ∀ l, (∀ u, B.cost r g l (.inl u) ≤ b.update) ∧
        ∀ q, B.cost r g l (.inr q) ≤ b.query

/-- Sum the charges for selected operations in a mixed prefix. The cost at position `i`
uses the entire history strictly before `i`, including operations of the other kind. -/
def Algorithm.total (r : R) (g : G) (l : List (U ⊕ Q)) (select : U ⊕ Q → Bool) : ℕ :=
  ∑ i : Fin l.length, if select (l.get i) then
    B.cost r g (l.take i.val) (l.get i) else 0

/-- The given RAM interface realizes the algorithm, and preprocessing meets its bound
for every seed. On each mixed prefix, updates and queries separately cost at most their
count times their respective bound. Both bounds use the initial edge and vertex counts.

Source: M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and
strengthening hardness for dynamic problems via the online matrix-vector multiplication
conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773,
<https://arxiv.org/abs/1511.06773>, Section 1: dynamic problems with preprocessing, update and
query time, amortized versus worst-case bounds, the definition of subgraph connectivity (after
Frigioni and Italiano), and the summary table with $p(m, n)$, $u(m, n)$ and $q(m, n)$.
(not read; unverified) -/
def Problem.Amortized (I : RAMInterface G U Q A R) (bounds : ℕ → ℕ → Budget) : Prop :=
  D.Realized B I ∧ ∀ g ∈ D.inputs, ∀ r,
    let b := bounds (Nat.card (D.Edge g)) (Nat.card (D.Vertex g))
    B.preprocess r g ≤ b.preprocessing ∧ ∀ l,
      B.total r g l Sum.isLeft ≤ (l.countP Sum.isLeft : ℝ≥0) * b.update ∧
      B.total r g l Sum.isRight ≤ (l.countP Sum.isRight : ℝ≥0) * b.query

variable {V : Type} [Finite V] (H : SimpleGraph V)

/-- **Subgraph connectivity.** The graph is fixed. Updates switch one vertex on or off,
and a query asks whether both endpoints are active and connected in the induced graph.

Source: M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and
strengthening hardness for dynamic problems via the online matrix-vector multiplication
conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773,
<https://arxiv.org/abs/1511.06773>, Section 1: dynamic problems with preprocessing, update and
query time, amortized versus worst-case bounds, the definition of subgraph connectivity (after
Frigioni and Italiano), and the summary table with $p(m, n)$, $u(m, n)$ and $q(m, n)$.
(not read; unverified) -/
def subgraphConnectivity : Problem (Set V) (Change × V) (V × V) Prop where
  inputs := Set.univ
  Vertex _ := V
  Edge _ := H.edgeSet
  endpoints _ e := e.val
  finite _ := ⟨inferInstance, inferInstance⟩
  update S op := match op.1 with
    | .add => insert op.2 S
    | .remove => S \ {op.2}
  change := Prod.fst
  Element := V
  elements := id
  target := Prod.snd
  effect := by rintro S ⟨_ | _, v⟩ <;> rfl
  answer S q := ∃ hs : q.1 ∈ S, ∃ ht : q.2 ∈ S, (H.induce S).Reachable ⟨q.1, hs⟩ ⟨q.2, ht⟩

/-- The fixed-endpoint version of subgraph connectivity asks the same pair of vertices
on every query, with the same switch updates as `subgraphConnectivity`.

Source: M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and
strengthening hardness for dynamic problems via the online matrix-vector multiplication
conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773,
<https://arxiv.org/abs/1511.06773>, Section 1: dynamic problems with preprocessing, update and
query time, amortized versus worst-case bounds, the definition of subgraph connectivity (after
Frigioni and Italiano), and the summary table with $p(m, n)$, $u(m, n)$ and $q(m, n)$.
(not read; unverified) -/
def fixedConnectivity (s t : V) : Problem (Set V) (Change × V) Unit Prop :=
  { subgraphConnectivity H with answer := fun S _ ↦ (subgraphConnectivity H).answer S (s, t) }

end Cslib.Algorithms.Lean.DynamicGraph
