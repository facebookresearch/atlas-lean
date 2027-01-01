/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.SplitBy
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation

/-! # Complete and faithful de Bruijn and variation graph representations -/

@[expose] public section

namespace WantedExt.Biology.DeBruijnVariationWanted

/-- The three spelling conventions. -/
inductive Model where
  | deBruijn (k : ℕ)
  | variation
  | transition (k : ℕ)
  deriving DecidableEq

/-- Finite directed string graphs; ordinary edges are V-edges in transition graphs. -/
structure Graph (α : Type) where
  order : ℕ
  model : Model
  vEdges : Finset (Fin order × Fin order)
  bEdges : Finset (Fin order × Fin order)
  disjoint : Disjoint vEdges bEdges
  label : Fin order → List α
  label_nonempty : ∀ v, label v ≠ []

/-- Maximal V-subpaths, with consecutive blocks separated by B-edges. -/
def blocks {α : Type} (G : Graph α) (p : List (Fin G.order)) :
    List (List (Fin G.order)) :=
  p.splitBy fun v w => decide ((v, w) ∈ G.vEdges)

/-- Concatenated vertex labels. -/
def concatenate {α : Type} (G : Graph α) (p : List (Fin G.order)) : List α :=
  p.flatMap G.label

/-- Spelling removes a fixed overlap, rather than a maximal overlap. -/
def spell {α : Type} (G : Graph α) (p : List (Fin G.order)) : List α :=
  match G.model with
  | .variation => concatenate G p
  | .deBruijn k =>
      match p with
      | [] => []
      | v :: q => G.label v ++ q.flatMap (fun w => (G.label w).drop (k - 1))
  | .transition k =>
      match blocks G p with
      | [] => []
      | q :: qs => concatenate G q ++
          qs.flatMap (fun t => (concatenate G t).drop (k - 1))

/-- The weaker boundary conditions on which transition spelling is defined. -/
def SpellingDefined {α : Type} (G : Graph α) (k : ℕ)
    (p : List (Fin G.order)) : Prop :=
  let ps := blocks G p
  (∀ i : Fin ps.length,
    (if i.val = 0 ∨ i.val + 1 = ps.length then k - 1 else k) ≤ ps[i].length) ∧
  ∀ i j : Fin ps.length, j.val = i.val + 1 →
    (concatenate G ps[i]).drop (ps[i].length - (k - 1)) =
      (concatenate G ps[j]).take (k - 1)

/-- Nonempty directed paths; transition paths have the stronger endpoint bounds. -/
def ValidPath {α : Type} (G : Graph α) (p : List (Fin G.order)) : Prop :=
  p ≠ [] ∧ p.IsChain (fun v w => (v, w) ∈ G.vEdges ∨ (v, w) ∈ G.bEdges) ∧
  match G.model with
  | .transition k => SpellingDefined G k p ∧
      ∀ i : Fin (blocks G p).length,
        i.val = 0 ∨ i.val + 1 = (blocks G p).length → k ≤ (blocks G p)[i].length
  | _ => True

/-- Intervals are zero-based and half-open; only valid subpaths have intervals. -/
def ValidInterval {α : Type} (G : Graph α) (p : List (Fin G.order))
    (a b : ℕ) : Prop :=
  a < b ∧ b ≤ p.length ∧ ValidPath G (p.extract a b)

/-- Nonempty directed subpaths with defined spelling, using the weaker transition bounds. -/
def SpellableInterval {α : Type} (G : Graph α) (p : List (Fin G.order))
    (a b : ℕ) : Prop :=
  a < b ∧ b ≤ p.length ∧ (p.extract a b) ≠ [] ∧
  (p.extract a b).IsChain (fun v w => (v, w) ∈ G.vEdges ∨ (v, w) ∈ G.bEdges) ∧
  match G.model with
  | .transition k => SpellingDefined G k (p.extract a b)
  | _ => True

/-- Number of B-edges preceding vertex `i`. -/
def bCount {α : Type} (G : Graph α) (p : List (Fin G.order)) (i : ℕ) : ℕ :=
  ((p.take (i + 1)).zip (p.take (i + 1)).tail).countP
    (fun e => decide (e ∈ G.bEdges))

/-- The transition coordinate map `ψ(i) = i - (k - 1)b_i`. -/
def psi {α : Type} (G : Graph α) (k : ℕ) (p : List (Fin G.order)) (i : ℕ) : ℕ :=
  i - (k - 1) * bCount G p i

/-- The interval injection, expressed with half-open endpoints. -/
def interval {α : Type} (G : Graph α) (p : List (Fin G.order))
    (a b : ℕ) : ℕ × ℕ :=
  match G.model with
  | .deBruijn k => (a, b + k - 1)
  | .variation => ((concatenate G (p.take a)).length, (concatenate G (p.take b)).length)
  | .transition k => (psi G k p a, psi G k p (b - 1) + 1)

/-- Subpath spelling agrees with the injected label interval, and the map is injective. -/
def SubpathCompatible {α : Type} (G : Graph α) : Prop :=
  ∀ p, ValidPath G p →
    (∀ a b, ValidInterval G p a b →
      let t := interval G p a b
      t.1 < t.2 ∧ t.2 ≤ (spell G p).length ∧
        spell G (p.extract a b) = (spell G p).extract t.1 t.2) ∧
    (∀ a b c d, ValidInterval G p a b → ValidInterval G p c d →
      interval G p a b = interval G p c d → a = c ∧ b = d)

/-- Selected paths for a finite indexed family of strings. -/
structure Representation (α : Type) (n : ℕ) where
  graph : Graph α
  path : Fin n → List (Fin graph.order)

/-- Selected paths spell the strings and use every vertex and every edge. -/
def Represents {α : Type} {n : ℕ} (S : Fin n → List α)
    (R : Representation α n) : Prop :=
  SubpathCompatible R.graph ∧
  (∀ i, ValidPath R.graph (R.path i) ∧ spell R.graph (R.path i) = S i) ∧
  (∀ v, ∃ i, v ∈ R.path i) ∧
  ∀ e, e ∈ R.graph.vEdges ∨ e ∈ R.graph.bEdges →
    ∃ i j, (R.path i).extract j (j + 2) = [e.1, e.2]

/-- Distinct k-mer vertices; each used edge has the prescribed `(k - 1)` overlap. -/
def DeBruijn {α : Type} (k : ℕ) (G : Graph α) : Prop :=
  G.model = .deBruijn k ∧ G.bEdges = ∅ ∧
  (∀ v, (G.label v).length = k) ∧ Function.Injective G.label ∧
  ∀ e ∈ G.vEdges, (G.label e.1).drop 1 = (G.label e.2).take (k - 1)

/-- Variation graphs concatenate arbitrary nonempty labels. -/
def Variation {α : Type} (G : Graph α) : Prop :=
  G.model = .variation ∧ G.bEdges = ∅

/-- Transition graphs have single-character labels and two disjoint edge sets. -/
def Transition {α : Type} (k : ℕ) (G : Graph α) : Prop :=
  G.model = .transition k ∧ ∀ v, (G.label v).length = 1

/-- Equal length-`m` substring occurrences, including occurrences in the same string. -/
def Common {α : Type} {n : ℕ} (S : Fin n → List α)
    (m : ℕ) (i j : Fin n) (p q : ℕ) : Prop :=
  p + m ≤ (S i).length ∧ q + m ≤ (S j).length ∧
    (S i).extract p (p + m) = (S j).extract q (q + m)

/-- A shared subpath whose two label intervals contain the specified occurrences. -/
def Reflected {α : Type} {n : ℕ} (R : Representation α n)
    (m : ℕ) (i j : Fin n) (p q : ℕ) : Prop :=
  ∃ a b c d, ValidInterval R.graph (R.path i) a b ∧
    ValidInterval R.graph (R.path j) c d ∧
    (R.path i).extract a b = (R.path j).extract c d ∧
    (interval R.graph (R.path i) a b).1 ≤ p ∧
    p + m ≤ (interval R.graph (R.path i) a b).2 ∧
    (interval R.graph (R.path j) c d).1 ≤ q ∧
    q + m ≤ (interval R.graph (R.path j) c d).2

/-- Every common k-mer occurrence pair is reflected. -/
def Complete {α : Type} {n : ℕ} (k : ℕ) (S : Fin n → List α)
    (R : Representation α n) : Prop :=
  ∀ i j p q, Common S k i j p q → Reflected R k i j p q

/-- An occurrence of a fixed vertex, retaining its string and path position. -/
structure Occurrence {α : Type} {n : ℕ} (R : Representation α n)
    (v : Fin R.graph.order) where
  string : Fin n
  position : Fin (R.path string).length
  vertex_eq : (R.path string)[position] = v

/-- The marked occurrences extend at the same offset to a common subpath spelling ≥ k letters. -/
def DirectlyExtendable {α : Type} {n : ℕ} (k : ℕ) (R : Representation α n)
    (v : Fin R.graph.order) (x y : Occurrence R v) : Prop :=
  ∃ a b c d t, SpellableInterval R.graph (R.path x.string) a b ∧
    SpellableInterval R.graph (R.path y.string) c d ∧
    (R.path x.string).extract a b = (R.path y.string).extract c d ∧
    x.position.val = a + t ∧ y.position.val = c + t ∧ t < b - a ∧
    k ≤ (spell R.graph ((R.path x.string).extract a b)).length

/-- Extension chains stay within the occurrences of the same vertex. -/
def Faithful {α : Type} {n : ℕ} (k : ℕ) (R : Representation α n) : Prop :=
  ∀ v (x y : Occurrence R v), Relation.ReflTransGen (DirectlyExtendable k R v) x y

/-- Equivalence retains exactly the same positive-length common-mer occurrence matches. -/
def Equivalent {α : Type} {n : ℕ} (S : Fin n → List α)
    (R T : Representation α n) : Prop :=
  ∀ m, 0 < m → ∀ i j p q, Common S m i j p q →
    (Reflected R m i j p q ↔ Reflected T m i j p q)

/-- Labelled directed-graph isomorphism preserving the selected paths. -/
def Isomorphic {α : Type} {n : ℕ} (R T : Representation α n) : Prop :=
  ∃ f : Fin R.graph.order ≃ Fin T.graph.order,
    R.graph.model = T.graph.model ∧
    (∀ v, T.graph.label (f v) = R.graph.label v) ∧
    (∀ v w, ((f v, f w) ∈ T.graph.vEdges ↔ (v, w) ∈ R.graph.vEdges) ∧
      ((f v, f w) ∈ T.graph.bEdges ↔ (v, w) ∈ R.graph.bEdges)) ∧
    ∀ i, T.path i = (R.path i).map f

/-- The two `(k - 1)`-vertex halves surrounding an edge at position `j`. -/
def context {β : Type} (k : ℕ) (p : List β) (j : ℕ) : List β :=
  p.extract (j + 1 - (k - 1)) (j + 1 + (k - 1))

/-- An edge occurrence with enough vertices on both sides for its consistency context. -/
def EdgeOccurrence {β : Type} (k : ℕ) (p : List β) (e : β × β) (j : ℕ) : Prop :=
  k - 1 ≤ j + 1 ∧ j + 1 + (k - 1) ≤ p.length ∧
    p.extract j (j + 2) = [e.1, e.2]

/-- Consistency of the selected representing paths. -/
def Consistent {α : Type} {n : ℕ} (k : ℕ) (R : Representation α n) : Prop :=
  ∀ e ∈ R.graph.bEdges, ∀ i j a b,
    EdgeOccurrence k (R.path i) e a → EdgeOccurrence k (R.path j) e b →
      context k (R.path i) a = context k (R.path j) b

/-- Graph consistency quantifies over all valid paths, not just the selected ones. -/
def GraphConsistent {α : Type} (k : ℕ) (G : Graph α) : Prop :=
  ∀ p q, ValidPath G p → ValidPath G q → ∀ e ∈ G.bEdges, ∀ a b,
    EdgeOccurrence k p e a → EdgeOccurrence k q e b → context k p a = context k q b

/-- Consistent complete faithful transition representations. -/
def GoodTransition {α : Type} {n : ℕ} (k : ℕ) (S : Fin n → List α)
    (R : Representation α n) : Prop :=
  Transition k R.graph ∧ Represents S R ∧ Consistent k R ∧ Complete k S R ∧ Faithful k R

/-- Split replaces each k-mer vertex by its character chain and graph edges by B-edges. -/
def Split {α : Type} {n : ℕ} (k : ℕ) (R T : Representation α n) : Prop :=
  ∃ f : (Fin R.graph.order × Fin k) ≃ Fin T.graph.order,
    T.graph.model = .transition k ∧
    (∀ v i, T.graph.label (f (v, i)) = (R.graph.label v).extract i.val (i.val + 1)) ∧
    (∀ x y, (x, y) ∈ T.graph.vEdges ↔
      ∃ (v : Fin R.graph.order) (i j : Fin k), j.val = i.val + 1 ∧ x = f (v, i) ∧ y = f (v, j)) ∧
    (∀ x y, (x, y) ∈ T.graph.bEdges ↔
      ∃ (v w : Fin R.graph.order) (i j : Fin k), (v, w) ∈ R.graph.vEdges ∧
        i.val + 1 = k ∧ j.val = 0 ∧ x = f (v, i) ∧ y = f (w, j)) ∧
    ∀ s, T.path s = (R.path s).flatMap (fun v => (List.finRange k).map (fun i => f (v, i)))

/-- Exact quotient graph: only the generated identifications are made; `removed` edges vanish. -/
def QuotientGraph {α : Type} (G H : Graph α)
    (r : Fin G.order → Fin G.order → Prop)
    (removed : Finset (Fin G.order × Fin G.order))
    (f : Fin G.order → Fin H.order) : Prop :=
  G.model = H.model ∧ Function.Surjective f ∧
  (∀ v w, f v = f w ↔ Relation.EqvGen r v w) ∧
  (∀ v, H.label (f v) = G.label v) ∧
  (∀ x y, (x, y) ∈ H.vEdges ↔ ∃ v w, (v, w) ∈ G.vEdges ∧ f v = x ∧ f w = y) ∧
  ∀ x y, (x, y) ∈ H.bEdges ↔
    ∃ v w, (v, w) ∈ G.bEdges ∧ (v, w) ∉ removed ∧ f v = x ∧ f w = y

/-- Orienting backwards exchanges the forward and backward merge constructions. -/
def orient {β : Type} (forward : Bool) (p : List β) : List β :=
  if forward then p else p.reverse

def orientedEdge {β : Type} (forward : Bool) (e : β × β) : β × β :=
  if forward then e else (e.2, e.1)

/-- Branch contexts: a common predecessor half and one successor half per incident B-edge. -/
def MergeContexts {α : Type} {n : ℕ} (k : ℕ) (R : Representation α n)
    (forward : Bool) (v : Fin R.graph.order) (left : List (Fin R.graph.order))
    (right : (Fin R.graph.order × Fin R.graph.order) → List (Fin R.graph.order)) : Prop :=
  (∃ e₁ ∈ R.graph.bEdges, ∃ e₂ ∈ R.graph.bEdges,
    e₁ ≠ e₂ ∧ (orientedEdge forward e₁).1 = v ∧ (orientedEdge forward e₂).1 = v) ∧
  left.length = k - 1 ∧ left.getLast? = some v ∧
  ∀ e ∈ R.graph.bEdges, (orientedEdge forward e).1 = v →
    (right e).length = k - 1 ∧ (right e).head? = some (orientedEdge forward e).2 ∧
    concatenate R.graph left = concatenate R.graph (right e) ∧
    ∀ s j, EdgeOccurrence k (orient forward (R.path s)) (orientedEdge forward e) j →
      context k (orient forward (R.path s)) j = left ++ right e

/-- Corresponding columns in all successor halves of a branch are identified. -/
def mergePairs {α : Type} {n : ℕ} (R : Representation α n) (forward : Bool)
    (v : Fin R.graph.order)
    (right : (Fin R.graph.order × Fin R.graph.order) → List (Fin R.graph.order))
    (x y : Fin R.graph.order) : Prop :=
  ∃ e₁ ∈ R.graph.bEdges, ∃ e₂ ∈ R.graph.bEdges,
    (orientedEdge forward e₁).1 = v ∧ (orientedEdge forward e₂).1 = v ∧
    ∃ j : ℕ, (right e₁)[j]? = some x ∧ (right e₂)[j]? = some y

/-- Forward or backward Merge, updating every incident edge and every path occurrence. -/
def Merge {α : Type} {n : ℕ} (k : ℕ) (R T : Representation α n) : Prop :=
  ∃ forward v left right, ∃ f : Fin R.graph.order → Fin T.graph.order,
    MergeContexts k R forward v left right ∧
    QuotientGraph R.graph T.graph (mergePairs R forward v right) ∅ f ∧
    ∀ s, T.path s = (R.path s).map f

/-- Collapse identifies corresponding vertices in the two halves of a B-edge context. -/
def collapsePairs {β : Type} (k : ℕ) (c : List β) (x y : β) : Prop :=
  ∃ j, j < k - 1 ∧ c[j]? = some x ∧ c[j + (k - 1)]? = some y

/-- Remove the duplicated successor half at every occurrence, using original path positions.
These deletion intervals are disjoint on valid transition paths, even when contexts overlap. -/
noncomputable def collapsePath {α : Type} (k : ℕ) (G : Graph α)
    (e : Fin G.order × Fin G.order) (p : List (Fin G.order)) : List (Fin G.order) := by
  classical
  exact ((List.finRange p.length).filter (fun i => !decide (∃ j,
    EdgeOccurrence k p e j ∧ j + 1 ≤ i.val ∧ i.val < j + 1 + (k - 1)))).map (fun i => p[i])

/-- Collapse with the equivalence closure of all context-pair identifications.
Consider the span of a path from the first left half to the last right half of `m` consecutive
traversals of the edge with overlapping halves. If the V-blocks between them have lengths
`k-1+t_1, …, k-1+t_{m-1}`, the overlap in the `i`-th block identifies the columns `u_n` and
`u_{n+t_i}` wherever both occur. Deleting the duplicated halves leaves a span of length
`k-1+t_1+…+t_{m-1}`, which is `k-1+(m-1)t` when every shift equals `t`. The quotient applies to all
surviving positions, including every other occurrence of an identified vertex. -/
def Collapse {α : Type} {n : ℕ} (k : ℕ) (R T : Representation α n) : Prop :=
  ∃ e ∈ R.graph.bEdges, ∃ c, ∃ f : Fin R.graph.order → Fin T.graph.order,
    c.length = 2 * (k - 1) ∧
    concatenate R.graph (c.take (k - 1)) = concatenate R.graph (c.drop (k - 1)) ∧
    (∀ s j, EdgeOccurrence k (R.path s) e j → context k (R.path s) j = c) ∧
    QuotientGraph R.graph T.graph (collapsePairs k c) {e} f ∧
    ∀ s, T.path s = (collapsePath k R.graph e (R.path s)).map f

/-- Exhaust Merge first, then exhaust Collapse; both series may be empty. -/
def Pipeline {α : Type} {n : ℕ} (k : ℕ) (R T : Representation α n) : Prop :=
  ∃ M, Relation.ReflTransGen (Merge k) R M ∧ (¬∃ U, Merge k M U) ∧
    Relation.ReflTransGen (Collapse k) M T ∧ (¬∃ U, Collapse k T U)

/-- Once no B-edge remains, transition spelling is variation spelling. -/
def asVariation {α : Type} {n : ℕ} (R : Representation α n) : Representation α n :=
  { graph := { R.graph with model := .variation }, path := R.path }

/-- For a finite family of strings, each of length at least `k ≥ 1`, the length-k de Bruijn
representation exists uniquely up to labelled, path-preserving isomorphism and is k-complete
and k-faithful. For `k ≥ 2`, Split produces a graph-consistent transition representation, and
Merge and Collapse strictly reduce the number of B-edges. In their respective phases starting from
Split, Merge and Collapse preserve representation consistency, completeness and faithfulness, and
Merge also preserves graph consistency. The Merge phase consists of the representations reached
from Split by Merge steps, the Collapse phase of those reached by Collapse steps from the end of a
Merge phase, where no Merge is possible. Every exhaustive Merge-then-Collapse pipeline
terminates with no B-edge and yields a complete faithful variation representation. Such a
variation representation exists also for `k = 1`.

The restriction to the two phases is a correction made here; the source states the preservation
without it (Lemmas 3 and 4). For arbitrary consistent, complete and faithful transition
representations, Merge can destroy faithfulness and Collapse can destroy consistency.

The finite indexed family models the source's finite collection; full vertex and edge
coverage excludes unused overlap edges. Intervals are zero-based and half-open. The quotient
formulation of Collapse includes the additional periodic identifications for overlapping
repeated traversals. A wanted declaration records this proposition, not its proof.

Sources: A. Cicherski and N. Dojer, "From de Bruijn Graphs to Variation Graphs – Relationships
Between Pangenome Models", SPIRE 2023, LNCS, 114–128,
https://doi.org/10.1007/978-3-031-43980-3_10; arXiv:2503.14520v1, Sections 2.1–2.4
(Proposition 1, Lemma 1, Theorem 1) and 3.1–3.5 (Lemmas 2–4, Theorem 2, Corollary 1),
https://doi.org/10.48550/arXiv.2503.14520. -/
public theorem_wanted deBruijn_variation_representations
    (α : Type) (n k : ℕ) (S : Fin n → List α) (hk : 1 ≤ k)
    (hS : ∀ i, k ≤ (S i).length) :
    (∃ R : Representation α n, DeBruijn k R.graph ∧ Represents S R ∧
      Complete k S R ∧ Faithful k R ∧
      ∀ T : Representation α n, DeBruijn k T.graph → Represents S T →
        Isomorphic R T ∧ Complete k S T ∧ Faithful k T) ∧
    (2 ≤ k →
      (∀ R : Representation α n, DeBruijn k R.graph → Represents S R →
        (∃ T, Split k R T) ∧
        ∀ T, Split k R T → GoodTransition k S T ∧ GraphConsistent k T.graph) ∧
      (∀ R T : Representation α n, GoodTransition k S R → GraphConsistent k R.graph →
        Merge k R T → T.graph.bEdges.card < R.graph.bEdges.card ∧
          ((∃ D P : Representation α n, DeBruijn k D.graph ∧ Represents S D ∧ Split k D P ∧
              Relation.ReflTransGen (Merge k) P R) →
            GoodTransition k S T ∧ GraphConsistent k T.graph)) ∧
      (∀ R T : Representation α n, GoodTransition k S R → Collapse k R T →
        T.graph.bEdges.card < R.graph.bEdges.card ∧
          ((∃ D P M : Representation α n, DeBruijn k D.graph ∧ Represents S D ∧ Split k D P ∧
              Relation.ReflTransGen (Merge k) P M ∧ (¬∃ U, Merge k M U) ∧
              Relation.ReflTransGen (Collapse k) M R) →
            GoodTransition k S T)) ∧
      WellFounded (fun T R : { R : Representation α n //
        GoodTransition k S R ∧ GraphConsistent k R.graph } => Merge k R.val T.val) ∧
      WellFounded (fun T R : { R : Representation α n // GoodTransition k S R } =>
        Collapse k R.val T.val) ∧
      (∀ R T : Representation α n, DeBruijn k R.graph → Represents S R → Split k R T →
        (∃ U, Pipeline k T U) ∧
        ∀ U, Pipeline k T U → U.graph.bEdges = ∅ ∧
          Variation (asVariation U).graph ∧ Represents S (asVariation U) ∧
          Complete k S (asVariation U) ∧ Faithful k (asVariation U))) ∧
    (∃ R : Representation α n, Variation R.graph ∧ Represents S R ∧
      Complete k S R ∧ Faithful k R)

end WantedExt.Biology.DeBruijnVariationWanted
