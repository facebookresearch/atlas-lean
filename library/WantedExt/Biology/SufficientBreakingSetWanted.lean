/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Infix

namespace WantedExt.Biology.SufficientBreakingSetWanted

-- Directed multigraph with explicit source and target maps.
private structure DiMultiGraph where
  V : Type*
  E : Type*
  src : E → V
  dst : E → V

-- incoming edges at a vertex
private def inEdges (G : DiMultiGraph) [DecidableEq G.V] [DecidableEq G.E] [Fintype G.E]
  (v : G.V) : Finset G.E :=
  Finset.univ.filter (fun e => G.dst e = v)

-- outgoing edges at a vertex
private def outEdges (G : DiMultiGraph) [DecidableEq G.V] [DecidableEq G.E] [Fintype G.E]
  (v : G.V) : Finset G.E :=
  Finset.univ.filter (fun e => G.src e = v)

-- distinct predecessors of a vertex
private def preds (G : DiMultiGraph) [DecidableEq G.V] [DecidableEq G.E] [Fintype G.E]
  (v : G.V) : Finset G.V :=
  (inEdges G v).image G.src

-- distinct successors of a vertex
private def succs (G : DiMultiGraph) [DecidableEq G.V] [DecidableEq G.E] [Fintype G.E]
  (v : G.V) : Finset G.V :=
  (outEdges G v).image G.dst

-- a trail is an edge list with matching endpoints and no repeated edge
private def IsTrail (G : DiMultiGraph) (t : List G.E) : Prop :=
  List.IsChain (fun e1 e2 => G.dst e1 = G.src e2) t ∧ t.Nodup

-- cut one trail at the edges of R into vertex lists, dropping R edges and keeping
-- an isolated endpoint as a singleton vertex (for edge lists with matching endpoints)
private def cutTrail (G : DiMultiGraph) [DecidableEq G.E] :
    List G.E → Finset G.E → List (List G.V)
  | [], _ => []
  | e :: es, R =>
    if e ∈ R then [G.src e] :: match cutTrail G es R with
      | [] => [[G.dst e]]
      | pieces => pieces
    else match cutTrail G es R with
      | [] => [[G.src e, G.dst e]]
      | piece :: rest => (G.src e :: piece) :: rest

-- cut a whole trail set at R into vertex-list pieces
private noncomputable def cutTrailSet (G : DiMultiGraph) [DecidableEq G.V] [DecidableEq G.E]
    (g : Finset (List G.E)) (R : Finset G.E) : Finset (List G.V) :=
  (g.toList.flatMap (fun t => cutTrail G t R)).toFinset

-- two cut trail sets are consistent when each vertex trail of one is contained
-- (as a vertex sequence) in a vertex trail of the other
private def Consistent (G : DiMultiGraph) [DecidableEq G.V]
    (T1 T2 : Finset (List G.V)) : Prop :=
  (∀ t1 ∈ T1, ∃ t2 ∈ T2, List.IsInfix t1 t2) ∧
  (∀ t2 ∈ T2, ∃ t1 ∈ T1, List.IsInfix t2 t1)

-- a source-to-sink trail starts in sources and ends in sinks
private def IsSourceSinkTrail (G : DiMultiGraph) [DecidableEq G.V]
    (sources sinks : Finset G.V) (t : List G.E) : Prop :=
  match t with
  | [] => False
  | e :: es => G.src e ∈ sources ∧ G.dst (es.getLastD e) ∈ sinks

-- a feasible ground truth is m edge-disjoint source-sink trails partitioning E
private def IsGroundTruth (G : DiMultiGraph) [DecidableEq G.V] [DecidableEq G.E] [Fintype G.V]
  [Fintype G.E]
    (m : Nat) (sources sinks : Finset G.V) (g : Finset (List G.E)) : Prop :=
  g.card = m ∧
  (∀ t ∈ g, IsTrail G t ∧ IsSourceSinkTrail G sources sinks t) ∧
  (∀ e : G.E, ∃ t ∈ g, e ∈ t) ∧
  (∀ t1 ∈ g, ∀ t2 ∈ g, t1 ≠ t2 → Disjoint t1.toFinset t2.toFinset)

-- R is a sufficient breaking set when any two feasible ground truths cut at R are
-- consistent as vertex trails
private def IsSufficientBreakingSet (G : DiMultiGraph) [DecidableEq G.V] [DecidableEq G.E]
  [Fintype G.V] [Fintype G.E]
    (m : Nat) (sources sinks : Finset G.V) (R : Finset G.E) : Prop :=
  ∀ g1 g2 : Finset (List G.E),
    IsGroundTruth G m sources sinks g1 →
    IsGroundTruth G m sources sinks g2 →
    Consistent G (cutTrailSet G g1 R) (cutTrailSet G g2 R)

-- R satisfies Eq. 2 when at every vertex with at least two distinct predecessors and
-- two distinct successors, either all incoming edges or all outgoing edges lie in R
private def SatisfiesEq2 (G : DiMultiGraph) [DecidableEq G.V] [DecidableEq G.E] [Fintype G.V]
  [Fintype G.E] (R : Finset G.E) : Prop :=
  ∀ v : G.V, 2 ≤ (preds G v).card → 2 ≤ (succs G v).card →
    (∀ e ∈ inEdges G v, e ∈ R) ∨ (∀ e ∈ outEdges G v, e ∈ R)

-- fully contracted: no edge has a unique successor at its source together with
-- a unique predecessor at its target (no contractible edge)
private def IsFullyContracted (G : DiMultiGraph) [DecidableEq G.V] [DecidableEq G.E]
  [Fintype G.E] : Prop :=
  ∀ e : G.E, (preds G (G.dst e)).card = 1 → 2 ≤ (succs G (G.src e)).card

-- acyclic: G has no closed trail of positive length
private def IsAcyclic (G : DiMultiGraph) : Prop :=
  ∀ (e : G.E) (es : List G.E), IsTrail G (e :: es) → G.src e ≠ G.dst (es.getLastD e)

/-- **Minimum solutions of Eq. 2 are sufficient breaking sets.** Let $G = (V, E)$ be a finite
directed multigraph with disjoint sets of $m$ sources and $m$ sinks, in which every source has
in-degree $0$, every sink has out-degree $0$, and every other vertex has equal in- and out-degree.
If $G$ is fully contracted (no edge $u \to v$ has $|\mathrm{Succ}(u)| = 1$ and
$|\mathrm{Pred}(v)| = 1$), at least one feasible ground truth exists, and $R$ is a
minimum-cardinality set satisfying $(\Phi)$, then $R$ is a sufficient breaking set, where trail
containment compares vertex sequences, ignoring parallel edges; if moreover $G$ is acyclic with no
parallel edges, then $R$ has minimum cardinality among all sufficient breaking sets. Finiteness,
disjointness, the degree conditions, full contraction, ground-truth existence and vertex-sequence
containment are supplied. Lam, Hall, Clum and Rao, BMC Bioinformatics 2016, Propositions 3-4 and
Equation (2). -/
theorem_wanted eq2_min_card_sufficient_and_optimal
  (G : DiMultiGraph) [DecidableEq G.V] [DecidableEq G.E] [Fintype G.V] [Fintype G.E]
  (m : Nat) (sources sinks : Finset G.V) (R : Finset G.E)
  (h_sources : sources.card = m)
  (h_sinks : sinks.card = m)
  (h_disjoint : Disjoint sources sinks)
  (h_source_deg : ∀ s ∈ sources, ∀ e : G.E, G.dst e ≠ s)
  (h_sink_deg : ∀ t ∈ sinks, ∀ e : G.E, G.src e ≠ t)
  (h_balanced : ∀ v : G.V, v ∉ sources → v ∉ sinks →
    (Finset.univ.filter (fun e => G.dst e = v)).card =
    (Finset.univ.filter (fun e => G.src e = v)).card)
  (h_ground : ∃ g, IsGroundTruth G m sources sinks g)
  (h_contracted : IsFullyContracted G)
  (h_eq2 : SatisfiesEq2 G R)
  (h_min : ∀ R' : Finset G.E, SatisfiesEq2 G R' → R.card ≤ R'.card) :
  IsSufficientBreakingSet G m sources sinks R ∧
  ((∀ e1 e2 : G.E, G.src e1 = G.src e2 → G.dst e1 = G.dst e2 → e1 = e2) →
   IsAcyclic G →
   ∀ R' : Finset G.E, IsSufficientBreakingSet G m sources sinks R' → R.card ≤ R'.card)

end WantedExt.Biology.SufficientBreakingSetWanted
