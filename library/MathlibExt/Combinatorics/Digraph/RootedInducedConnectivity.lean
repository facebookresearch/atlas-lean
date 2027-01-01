/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Roots and connected induced subgraphs of directed graphs

In a finite DAG, a unique source reaches every vertex. In a rooted tree, a nonempty
vertex set is closed under taking parents exactly when it contains the root and is connected
after forgetting edge directions. Both statements concern paths *inside* the indicated graph.
-/

@[expose] public section

namespace Digraph

open Relation

/-- For a digraph `G` and a set `s` of vertices, the induced digraph has vertex type `s`
    and an edge `x → y` exactly when their underlying vertices have that edge in `G`.

Sources: López Sánchez and Lafond, *Predicting horizontal gene transfers with perfect transfer
networks* (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
def vertexInduced {V : Type*} (G : Digraph V) (s : Set V) : Digraph s where
  Adj x y := G.Adj x.val y.val

/-- If `G` has no directed cycle, neither does the digraph induced on any vertex set `s`.

Sources: López Sánchez and Lafond (2024), proof of Theorem 2, doi:10.1186/s13015-023-00242-2. -/
theorem IsAcyclic.vertexInduced {V : Type*} {G : Digraph V} (hG : G.IsAcyclic) (s : Set V) :
    (G.vertexInduced s).IsAcyclic := fun v h ↦
  hG v.val (h.lift Subtype.val (fun _ _ hxy ↦ hxy))

private theorem weakReach_of_directed {V : Type*} {G : Digraph V} {a b : V}
    (h : ReflTransGen G.Adj a b) : (SimpleGraph.fromRel G.Adj).Reachable a b := by
  induction h with
  | refl => exact .rfl
  | @tail x y _ hxy ih =>
    by_cases heq : x = y
    · exact heq ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable (G := SimpleGraph.fromRel G.Adj)
        ⟨heq, Or.inl hxy⟩)

/-- In a finite acyclic digraph, there is exactly one vertex reaching every vertex by a directed
path (including the length-zero path) if and only if the underlying undirected graph is connected
and exactly one vertex has no incoming edge. On the empty graph both sides are false.

Sources: López Sánchez and Lafond (2024), graph argument in the proof of Theorem 2,
doi:10.1186/s13015-023-00242-2; stated here for arbitrary finite DAGs. -/
theorem IsAcyclic.existsUnique_reachesAll_iff {V : Type*} [Finite V] {G : Digraph V}
    (hG : G.IsAcyclic) :
    (∃! a, ∀ v, ReflTransGen G.Adj a v) ↔
      (SimpleGraph.fromRel G.Adj).Connected ∧ ∃! a, ∀ u, ¬ G.Adj u a := by
  have source {a : V} (ha : ∀ v, ReflTransGen G.Adj a v) (u : V) (hua : G.Adj u a) :
      False := hG a (TransGen.tail' (ha u) hua)
  constructor
  · rintro ⟨a, ha, -⟩
    refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable _).2
      ⟨a, fun v ↦ weakReach_of_directed (ha v)⟩, a, source ha, ?_⟩
    intro b hb
    rcases (ha b).cases_tail with h | ⟨u, -, hub⟩
    · exact h
    · exact (hb u hub).elim
  · rintro ⟨-, a, _, huniq⟩
    refine ⟨a, ?_, fun b hb ↦ huniq b (source hb)⟩
    intro v
    induction v using (isAcyclic_iff_wellFounded.1 hG).induction with
    | h v ih =>
      by_cases hv : ∃ u, G.Adj u v
      · obtain ⟨u, huv⟩ := hv
        exact (ih u huv).tail huv
      · exact (huniq v (fun u huv ↦ hv ⟨u, huv⟩)) ▸ ReflTransGen.refl

private theorem restrict_to_parentClosed {V : Type*} {T : Digraph V} {s : Set V}
    (hs : ∀ u v, T.Adj u v → v ∈ s → u ∈ s) {u v : V} (p : ReflTransGen T.Adj u v) :
    ∀ hv : v ∈ s, ∃ hu : u ∈ s,
      ReflTransGen (T.vertexInduced s).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | refl => exact fun hv ↦ ⟨hv, .refl⟩
  | tail _ e ih =>
    intro hv
    obtain ⟨hu, q⟩ := ih (hs _ _ e hv)
    exact ⟨hu, q.tail e⟩

private theorem path_to_parent {V : Type*} {T : Digraph V} {r : V} (hT : T.IsRootedTree r)
    {s : Set V} {hr : r ∈ s} {v : s} {u : V}
    (p : ReflTransGen (T.vertexInduced s).Adj ⟨r, hr⟩ v) (huv : T.Adj u v.val) :
    ∃ hu : u ∈ s, ReflTransGen (T.vertexInduced s).Adj ⟨r, hr⟩ ⟨u, hu⟩ := by
  have hv : v.val ≠ r := fun h ↦ hT.2.1 u (h ▸ huv)
  rcases p.cases_tail with h | ⟨q, hq, hqv⟩
  · exact (hv (congrArg Subtype.val h)).elim
  · have huq : u = q.val := (hT.2.2.1 v.val hv).unique huv hqv
    subst u
    exact ⟨q.property, hq⟩

/-- In a directed tree rooted at `r`, a set `s` is closed under taking parents if and only if
it is empty or it contains `r` and its induced undirected graph is connected. This also holds
for an infinite tree when every vertex is reached from the root by a finite directed path.

Sources: López Sánchez and Lafond (2024), proof of Theorem 2, doi:10.1186/s13015-023-00242-2;
the rooted-tree assertion is derived here without finiteness. -/
theorem IsRootedTree.parentClosed_iff {V : Type*} {T : Digraph V} {r : V} (hT : T.IsRootedTree r)
    (s : Set V) : (∀ u v, T.Adj u v → v ∈ s → u ∈ s) ↔
      s = ∅ ∨ r ∈ s ∧ (SimpleGraph.fromRel (T.vertexInduced s).Adj).Connected := by
  constructor
  · intro hs
    rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact Or.inl he
    · obtain ⟨hr, -⟩ := restrict_to_parentClosed hs (hT.2.2.2 x) hx
      refine Or.inr ⟨hr, (SimpleGraph.connected_iff_exists_forall_reachable _).2
        ⟨⟨r, hr⟩, fun v ↦ ?_⟩⟩
      obtain ⟨_, q⟩ := restrict_to_parentClosed hs (hT.2.2.2 v.val) v.property
      exact weakReach_of_directed q
  · rintro (rfl | ⟨hr, hc⟩) u v huv hv
    · exact hv.elim
    · have inside (x : s) : ReflTransGen (T.vertexInduced s).Adj ⟨r, hr⟩ x := by
        have p := (SimpleGraph.reachable_iff_reflTransGen ..).1
          (hc.preconnected (⟨r, hr⟩ : s) x)
        induction p with
        | refl => exact .refl
        | tail _ he ih =>
          rcases he.2 with e | e
          · exact ih.tail e
          · obtain ⟨_, q⟩ := path_to_parent hT ih e
            exact q
      exact (path_to_parent hT (inside ⟨v, hv⟩) huv).choose

private theorem unique_ancestor_source {V : Type*} [Finite V] {F : Digraph V}
    (hf : F.IsAcyclic) (hp : ∀ u v w, F.Adj u w → F.Adj v w → u = v) (v : V) :
    ∃! a, (∀ u, ¬ F.Adj u a) ∧ ReflTransGen F.Adj a v := by
  induction v using (isAcyclic_iff_wellFounded.1 hf).induction with
  | h v ih =>
    by_cases hv : ∃ p, F.Adj p v
    · obtain ⟨p, ep⟩ := hv
      obtain ⟨a, ⟨sa, ap⟩, ua⟩ := ih p ep
      refine ⟨a, ⟨sa, ap.tail ep⟩, fun b ⟨sb, bv⟩ ↦ ?_⟩
      rcases bv.cases_tail with he | ⟨w, bw, ew⟩
      · exact (sb p (he ▸ ep)).elim
      · exact ua b ⟨sb, hp w p v ew ep ▸ bw⟩
    · refine ⟨v, ⟨fun p ep ↦ hv ⟨p, ep⟩, .refl⟩, fun b ⟨_, bv⟩ ↦ ?_⟩
      rcases bv.cases_tail with he | ⟨w, _, ew⟩
      · exact he.symm
      · exact (hv ⟨w, ew⟩).elim

/-- Let `F` and `G` be digraphs on the same finite vertex set, with `F` acyclic and each
vertex of `F` having at most one parent. If, for every source of `F`, some descendant in `F`
is reachable in `G` from a fixed vertex `o`, then `F` has at most one more source than there
are edges in `G` outside `F`. Paths of length zero are allowed in both hypotheses.

Sources: López Sánchez and Lafond (2024), counting argument of Proposition 12,
doi:10.1186/s13015-023-00242-2; the forest version is derived here. -/
theorem IsAcyclic.card_sources_le_extraEdges_add_one {V : Type*} [Finite V] {F G : Digraph V}
    (hf : F.IsAcyclic) (hp : ∀ u v w, F.Adj u w → F.Adj v w → u = v) (o : V)
    (cover : ∀ a, (∀ p, ¬ F.Adj p a) → ∃ x, ReflTransGen F.Adj a x ∧ ReflTransGen G.Adj o x) :
    Nat.card {a : V // ∀ p, ¬ F.Adj p a} ≤
      Nat.card {e : V × V // G.Adj e.1 e.2 ∧ ¬ F.Adj e.1 e.2} + 1 := by
  classical
  let K := {a : V // ∀ p, ¬ F.Adj p a}
  let E := {e : V × V // G.Adj e.1 e.2 ∧ ¬ F.Adj e.1 e.2}
  have huniq := unique_ancestor_source hf hp
  let rootOf (x : V) : K := ⟨(huniq x).choose, (huniq x).choose_spec.1.1⟩
  have same {a : K} {x : V} (p : ReflTransGen F.Adj a.val x) : a = rootOf x :=
    Subtype.ext ((huniq x).choose_spec.2 a.val ⟨a.property, p⟩)
  -- The starting component is charged to `none`; every other arrival uses an extra edge.
  let charge : Option E → K := fun e ↦ e.elim (rootOf o) (fun t ↦ rootOf t.val.2)
  have hit {x : V} (p : ReflTransGen G.Adj o x) : ∃ e, charge e = rootOf x := by
    induction p with
    | refl => exact ⟨none, rfl⟩
    | @tail u v _ euv ih =>
      by_cases fuv : F.Adj u v
      · obtain ⟨e, he⟩ := ih
        exact ⟨e, he.trans (same ((huniq u).choose_spec.1.2.tail fuv))⟩
      · exact ⟨some ⟨(u, v), euv, fuv⟩, rfl⟩
  have surj : Function.Surjective charge := by
    intro a
    obtain ⟨x, ax, ox⟩ := cover a.val a.property
    obtain ⟨e, he⟩ := hit ox
    exact ⟨e, he.trans (same ax).symm⟩
  simpa only [Finite.card_option] using Nat.card_le_card_of_surjective charge surj

end Digraph
