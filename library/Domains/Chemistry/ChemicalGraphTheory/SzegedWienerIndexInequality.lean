/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Combinatorics.SimpleGraph.SzegedWienerInequality

/-!
# Klavžar–Rajapakse–Gutman Szeged–Wiener theorem

Bridges `SimpleGraph.wienerIndex_le_szegedIndex` and
`SimpleGraph.szegedIndex_eq_wienerIndex_of_isTree` from `MathlibExt` to the chemistry graph
invariants `Domains.Chemistry.ChemicalGraphTheory.szegedIndexOfGraph` and
`MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector.wienerIndex`, while preserving
compatibility aliases `IsNonseparableVertexSet` and `IsBlockVertexSet` for
`SimpleGraph.BlockMetric.NoCut` and `SimpleGraph.IsBlockSet`.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

/-- **Nonseparable vertex set.** Compatibility alias for `SimpleGraph.BlockMetric.NoCut`: a set
$B$ of vertices of a simple graph $G$ is nonempty, induces a connected subgraph, and has no cut
vertex of its own (deleting any vertex leaves the induced subgraph preconnected, equivalently
connected whenever $B$ contains another vertex).

Source: R. Diestel, *Graph Theory*, 6th ed., Springer, 2025 (Section 3.1, p. 64) (not read;
unverified). -/
public abbrev IsNonseparableVertexSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  SimpleGraph.BlockMetric.NoCut G B

/-- **Block.** Compatibility alias for `SimpleGraph.IsBlockSet`: a maximal nonseparable vertex
set of a simple graph $G$.

Source: R. Diestel, *Graph Theory*, 6th ed., Springer, 2025 (Section 3.1, p. 64) (not read;
unverified). -/
public abbrev IsBlockVertexSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  SimpleGraph.IsBlockSet G B

section SzegedWienerBridge

private theorem szegedIndexOfGraph_eq_szegedIndex {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    szegedIndexOfGraph G = SimpleGraph.szegedIndex G := by
  classical
  have h1 : szegedIndexOfGraph G =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2),
        SimpleGraph.closerVertexCount G p.1 p.2 *
          SimpleGraph.closerVertexCount G p.2 p.1 := by
    rw [szegedIndexOfGraph, ← Finset.sum_product']
    simp_rw [Finset.sum_filter]
    rfl
  rw [h1, SimpleGraph.szegedIndex]
  refine Finset.sum_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact G.mem_edgeFinset.mpr hp.2.2
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_filter] at hp₁ hp₂
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hlt1 := hp₁.2.1
      have hlt2 := hp₂.2.1
      rw [h1, h2] at hlt1
      exact lt_asymm hlt1 hlt2
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeFinset.mp he
      rcases lt_trichotomy a b with hab | rfl | hba
      · refine ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hab, hadj⟩, rfl⟩
      · exact absurd rfl (G.ne_of_adj hadj)
      · refine ⟨(b, a), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            hba, hadj.symm⟩, Sym2.eq_swap⟩
  · intro _ _; rfl

private theorem domainWienerIndex_eq_wienerIndex {n : ℕ} (G : SimpleGraph (Fin n)) :
    wienerIndex G Finset.univ = SimpleGraph.wienerIndex G := by
  classical
  let S : Set (Fin n) := (Finset.univ : Finset (Fin n))
  let e : G.induce S ≃g G :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have hw1 : wienerIndex G Finset.univ =
      ∑ u : Fin n, ∑ v : Fin n, if u < v then G.dist u v else 0 := by
    unfold wienerIndex
    have h1 : ∀ u ∈ (Finset.univ : Finset (Fin n)).attach,
        (∑ v ∈ (Finset.univ : Finset (Fin n)).attach, if u.1 < v.1 then
          (G.induce S).dist ⟨u.1, Finset.mem_coe.2 u.2⟩
            ⟨v.1, Finset.mem_coe.2 v.2⟩ else 0) =
        ∑ v : Fin n, if u.1 < v then G.dist u.1 v else 0 := by
      intro u _
      have h2 :
          (∑ v ∈ (Finset.univ : Finset (Fin n)).attach, if u.1 < v.1 then
            (G.induce S).dist ⟨u.1, Finset.mem_coe.2 u.2⟩
              ⟨v.1, Finset.mem_coe.2 v.2⟩ else 0) =
          ∑ v ∈ (Finset.univ : Finset (Fin n)).attach,
            if u.1 < v.1 then G.dist u.1 v.1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · exact (e.dist_eq ⟨u.1, Finset.mem_coe.2 u.2⟩
            ⟨v.1, Finset.mem_coe.2 v.2⟩).symm
        · rfl
      rw [h2]
      exact Finset.sum_attach (Finset.univ : Finset (Fin n))
        fun v => if u.1 < v then G.dist u.1 v else 0
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_attach (Finset.univ : Finset (Fin n))
      fun u => ∑ v : Fin n, if u < v then G.dist u v else 0
  have hw2 : (∑ u : Fin n, ∑ v : Fin n, if u < v then G.dist u v else 0) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2),
        G.dist p.1 p.2 := by
    rw [Finset.sum_filter, ← Finset.sum_product']
  rw [hw1, hw2, SimpleGraph.wienerIndex]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Sym2 (Fin n)))
    (fun p => ¬ p.IsDiag)]
  have hdiag :
      (∑ p ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (fun p => ¬ ¬ p.IsDiag),
        p.lift ⟨G.dist, fun _ _ => G.dist_comm⟩) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_filter, not_not] at hp
    induction p using Sym2.ind with
    | _ a b =>
      have hab : a = b := by simpa using hp
      subst hab
      simp
  rw [hdiag, add_zero]
  refine Finset.sum_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ne_of_lt hp.2]⟩
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_filter] at hp₁ hp₂
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hlt1 := hp₁.2
      have hlt2 := hp₂.2
      rw [h1, h2] at hlt1
      exact lt_asymm hlt1 hlt2
  · intro q hq
    rw [Finset.mem_filter] at hq
    induction q using Sym2.ind with
    | _ a b =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · refine ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hab⟩, rfl⟩
      · exact absurd (by simp : s(a, a).IsDiag) hq.2
      · refine ⟨(b, a), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hba⟩,
          Sym2.eq_swap⟩
  · intro _ _; rfl

end SzegedWienerBridge

/-- **Klavžar–Rajapakse–Gutman Szeged–Wiener theorem.** Let $G$ be a finite connected simple
graph on the vertex set $\{0, \dots, n - 1\}$, so that $n \ge 1$, with path distance $d$. For an
edge $uv$ let $n_u(uv)$ be the number of vertices $w$ with $d(w, u) < d(w, v)$, so that vertices
at equal distance from $u$ and $v$ are counted in neither $n_u(uv)$ nor $n_v(uv)$. Then the
Szeged index $\operatorname{Sz}(G) = \sum_{uv \in E(G)} n_u(uv)\, n_v(uv)$ and the Wiener index
$W(G) = \sum_{\{x, y\}} d(x, y)$, the sum over unordered pairs of distinct vertices, satisfy
$\operatorname{Sz}(G) \ge W(G)$, with equality if and only if every block of $G$ is a complete
graph.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 11, p. 345), crediting the inequality to S. Klavžar, A. Rajapakse and I. Gutman (1996)
and the characterization of equality to A. A. Dobrynin and I. Gutman (1995). -/
public theorem wienerIndex_le_szegedIndexOfGraph (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected) :
    wienerIndex G Finset.univ ≤ szegedIndexOfGraph G ∧
      (szegedIndexOfGraph G = wienerIndex G Finset.univ ↔
        ∀ B : Set (Fin n), IsBlockVertexSet G B →
          ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) := by
  have h := SimpleGraph.wienerIndex_le_szegedIndex G hG
  rw [← domainWienerIndex_eq_wienerIndex, ← szegedIndexOfGraph_eq_szegedIndex] at h
  refine ⟨h.1, h.2.trans ?_⟩
  exact SimpleGraph.cliqueBlocks_iff_forall_isBlockSet_isClique

/-- **Szeged and Wiener indices agree on trees.** For every tree $T$ on the vertex set
$\{0, \dots, n - 1\}$, the Szeged index $\operatorname{Sz}(T)$ equals the Wiener index $W(T)$.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 2, p. 329). -/
public theorem szegedIndexOfGraph_eq_wienerIndex_of_isTree (n : ℕ)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    szegedIndexOfGraph T = wienerIndex T Finset.univ := by
  rw [szegedIndexOfGraph_eq_szegedIndex, domainWienerIndex_eq_wienerIndex]
  exact SimpleGraph.szegedIndex_eq_wienerIndex_of_isTree T hT

end WantedExt.Chemistry.ChemicalGraphTheory
