/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import MathlibExt.Combinatorics.Digraph.SecondNeighborhood
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Hakimi's degree-constrained orientations

Assign each edge a distinct slot at one of its endpoints, then direct the edge out of that
endpoint. Hall's inequalities for sets of edges follow from the inequalities on their vertex
sets. Exact degrees require the additional equality of the total capacity and edge count.
-/

namespace SimpleGraph

open Finset Function Digraph.SecondNeighborhood

variable {V : Type*} {G : SimpleGraph V} {D : Digraph V}

private noncomputable def arcsEquiv (h : G.IsOrientation D.Adj) :
    (Σ v, ↥(outNeighborhood D v)) ≃ G.edgeSet := by
  let f : (Σ v, ↥(outNeighborhood D v)) → G.edgeSet :=
    fun ⟨v, w⟩ => ⟨s(v, w.val), h.1 _ _ w.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a, b, hab⟩ ⟨u, v, huv⟩ eq
    have same : s(a,b) = s(u,v) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rcases h.2 a b (h.1 a b hab) with yes | no
      · exact (yes.2 huv).elim
      · exact (no.2 hab).elim
  · rintro ⟨e, he⟩; induction e using Sym2.ind with
    | _ a b =>
      rcases h.2 a b he with ab | ba
      · exact ⟨⟨a, b, ab.1⟩, rfl⟩
      · exact ⟨⟨b, a, ba.1⟩, Subtype.ext Sym2.eq_swap⟩

private lemma total [Fintype V] (h : G.IsOrientation D.Adj) :
    ∑ v, outDegree D v = G.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite G.edgeSet
  simpa only [Fintype.card_sigma, Set.fintypeCard_eq_ncard, outDegree] using
    Fintype.card_congr (arcsEquiv h)

private lemma internal_edges_le [Finite V] (h : G.IsOrientation D.Adj) (S : Finset V) :
    (G.induce (S : Set V)).edgeSet.ncard ≤ ∑ v ∈ S, outDegree D v := by
  classical
  let := Fintype.ofFinite V
  let T : Digraph S := ⟨fun a b => D.Adj a.val b.val⟩
  have ho : (G.induce (S : Set V)).IsOrientation T.Adj :=
    ⟨fun _ _ h' => h.1 _ _ h', fun _ _ h' => h.2 _ _ h'⟩
  rw [← total ho]
  conv_rhs => rw [← sum_coe_sort]
  apply sum_le_sum; intro v _
  let f : outNeighborhood T v ↪ outNeighborhood D v.val :=
    ⟨fun w => ⟨w.val.val, w.property⟩, fun _ _ h' =>
      Subtype.ext (Subtype.ext (congrArg (fun y : outNeighborhood D v.val => y.val) h'))⟩
  simpa only [Set.fintypeCard_eq_ncard, outDegree] using Fintype.card_le_of_embedding f

private lemma slots [Finite V] (b : V → ℕ)
    (bound : ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard ≤ ∑ v ∈ S, b v) :
    ∃ f : G.edgeSet ↪ (Σ v, Fin (b v)), ∀ e, (f e).1 ∈ e.val := by
  classical
  let := Fintype.ofFinite V
  let t (e : G.edgeSet) : Finset (Σ v, Fin (b v)) := e.val.toFinset.sigma fun _ => univ
  have hall (F : Finset G.edgeSet) : F.card ≤ (F.biUnion t).card := by
    let S := F.biUnion fun e => e.val.toFinset
    have hs : F.biUnion t = S.sigma fun _ => univ := by ext; simp [t, S]
    have sub : F.card ≤ (G.edgeFinset.filter fun e => e.toFinset ⊆ S).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro e he
      exact mem_filter.mpr ⟨mem_edgeFinset.mpr e.property, fun _ hv => mem_biUnion.mpr ⟨e, he, hv⟩⟩
    rw [G.card_filter_edgeFinset_toFinset_subset, edgeFinset_card, Set.fintypeCard_eq_ncard] at sub
    rw [hs, card_sigma]; simpa using sub.trans (bound S)
  obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  exact ⟨⟨f, inj⟩, fun e => by simpa [t] using mem e⟩

private lemma orient_slots (b : V → ℕ) (f : G.edgeSet ↪ (Σ v, Fin (b v)))
    (mem : ∀ e, (f e).1 ∈ e.val) :
    ∃ D : Digraph V, G.IsOrientation D.Adj ∧ ∀ v, outDegree D v ≤ b v := by
  classical
  let D : Digraph V := ⟨fun u v => ∃ h : G.Adj u v, (f ⟨s(u,v), h⟩).1 = u⟩
  refine ⟨D, ⟨fun _ _ h => h.choose, ?_⟩, ?_⟩
  · intro u v h
    let e : G.edgeSet := ⟨s(u,v), h⟩
    have rev : (⟨s(v,u), h.symm⟩ : G.edgeSet) = e := Subtype.ext Sym2.eq_swap
    have uv : D.Adj u v ↔ (f e).1 = u := ⟨fun he => he.choose_spec, fun he => ⟨h, he⟩⟩
    have vu : D.Adj v u ↔ (f e).1 = v := by
      change (∃ h' : G.Adj v u, (f ⟨s(v,u), h'⟩).1 = v) ↔ _
      constructor
      · rintro ⟨_, he⟩; simpa only [rev] using he
      · exact fun he => ⟨h.symm, rev ▸ he⟩
    rw [uv, vu]; rcases Sym2.mem_iff.mp (mem e) with hu | hv
    · exact Or.inl ⟨hu, fun hh => h.ne (hu.symm.trans hh)⟩
    · exact Or.inr ⟨hv, fun hh => h.ne (hh.symm.trans hv)⟩
  · intro v
    let E (w : outNeighborhood D v) : G.edgeSet := ⟨s(v, w.val), w.property.choose⟩
    have hv (w : outNeighborhood D v) : (f (E w)).1 = v := w.property.choose_spec
    let g (w : outNeighborhood D v) : Fin (b v) := (f (E w)).2.cast (congrArg b (hv w))
    have hinj : Injective g := by
      intro x y heq
      have val : (f (E x)).2.val = (f (E y)).2.val := congrArg Fin.val heq
      have eq : f (E x) = f (E y) := by
        have hx := hv x; have hy := hv y
        generalize f (E x) = a at hx val ⊢; generalize f (E y) = c at hy val ⊢
        obtain ⟨i, a⟩ := a; obtain ⟨j, c⟩ := c; dsimp at hx hy; subst i; subst j
        exact congrArg (Sigma.mk v) (Fin.ext val)
      exact Subtype.ext (Sym2.congr_right.mp (congrArg Subtype.val (f.injective eq)))
    have := Finite.of_injective g hinj
    let := Fintype.ofFinite (outNeighborhood D v)
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin, outDegree] using
      Fintype.card_le_of_injective g hinj

/-- **Orientations with vertexwise outdegree bounds.** A finite simple graph admits an
orientation with outdegree at most $b(v)$ at every vertex exactly when every vertex set $S$
induces at most $\sum_{v\in S}b(v)$ edges.

Sources:
- Y. Disser and J. Matuschke, *Degree-constrained orientations of embedded graphs*,
  [§1, p. 4](https://www2.mathematik.tu-darmstadt.de/~disser/pdfs/DisserMatuschke16.pdf#page=4),
  attribute the one-sided criteria to Hakimi.
- A. Bernáth and H. Bruhn, *Degree constrained orientations in countable graphs*,
  [Theorem 1, p. 2](http://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_15/PDF/v15i1r122.pdf#page=2),
  state the more general finite two-sided criterion of Frank and Gyárfás. Taking the lower bound
  zero and reversing the arcs gives this upper-outdegree criterion. -/
public theorem exists_orientation_outDegree_le_iff [Finite V] (G : SimpleGraph V) (b : V → ℕ) :
    (∃ D : Digraph V, G.IsOrientation D.Adj ∧ ∀ v, outDegree D v ≤ b v) ↔
      ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard ≤ ∑ v ∈ S, b v := by
  constructor
  · rintro ⟨D, h, hb⟩ S
    exact (internal_edges_le h S).trans (sum_le_sum fun v _ => hb v)
  · intro bound; obtain ⟨f, hf⟩ := slots b bound
    exact orient_slots b f hf

/-- **Hakimi's prescribed outdegree theorem.** A finite simple graph has an orientation with
outdegree $b(v)$ at each labelled vertex $v$ if and only if the prescribed degrees sum to the
number of edges and every vertex set $S$ induces at most $\sum_{v\in S}b(v)$ edges.

Source: S. L. Hakimi, as stated in Y. Disser and J. Matuschke,
*Degree-constrained orientations of embedded graphs*,
[§1, “Degree-constrained orientations,” p. 4](https://www2.mathematik.tu-darmstadt.de/~disser/pdfs/DisserMatuschke16.pdf#page=4).
The cited statement uses indegrees; reversing every arc gives the outdegree form. -/
public theorem exists_orientation_outDegree_eq_iff [Fintype V] (G : SimpleGraph V) (b : V → ℕ) :
    (∃ D : Digraph V, G.IsOrientation D.Adj ∧ ∀ v, outDegree D v = b v) ↔
      (∑ v, b v) = G.edgeSet.ncard ∧
        ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard ≤ ∑ v ∈ S, b v := by
  constructor
  · rintro ⟨D, h, hb⟩; simp_rw [← hb]; exact ⟨total h, internal_edges_le h⟩
  · rintro ⟨sum, bound⟩
    obtain ⟨D, h, hb⟩ := (G.exists_orientation_outDegree_le_iff b).mpr bound
    exact ⟨D, h, fun v => (sum_eq_sum_iff_of_le (fun w _ => hb w)).mp
      ((total h).trans sum.symm) v (mem_univ v)⟩

end SimpleGraph
