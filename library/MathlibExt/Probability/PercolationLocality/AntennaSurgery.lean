/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ClusterProcedure

/-! # Attaching an isolated walk to an open cluster by finitely many bond changes -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation

/-- **Isolated antenna surgery.** Given a walk from the root $o$, one can change only bonds
touching that walk so that the new cluster consists exactly of the old cluster and the vertices
of the walk. No finiteness assumption on the old cluster is necessary.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem attach_isolated_walk {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    {o u : V} (w : G.Walk o u) (ω : Sym2 V → Bool) : ∃ η : Sym2 V → Bool,
    (∀ i ∉ touching G w.support.toFinset, η i = ω i) ∧
      gcluster G η o = gcluster G ω o ∪ (w.support.toFinset : Set V) := by
  classical
  let C := gcluster G ω o
  let P := w.support.toFinset
  let F := touching G P
  let η (i : Sym2 V) := if i ∈ w.edges then true else
    if i ∈ F ∧ ∃ z ∈ i, z ∉ C ∧ z ∈ P then false else ω i
  have hF {e : Sym2 V} (he : e ∈ w.edges) : e ∈ F := by
    let z := e.out.1
    have hz : z ∈ e := Sym2.out_fst_mem e
    exact mem_touching.mpr ⟨w.edges_subset_edgeSet he, z,
      List.mem_toFinset.mpr (Walk.mem_support_of_mem_edges he hz), hz⟩
  refine ⟨η, fun i hi => ?_, ?_⟩
  · have he : i ∉ w.edges := fun hh => hi (hF hh)
    simp only [η, he, ite_false, show i ∉ F from hi, false_and]
  have old {z : V} (hz : z ∈ C) : z ∈ gcluster G η o := by
    obtain ⟨a⟩ := hz
    refine ⟨a.transfer _ (fun e he => ?_)⟩
    have he' := a.edges_subset_edgeSet he
    induction e using Sym2.ind with | _ x y =>
      obtain ⟨⟨hω, hne⟩, hG⟩ := he'
      have hc (t : V) (ht : t ∈ s(x,y)) : t ∈ C :=
        a.reachable_of_mem_support a.start_mem_support (Walk.mem_support_of_mem_edges he ht)
      have hn : ¬(s(x,y) ∈ F ∧ ∃ t ∈ s(x,y), t ∉ C ∧ t ∈ P) := by
        rintro ⟨_,t,ht,hn,_⟩; exact hn (hc t ht)
      refine ⟨⟨?_, hne⟩, hG⟩
      change η s(x,y) = true
      change ω s(x,y) = true at hω
      by_cases h : s(x,y) ∈ w.edges
      · exact ite_eq_left h
      · exact (ite_eq_right h).trans ((ite_eq_right hn).trans hω)
  have onWalk (z : V) (hz : z ∈ P) : z ∈ gcluster G η o := by
    let walk := w.transfer (openSubgraph G η) (fun e he => by
      induction e using Sym2.ind with | _ x y =>
        have hG : G.Adj x y := w.edges_subset_edgeSet he
        exact ⟨⟨ite_eq_left he, hG.ne⟩, hG⟩)
    apply walk.reachable_of_mem_support walk.start_mem_support
    rw [Walk.support_transfer]; exact List.mem_toFinset.mp hz
  have step {x y : V} (h : (openSubgraph G η).Adj x y) (hx : x ∈ C ∨ x ∈ P) :
      y ∈ C ∨ y ∈ P := by
    obtain ⟨⟨hη,_⟩,hG⟩ := h
    by_cases he : s(x,y) ∈ w.edges
    · exact Or.inr (List.mem_toFinset.mpr (w.snd_mem_support_of_mem_edges he))
    change η s(x,y) = true at hη
    have hkeep : ¬(s(x,y) ∈ F ∧ ∃ t ∈ s(x,y), t ∉ C ∧ t ∈ P) := by
      intro hh
      have hz : η s(x,y) = false := (ite_eq_right he).trans (ite_eq_left hh)
      exact Bool.false_ne_true (hz.symm.trans hη)
    have ho : ω s(x,y) = true :=
      (show η s(x,y) = ω s(x,y) from (ite_eq_right he).trans (ite_eq_right hkeep)).symm.trans hη
    by_cases hc : x ∈ C
    · exact Or.inl (hc.trans (show (openSubgraph G ω).Adj x y from ⟨⟨ho,hG.ne⟩,hG⟩).reachable)
    · have hP := hx.resolve_left hc
      exact False.elim (hkeep ⟨mem_touching.mpr ⟨hG,x,hP,Sym2.mem_mk_left ..⟩,
        x, Sym2.mem_mk_left .., hc, hP⟩)
  ext z
  constructor
  · intro h
    change (openSubgraph G η).Reachable o z at h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl (self_mem_gcluster G ω o)
    | tail _ he ih => exact step he ih
  · exact fun h => h.elim old (onWalk z)

end MathlibExt.Probability.PercolationLocality
