/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeDominatingSetDefs
public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingDefs
public import MathlibExt.Combinatorics.Matching.EdgeDomination

/-!
# Edge domination and minimum maximal matching on the same encoded graph

Identify each well-formed input edge record with one unordered edge. No reordering of a
certificate is assumed: the backwards conversion filters the original input list. The
matching language separately restricts its numerical bound, so the equivalence concerns
the feasibility predicates, not unconditional equality of the bitstring languages.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet

open SimpleGraph MinimumMaximalMatching

private abbrev Record (i : EdgeDominatingSetInstance) := {p : ℕ × ℕ // p ∈ i.2.1}

private def recordEdge {i : EdgeDominatingSetInstance} (hi : WellFormed i) (d : Record i) :
    Sym2 (Fin i.1) := s(⟨d.val.1, (hi.2 _ d.property).1⟩, ⟨d.val.2, (hi.2 _ d.property).2.1⟩)

private theorem graph_adj (i : EdgeDominatingSetInstance) (a b : Fin i.1) :
    (Graph i).Adj a b ↔ a ≠ b ∧ ((a.val,b.val) ∈ i.2.1 ∨ (b.val,a.val) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj (fun (x y : Fin i.1) => (x.val,y.val) ∈ i.2.1) a b

private theorem record_mem {i : EdgeDominatingSetInstance} (hi : WellFormed i) (d : Record i) :
    recordEdge hi d ∈ (Graph i).edgeSet := by
  unfold recordEdge
  rw [SimpleGraph.mem_edgeSet, graph_adj]
  exact ⟨fun eq => (hi.2 _ d.property).2.2.1 (congrArg Fin.val eq), Or.inl d.property⟩

private theorem all_records {i : EdgeDominatingSetInstance} (hi : WellFormed i)
    (e : Sym2 (Fin i.1)) (he : e ∈ (Graph i).edgeSet) : ∃ d, recordEdge hi d = e := by
  obtain ⟨a,b⟩ := e
  rcases (graph_adj i a b).mp he with ⟨_, h | h⟩
  · exact ⟨⟨(a.val,b.val),h⟩, rfl⟩
  · exact ⟨⟨(b.val,a.val),h⟩, Sym2.eq_swap⟩

private theorem record_inj {i : EdgeDominatingSetInstance} (hi : WellFormed i) :
    Function.Injective (recordEdge hi) := by
  rintro ⟨⟨a,b⟩, h⟩ ⟨⟨c,d⟩, k⟩ eq
  rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · apply Subtype.ext; exact Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂)
  · have ad : a = d := congrArg Fin.val h₁
    have bc : b = c := congrArg Fin.val h₂
    subst d; subst c; exact ((hi.2 _ h).2.2.2 k).elim

private theorem record_incidence {i : EdgeDominatingSetInstance} (hi : WellFormed i)
    (d e : Record i) : (∃ v, v ∈ recordEdge hi d ∧ v ∈ recordEdge hi e) ↔
      d.val.1 = e.val.1 ∨ d.val.1 = e.val.2 ∨ d.val.2 = e.val.1 ∨ d.val.2 = e.val.2 := by
  simp only [recordEdge, Sym2.mem_iff, and_or_left, exists_or, or_and_right, exists_eq_left,
    Fin.mk.injEq]; tauto

private theorem to_family {i : EdgeDominatingSetInstance} (hi : WellFormed i)
    (feas : EdgeDominatingSetFeasible i) :
    ∃ F, (Graph i).IsEdgeDominatingFamily F ∧ F.card ≤ i.2.2 := by
  classical
  obtain ⟨D, sub, size, cover⟩ := feas
  let recOf (d : {p // p ∈ D}) : Record i := ⟨d.val, sub.subset d.property⟩
  let F := D.attach.toFinset.image (fun d => recordEdge hi (recOf d))
  have mem (d : {p // p ∈ D}) : recordEdge hi (recOf d) ∈ F :=
    Finset.mem_image.mpr ⟨d, by simp, rfl⟩
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro e he; obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
    exact record_mem hi _
  · rintro ⟨e, he⟩
    obtain ⟨r, rfl⟩ := all_records hi e he
    obtain ⟨d, hd, incident⟩ := cover r.val r.property
    let b := recOf ⟨d, hd⟩
    by_cases h : recordEdge hi b = recordEdge hi r
    · exact Or.inl (show recordEdge hi r ∈ F from h ▸ mem ⟨d, hd⟩)
    · exact Or.inr ⟨⟨recordEdge hi b, record_mem hi b⟩, mem ⟨d, hd⟩,
        lineGraph_adj_iff_exists.mpr ⟨fun eq => h (congrArg Subtype.val eq),
          (record_incidence hi b r).mpr incident⟩⟩
  · have le := Finset.card_image_le (f := fun d => recordEdge hi (recOf d))
      (s := D.attach.toFinset)
    exact le.trans (D.attach.toFinset_card_le.trans (by simpa using size))

private theorem from_family {i : EdgeDominatingSetInstance} (hi : WellFormed i)
    {F : Finset (Sym2 (Fin i.1))} (hf : (Graph i).IsEdgeDominatingFamily F)
    (size : F.card ≤ i.2.2) :
    EdgeDominatingSetFeasible i := by
  classical
  let keep (d : ℕ × ℕ) := ∃ hd : d ∈ i.2.1, recordEdge hi ⟨d, hd⟩ ∈ F
  let D := i.2.1.filter (fun d => decide (keep d))
  have sub : D.Sublist i.2.1 := List.filter_sublist ..
  have mD (d : Record i) : d.val ∈ D ↔ recordEdge hi d ∈ F := by simp [D, keep, d.property]
  let lift (d : {p // p ∈ D}) : Record i := ⟨d.val, sub.subset d.property⟩
  have inj : Function.Injective lift := fun _ _ h =>
    Subtype.ext (congrArg (fun p : Record i => p.val) h)
  refine ⟨D, sub, ?_, ?_⟩
  · have nodup := hi.1.sublist sub
    have le := Finset.card_le_card_of_injOn (s := D.attach.toFinset) (t := F)
      (fun d => recordEdge hi (lift d)) (fun d _ => (mD (lift d)).mp d.property)
      (((record_inj hi).comp inj).injOn)
    simpa [List.toFinset_card_of_nodup (List.nodup_attach.mpr nodup)] using le.trans size
  · intro e he
    let r : Record i := ⟨e, he⟩
    rcases hf.2 ⟨recordEdge hi r, record_mem hi r⟩ with fm | ⟨⟨f, fg⟩, fm, adj⟩
    · exact ⟨r.val, (mD r).mpr fm, Or.inl rfl⟩
    · obtain ⟨d, rfl⟩ := all_records hi f fg
      exact ⟨d.val, (mD d).mpr fm, (record_incidence hi d r).mp
        (lineGraph_adj_iff_exists.mp adj).2⟩

/-- **The same edge list and bound are feasible for both problems.** If the input lists
a simple graph with in-range endpoints and no duplicate undirected edges, its existing
edge-domination predicate is equivalent to its existing minimum-maximal-matching
predicate. This includes bound zero; the two decision languages impose different
well-formedness requirements on the numerical bound.

Source: Hols and Kratsch, [§1, first paragraph, p. 1](https://arxiv.org/pdf/1901.03582v1#page=1), for the
threshold equivalence. The bridge between the two explicit representations is proved here. -/
theorem feasible_iff_minimumMaximalMatching {i : EdgeDominatingSetInstance} (hi : WellFormed i) :
    EdgeDominatingSetFeasible i ↔ MinimumMaximalMatchingFeasible i := by
  constructor
  · intro hd
    obtain ⟨D, dom, sz⟩ := to_family hi hd
    obtain ⟨M, hm, le, incidence⟩ := dom.exists_maximal_matching
    exact ⟨M, hm, le.trans sz, incidence⟩
  · rintro ⟨M, hm, le, incidence⟩
    exact from_family hi (edgeSet_isEdgeDominatingFamily (hm.maximal_iff_incident.mpr incidence))
      (by rwa [← Set.ncard_eq_toFinset_card])

end MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet
