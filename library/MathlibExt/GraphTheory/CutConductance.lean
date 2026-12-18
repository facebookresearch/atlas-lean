/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Cut conductance and degree-preserving induced subgraphs

## Main results

`MathlibExt.GraphTheory.CutConductance.cutConductanceAndDegreePreservingInducedSubgraphs`
counts incident edges with loops counted once, identifies boundary degrees, and proves degree
preservation and the conductance inequality for completed induced subgraphs.

Sources: T. Saranurak and D. Wang, *Expander decomposition and pruning: faster, stronger, and
simpler*, Proc. SODA 2019, pp. 2616–2635, doi:10.1137/1.9781611975482.162, §1 with footnote 1
and Definition 3.1 in §3.1; arXiv:1812.08958v2.
-/

@[expose] public section

namespace WantedExt.GraphTheory.CutConductance

open EndpointMapMultigraph

private theorem degree_sum (G : FiniteMultigraph) (v : G.Vertex) :
    G.degree v = ∑ e : G.Edge, if G.end₁ e = v ∨ G.end₂ e = v then (1 : ℝ) else 0 := by
  classical
  unfold FiniteMultigraph.degree weightedDegree
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : G.end₁ e = G.end₂ e <;>
    by_cases h₁ : G.end₁ e = v <;> by_cases h₂ : G.end₂ e = v <;>
    simp_all [FiniteMultigraph.loopOnceWeight]
  norm_num

private theorem degree_card (G : FiniteMultigraph) (v : G.Vertex) :
    G.degree v = ((incident G.end₁ G.end₂ v Finset.univ).card : ℝ) := by
  classical
  rw [degree_sum, Finset.sum_boole]
  apply congrArg (fun s : Finset G.Edge => (s.card : ℝ))
  ext e
  simp [incident]

private theorem induced_degree_sum (G : FiniteMultigraph) (S : Finset G.Vertex)
    (v : G.Vertex) (hv : v ∈ S) :
    (G.induce S).degree ⟨v, hv⟩ = ∑ e : G.Edge,
      if G.end₁ e ∈ S ∧ G.end₂ e ∈ S then
        (if G.end₁ e = v ∨ G.end₂ e = v then (1 : ℝ) else 0) else 0 := by
  classical
  erw [degree_sum]
  simp only [FiniteMultigraph.induce, Subtype.mk.injEq]
  change (∑ e : {e : G.Edge // G.end₁ e ∈ S ∧ G.end₂ e ∈ S},
    if G.end₁ e.val = v ∨ G.end₂ e.val = v then (1 : ℝ) else 0) = _
  rw [← Finset.sum_subtype (Finset.univ.filter fun e => G.end₁ e ∈ S ∧ G.end₂ e ∈ S)
    (by simp) (fun e => if G.end₁ e = v ∨ G.end₂ e = v then (1 : ℝ) else 0)]
  rw [Finset.sum_filter]

private theorem boundary_identity (G : FiniteMultigraph) (S : Finset G.Vertex)
    (v : G.Vertex) (hv : v ∈ S) :
    (G.boundaryDegree S v : ℝ) = G.degree v - (G.induce S).degree ⟨v, hv⟩ := by
  classical
  erw [degree_sum, induced_degree_sum]
  have hb : (G.boundaryDegree S v : ℝ) = ∑ e : G.Edge,
      if (G.end₁ e ∈ S) ≠ (G.end₂ e ∈ S) then
        (if G.end₁ e = v ∨ G.end₂ e = v then (1 : ℝ) else 0) else 0 := by
    unfold FiniteMultigraph.boundaryDegree
    rw [incident, ← Finset.sum_boole]
    simp only [Finset.sum_filter, cut]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h₁ : G.end₁ e ∈ S <;> by_cases h₂ : G.end₂ e ∈ S <;> simp [h₁, h₂]
  rw [hb, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h₁ : G.end₁ e = v <;> by_cases h₂ : G.end₂ e = v <;>
    by_cases hs₁ : G.end₁ e ∈ S <;> by_cases hs₂ : G.end₂ e ∈ S <;>
    simp_all

private theorem completed_degree (G : FiniteMultigraph) (S : Finset G.Vertex)
    (v : (G.induce S).Vertex) :
    (G.degreePreservingInduce S).degree v =
      (G.induce S).degree v + (G.boundaryDegree S v.val : ℝ) := by
  classical
  erw [degree_sum (G.degreePreservingInduce S) v, degree_sum (G.induce S) v]
  change (∑ e : (G.induce S).Edge ⊕
    (Σ w : {w : G.Vertex // w ∈ S}, Fin (G.boundaryDegree S w.val)),
    if Sum.elim (G.induce S).end₁ (fun p => p.1) e = v ∨
      Sum.elim (G.induce S).end₂ (fun p => p.1) e = v then (1 : ℝ) else 0) = _
  rw [Fintype.sum_sum_type]
  dsimp only [FiniteMultigraph.induce] at v ⊢
  simp only [Sum.elim_inl, Sum.elim_inr, or_self]
  congr 1
  rw [Fintype.sum_sigma]
  simp [Finset.sum_ite_eq']

private theorem cut_sum (G : FiniteMultigraph) (S : Finset G.Vertex) :
    (G.cutSize S : ℝ) = ∑ e : G.Edge,
      if (G.end₁ e ∈ S) ≠ (G.end₂ e ∈ S) then (1 : ℝ) else 0 := by
  classical
  rw [Finset.sum_boole]
  apply congrArg (fun s : Finset G.Edge => (s.card : ℝ))
  ext e
  simp

private theorem volume_sum (G : FiniteMultigraph) (S : Finset G.Vertex) :
    G.volume S = ∑ e : G.Edge, ∑ v ∈ S,
      if G.end₁ e = v ∨ G.end₂ e = v then (1 : ℝ) else 0 := by
  classical
  change (∑ v ∈ S, G.degree v) = _
  simp_rw [degree_sum]
  rw [Finset.sum_comm]

private theorem cut_le_volume (G : FiniteMultigraph) (S : Finset G.Vertex) :
    (G.cutSize S : ℝ) ≤ G.volume S := by
  classical
  rw [cut_sum, volume_sum]
  apply Finset.sum_le_sum
  intro e _
  have hn : ∀ v ∈ S, (0 : ℝ) ≤ if G.end₁ e = v ∨ G.end₂ e = v then 1 else 0 :=
    fun v _ => by split_ifs <;> norm_num
  by_cases h : (G.end₁ e ∈ S) ≠ (G.end₂ e ∈ S)
  · rw [ite_eq_left h]
    by_cases h₁ : G.end₁ e ∈ S
    · simpa using Finset.single_le_sum hn h₁
    · have h₂ : G.end₂ e ∈ S := by tauto
      simpa using Finset.single_le_sum hn h₂
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg hn

private theorem cut_complement (G : FiniteMultigraph) (S : Finset G.Vertex) :
    G.cutSize (Finset.univ \ S) = G.cutSize S := by
  classical
  unfold FiniteMultigraph.cutSize
  congr 1
  ext e
  simp only [mem_cut, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

private theorem cut_conductance_le_one (G : FiniteMultigraph) (S : Finset G.Vertex)
    (hS : G.IsAdmissibleCut S) : G.cutConductance S hS ≤ 1 := by
  unfold FiniteMultigraph.cutConductance
  apply (div_le_one (lt_min hS.1 hS.2)).2
  apply le_min (cut_le_volume G S)
  rw [← cut_complement G S]
  exact cut_le_volume G (Finset.univ \ S)

private theorem conductance_le_cut (G : FiniteMultigraph) (S : Finset G.Vertex)
    (hS : G.IsAdmissibleCut S) : G.conductance ≤ G.cutConductance S hS := by
  classical
  let cuts := (Finset.univ : Finset (Finset G.Vertex)).filter G.IsAdmissibleCut
  let values := cuts.attach.image fun T =>
    G.cutConductance T.val (Finset.mem_filter.mp T.property).2
  have hm : G.cutConductance S hS ∈ values := by
    apply Finset.mem_image.mpr
    exact ⟨⟨S, by simp [cuts, hS]⟩, Finset.mem_attach _ _, rfl⟩
  have hn : values.Nonempty := ⟨_, hm⟩
  change (if h : values.Nonempty then values.min' h else 1) ≤ _
  rw [dite_eq_left hn]
  exact Finset.min'_le values _ hm

private theorem conductance_cases (G : FiniteMultigraph) :
    G.conductance = 1 ∨ ∃ (S : Finset G.Vertex) (hS : G.IsAdmissibleCut S),
      G.conductance = G.cutConductance S hS := by
  classical
  let cuts := (Finset.univ : Finset (Finset G.Vertex)).filter G.IsAdmissibleCut
  let values := cuts.attach.image fun T =>
    G.cutConductance T.val (Finset.mem_filter.mp T.property).2
  by_cases hn : values.Nonempty
  · obtain ⟨S, _, h⟩ := Finset.mem_image.mp (Finset.min'_mem values hn)
    right
    refine ⟨S.val, (Finset.mem_filter.mp S.property).2, ?_⟩
    change (if h : values.Nonempty then values.min' h else 1) = _
    rw [dite_eq_left hn]
    exact h.symm
  · left
    change (if h : values.Nonempty then values.min' h else 1) = 1
    rw [dite_eq_right hn]

private theorem conductance_le_one (G : FiniteMultigraph) : G.conductance ≤ 1 := by
  rcases conductance_cases G with h | ⟨S, hS, h⟩
  · exact le_of_eq h
  · rw [h]
    exact cut_conductance_le_one G S hS

private theorem completed_cut (G : FiniteMultigraph) (S : Finset G.Vertex)
    (T : Finset (G.induce S).Vertex) :
    ((G.degreePreservingInduce S).cutSize T : ℝ) = ((G.induce S).cutSize T : ℝ) := by
  classical
  erw [cut_sum (G.degreePreservingInduce S) T, cut_sum (G.induce S) T]
  change (∑ e : (G.induce S).Edge ⊕
    (Σ w : {w : G.Vertex // w ∈ S}, Fin (G.boundaryDegree S w.val)),
    if (Sum.elim (G.induce S).end₁ (fun p => p.1) e ∈ T) ≠
      (Sum.elim (G.induce S).end₂ (fun p => p.1) e ∈ T) then (1 : ℝ) else 0) = _
  rw [Fintype.sum_sum_type]
  dsimp only [FiniteMultigraph.induce] at T ⊢
  simp

private theorem completed_volume (G : FiniteMultigraph) (S : Finset G.Vertex)
    (T : Finset (G.induce S).Vertex) :
    (G.induce S).volume T ≤ (G.degreePreservingInduce S).volume T := by
  classical
  change (∑ v ∈ T, (G.induce S).degree v) ≤
    ∑ v ∈ T, (G.degreePreservingInduce S).degree v
  apply Finset.sum_le_sum
  intro v _
  erw [completed_degree G S v]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

private theorem completed_conductance (G : FiniteMultigraph) (S : Finset G.Vertex) :
    (G.degreePreservingInduce S).conductance ≤ (G.induce S).conductance := by
  classical
  rcases conductance_cases (G.induce S) with h | ⟨T, hT, h⟩
  · rw [h]
    exact conductance_le_one _
  · have hc : (G.degreePreservingInduce S).IsAdmissibleCut T :=
      ⟨lt_of_lt_of_le hT.1 (completed_volume G S T),
        lt_of_lt_of_le hT.2 (completed_volume G S (Finset.univ \ T))⟩
    rw [h]
    apply le_trans (conductance_le_cut (G.degreePreservingInduce S) T hc)
    unfold FiniteMultigraph.cutConductance
    erw [completed_cut G S T]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (lt_min hT.1 hT.2)
      (min_le_min (completed_volume G S T) (completed_volume G S (Finset.univ \ T)))

/-- **Cut conductance and degree-preserving induced subgraphs.** For every finite multigraph `G`:
* every vertex `v` has degree equal to the number of edges incident to `v`, a self-loop counted
  once;
* for every vertex set `S` and `v ∈ S`, writing `deg_G(v)` for the degree of `v` in `G` and
  `deg_{G[S]}(v)` for its degree in the induced graph `G[S]`,
  `boundaryDegree S v = deg_G(v) - deg_{G[S]}(v)`;
* for every vertex set `S` and `v ∈ S`, the degree of `v` in the degree-preserving induced graph
  `G{S}` equals `deg_G(v)`;
* for every vertex set `S`, the conductance of `G{S}` is at most that of `G[S]`.

Sources: T. Saranurak and D. Wang, *Expander decomposition and pruning: faster, stronger, and
simpler*, Proc. SODA 2019, pp. 2616–2635, doi:10.1137/1.9781611975482.162, §1 with footnote 1
and Definition 3.1 in §3.1; arXiv:1812.08958v2. -/
public theorem cutConductanceAndDegreePreservingInducedSubgraphs
    (G : FiniteMultigraph) :
    (∀ v : G.Vertex, G.degree v =
      ((EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ).card : ℝ)) ∧
    (∀ (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S),
      (G.boundaryDegree S v : ℝ) = G.degree v - (G.induce S).degree ⟨v, hv⟩) ∧
    (∀ (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S),
      (G.degreePreservingInduce S).degree ⟨v, hv⟩ = G.degree v) ∧
    (∀ S : Finset G.Vertex,
      (G.degreePreservingInduce S).conductance ≤ (G.induce S).conductance)
    := by
  refine ⟨degree_card G, boundary_identity G, ?_, completed_conductance G⟩
  intro S v hv
  erw [completed_degree G S ⟨v, hv⟩, boundary_identity G S v hv]
  linarith

end WantedExt.GraphTheory.CutConductance

namespace MathlibExt.GraphTheory.CutConductance

export WantedExt.GraphTheory.CutConductance (cutConductanceAndDegreePreservingInducedSubgraphs)

end MathlibExt.GraphTheory.CutConductance
