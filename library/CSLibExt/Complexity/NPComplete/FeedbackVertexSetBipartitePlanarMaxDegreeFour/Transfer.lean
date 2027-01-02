/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Serialization
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Incidence
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cover
import MathlibExt.Combinatorics.Graph.FiveColorDrawing

/-!
# Correctness of a numbered instance

Transport the graph constraints and the feedback set along the numbering isomorphism.
The vertex count and the budget depend on the number of disks and links, not on how
they are numbered.
-/

open SimpleGraph Finset

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

open FeedbackVertexSet

private theorem move {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (D : Finset V)
    (h : (G.induce (↑Dᶜ : Set V)).IsAcyclic) :
    ∃ D' : Finset W, D'.card = D.card ∧ (H.induce (↑D'ᶜ : Set W)).IsAcyclic := by
  let T := D.map e.toEquiv.toEmbedding
  have hb : Set.BijOn e (↑Dᶜ : Set V) (↑Tᶜ : Set W) := by
    apply e.toEquiv.bijOn
    intro x
    simp [T]
  exact ⟨T, card_map _, (e.induce hb).isAcyclic_iff.mp h⟩

variable {m n : ℕ} (M : Matrix m n)

/-- The number of disks in the full board, including inactive clause positions. -/
public abbrev disks (m n : ℕ) : ℕ :=
  Fintype.card (Board.Node (Index m n × Var) (Index m n × Row))

/-- The deletion budget: three cuts per disk plus the ring and clique cover budget. -/
@[expose] public def limit (M : Matrix m n) : ℕ := 3 * disks m n + (board M).budget

private theorem bound_le : limit M ≤ 4 * disks m n := by
  have h : (∑ c, ((board M).last c).val) ≤ ∑ _ : Index m n × Row, (2 : ℕ) :=
    sum_le_sum fun i _ => Nat.le_of_lt_succ ((board M).last i).isLt
  simp only [limit, Board.budget, disks, Board.Node, Index, Var, Row, sum_const,
    card_univ, smul_eq_mul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at h ⊢
  omega

private theorem feasible {i : FeedbackVertexSetInstance}
    (e : Fan.graph (board M).wiring ≃g Graph i) (hk : i.2.2 = limit M) :
    FeedbackVertexSetFeasible i ↔ ∃ f, (board M).Sat f := by
  classical
  rw [(board M).cover_iff]
  constructor
  · rintro ⟨D, hd, h⟩
    obtain ⟨D', hc, ha⟩ := move e.symm D h
    obtain ⟨S, hs, hu⟩ := Fan.cover_of_feedback (k := (board M).budget)
      (board M).different (hc.le.trans (hd.trans hk.le)) ha
    exact ⟨S, hs, fun u v huv => hu ⟨(u, v), huv⟩⟩
  · rintro ⟨S, hs, hu⟩
    obtain ⟨D, hc, ha⟩ := Fan.feedback_of_cover (w := (board M).wiring) S
      (fun e => hu _ _ e.property)
    obtain ⟨D', hc', ha'⟩ := move e D ha
    exact ⟨D', by rw [hc', hc, hk]; exact Nat.add_le_add_left hs _, ha'⟩

open Classical in
/-- A serialization of the links of a nonempty rectangular board, with the specified budget,
satisfies the simple edge list, planarity, degree, bipartiteness and bound conditions. It has
a feedback set within its bound exactly when the board is satisfiable. -/
public theorem valid_pack (hm : 0 < m) (hn : 0 < n) {s : ℕ} {L : List (ℕ × ℕ)}
    (hl : Fan.Lists (board M).wiring s L) :
    let i := Fan.pack s (limit M) L
    ((FeedbackVertexSet.WellFormed i ∧ (Graph i).IsPlanar ∧ ∀ v, (Graph i).degree v ≤ 4) ∧
      (Graph i).IsBipartite ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧
      (FeedbackVertexSetFeasible i ↔ ∃ f, (board M).Sat f) := by
  obtain ⟨hw, ⟨e⟩⟩ := hl.correct (board M).different (limit M)
  refine ⟨⟨⟨hw, FiveColor.planar_of_injective_hom (planar M) e.symm.toHom e.symm.injective,
    fun v => ?_⟩, Colorable.of_hom e.symm.toHom (Fan.bipartite _), ?_, ?_⟩,
    feasible M e rfl⟩
  · rw [← e.symm.degree_eq]
    exact Fan.degree_le ((board M).exclusive (unique M)) _
  · have h : 0 < disks m n := by
      let z : Index m n := (⟨0, hm⟩, ⟨0, hn⟩)
      exact Fintype.card_pos_iff.mpr ⟨Sum.inr ((z, 0), 0)⟩
    change 0 < limit M
    unfold limit
    omega
  · obtain ⟨f, _, _⟩ := hl
    have hc := Fintype.card_congr f
    rw [Fintype.card_fin] at hc
    change limit M ≤ s + L.length
    have hs : disks m n * 11 = s := by simpa [Fan.Site, disks] using hc
    have := bound_le M
    omega

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
