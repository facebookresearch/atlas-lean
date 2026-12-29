/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Reduction.Edges

/-!
# The emitted instance is the guarded join

For a well-formed monotone 3-SAT instance, the emitted edge list consists exactly of the edges
of the guarded join of 53 copies of the formula graph, each listed once with its guard or
guarded end first, under the numbering `vertexEquiv`. Hence the emitted instance is well formed
and its graph is isomorphic to the guarded join.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

open Cslib.Logic.LegacyPL Internal.Gadget
open MonotoneThreeSat (MonotoneThreeSatInstance)

namespace Internal.Reduction

/-- A monotone 3-SAT instance is well formed exactly when it has no bad clause. -/
theorem countP_badClause (i : MonotoneThreeSatInstance) :
    i.2.countP (badClause i.1) = 0 ↔ MonotoneThreeSat.WellFormed i := by
  have hc (c : CNFClause) : badClause i.1 c = false ↔ c.length = 3 ∧ (∀ l ∈ c, l.1 < i.1) ∧
      ((∀ l ∈ c, l.2 = true) ∨ (∀ l ∈ c, l.2 = false)) := by
    simp only [badClause, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq, decide_eq_false_iff_not, List.countP_pos_iff, not_exists, not_and,
      Bool.not_eq_true', Bool.not_eq_false]
    constructor
    · rintro ⟨⟨h3, hv⟩, hs⟩
      refine ⟨h3, fun l hl => by simpa using hv l hl, ?_⟩
      rcases hs with hs | hs
      · exact .inr fun l hl => by simpa using hs l hl
      · exact .inl fun l hl => by simpa using hs l hl
    · rintro ⟨h3, hv, hs⟩
      refine ⟨⟨h3, fun l hl => by simpa using hv l hl⟩, ?_⟩
      rcases hs with hs | hs
      · exact .inr fun l hl => by simp [hs l hl]
      · exact .inl fun l hl => by simp [hs l hl]
  rw [List.countP_eq_zero]
  exact ⟨fun h c hc' => (hc c).mp (by simpa using h c hc'),
    fun h c hc' => by simpa using (hc c).mpr (h c hc')⟩

/-- A formula whose clauses all have three literals is its own clause list. -/
private theorem clauses_of_length {φ : CNF} (h : ∀ c ∈ φ, c.length = 3) : clauses φ = φ := by
  unfold clauses
  split_ifs with hm
  · simpa using h [] hm
  · rfl

/-- Every edge of the guarded join is oriented one way or the other. -/
private theorem oriented_of_adj {φ : CNF} {x y : (Fin 53 × PhiVertex φ) ⊕ Fin 4}
    (h : (guardedJoin (Bphi φ) (guardedPhi φ) 53).Adj x y) : Oriented x y ∨ Oriented y x := by
  rcases x with ⟨c, a | u⟩ | g <;> rcases y with ⟨c', a' | u'⟩ | g'
  all_goals first
    | exact Or.inl trivial
    | exact Or.inr trivial
    | exact False.elim h
    | exact False.elim h.2

/-- The instance emitted for a well-formed monotone 3-SAT instance is well formed. -/
theorem emit_wellFormed {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    WellFormed (emit i) := by
  have hw3 : ∀ c ∈ i.2, c.length = 3 := fun c hc => (hw c hc).1
  have hcl := clauses_of_length hw3
  have hg := (countP_badClause i).mpr hw
  simp only [emit, hg, ↓reduceIte]
  refine ⟨edges_nodup i.2 hw3, fun e he => ?_⟩
  obtain ⟨x, y, ho, ha, h1, h2⟩ := (mem_edges_iff i.2 hw3 e.1 e.2).mp he
  have hL : (clauses i.2).length = i.2.length := by rw [hcl]
  have hlt (z : (Fin 53 × PhiVertex i.2) ⊕ Fin 4) :
      ((vertexEquiv (clauses i.2).length z : ℕ)) < size i.2 := by
    have := (vertexEquiv (clauses i.2).length z).isLt
    unfold size
    omega
  refine ⟨by rw [h1]; exact hlt x, by rw [h2]; exact hlt y, fun h => ha.ne ?_, fun hr => ?_⟩
  · exact (vertexEquiv _).injective (Fin.ext (h1.symm.trans (h.trans h2)))
  · obtain ⟨x', y', ho', -, h1', h2'⟩ := (mem_edges_iff i.2 hw3 e.2 e.1).mp hr
    have hx : y = x' := (vertexEquiv _).injective (Fin.ext (h2.symm.trans h1'))
    have hy : x = y' := (vertexEquiv _).injective (Fin.ext (h1.symm.trans h2'))
    subst hx hy
    rcases x with ⟨c, a | u⟩ | g <;> rcases y with ⟨c', a' | u'⟩ | g' <;>
      simp [Oriented] at ho ho'

/-- The graph of the instance emitted for a well-formed monotone 3-SAT instance is the guarded
join of 53 copies of its formula graph. -/
theorem emit_iso {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    Nonempty (Graph (emit i) ≃g guardedJoin (Bphi i.2) (guardedPhi i.2) 53) := by
  have hw3 : ∀ c ∈ i.2, c.length = 3 := fun c hc => (hw c hc).1
  have hcl := clauses_of_length hw3
  have hgood := (countP_badClause i).mpr hw
  have hsize : (emit i).1 = 53 * (1302 * (clauses i.2).length) + 4 := by
    simp only [emit, hgood, ↓reduceIte, hcl, size]
  have hedges : (emit i).2 = edges i.2 := by simp only [emit, hgood, ↓reduceIte]
  let e : Fin (emit i).1 ≃ (Fin 53 × PhiVertex i.2) ⊕ Fin 4 :=
    (finCongr hsize).trans (vertexEquiv (clauses i.2).length).symm
  have hval (z : Fin (emit i).1) : ((vertexEquiv (clauses i.2).length (e z) : ℕ)) = z := by
    simp [e]
  have key (p q : Fin (emit i).1) : ((p : ℕ), (q : ℕ)) ∈ (emit i).2 ↔
      Oriented (e p) (e q) ∧ (guardedJoin (Bphi i.2) (guardedPhi i.2) 53).Adj (e p) (e q) := by
    rw [hedges, mem_edges_iff i.2 hw3]
    constructor
    · rintro ⟨x, y, ho, ha, hp, hq⟩
      have hx : e p = x := (vertexEquiv _).injective (Fin.ext ((hval p).trans hp))
      have hy : e q = y := (vertexEquiv _).injective (Fin.ext ((hval q).trans hq))
      rw [hx, hy]
      exact ⟨ho, ha⟩
    · rintro ⟨ho, ha⟩
      exact ⟨e p, e q, ho, ha, (hval p).symm, (hval q).symm⟩
  refine ⟨⟨e, fun {a b} => ?_⟩⟩
  change _ ↔
    (SimpleGraph.fromRel fun u v : Fin (emit i).1 => ((u : ℕ), (v : ℕ)) ∈ (emit i).2).Adj a b
  rw [SimpleGraph.fromRel_adj]
  constructor
  · intro hadj
    refine ⟨fun h => hadj.ne (by rw [h]), ?_⟩
    rcases oriented_of_adj hadj with ho | ho
    · exact Or.inl ((key a b).mpr ⟨ho, hadj⟩)
    · exact Or.inr ((key b a).mpr ⟨ho, hadj.symm⟩)
  · rintro ⟨-, h | h⟩
    · exact ((key a b).mp h).2
    · exact ((key b a).mp h).2.symm

end Internal.Reduction

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
