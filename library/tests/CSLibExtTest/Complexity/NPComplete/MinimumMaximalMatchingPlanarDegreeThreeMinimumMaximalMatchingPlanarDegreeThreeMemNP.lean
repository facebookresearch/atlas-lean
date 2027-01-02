/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThreeMinimumMaximalMatchingPlanarDegreeThreeMemNP
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for MINIMUM MAXIMAL MATCHING on planar graphs of maximum degree 3 in NP

Membership in NP gives one length bound and one polynomial-time verifier for all instances. The
tests apply them to `K₄`, which is planar and cubic and whose maximal matchings have two edges, and
to instances that each fail one of the conditions of the problem.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThreeMinimumMaximalMatchingPlanarDegreeThreeMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching
  (Graph MinimumMaximalMatchingInstance MinimumMaximalMatchingFeasible)
open MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThree

/-- The complete graph on four vertices with the bound `K`. -/
private abbrev four (K : ℕ) : MinimumMaximalMatchingInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], K)

/-- The complete graph on five vertices with the bound `2`. -/
private abbrev five : MinimumMaximalMatchingInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], 2)

/-- The star with the center `0` and four leaves, with the bound `1`. -/
private abbrev star : MinimumMaximalMatchingInstance := (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 1)

private theorem four_adj (K : ℕ) (a b : Fin 4) : (Graph (four K)).Adj a b ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem five_adj (a b : Fin 5) : (Graph five).Adj a b ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem star_adj (a b : Fin 5) : (Graph star).Adj a b ↔ a ≠ b ∧ (a = 0 ∨ b = 0) := by
  fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-! ### Feasible and infeasible bounds -/

/-- In a complete graph on four or five vertices the edges `{0, 1}` and `{2, 3}` form a maximal
matching. -/
private theorem feasible_of_complete {n : ℕ} {es : List (ℕ × ℕ)} (h₄ : 4 ≤ n) (h₅ : n ≤ 5)
    (h : ∀ a b : Fin n, a ≠ b → (Graph (n, es, 2)).Adj a b) :
    MinimumMaximalMatchingFeasible (n, es, 2) := by
  let M : (Graph (n, es, 2)).Subgraph :=
    { verts := {v | v.val < 4}
      Adj := fun a b => a ≠ b ∧ a.val / 2 = b.val / 2
      adj_sub := fun hab => h _ _ hab.1
      edge_vert := fun {a b} hab => by
        have h₁ := Fin.val_ne_of_ne hab.1
        have h₂ := hab.2
        have h₃ : b.val < n := b.isLt
        change a.val < 4
        omega
      symm := ⟨fun _ _ hab => ⟨hab.1.symm, hab.2.symm⟩⟩ }
  have partner (v : Fin n) (hv : v.val < 4) : ∃ w, M.Adj v w := by
    refine ⟨⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, by split <;> omega⟩,
      Fin.ne_of_val_ne ?_, ?_⟩ <;> dsimp only <;> split <;> omega
  refine ⟨M, fun v hv => ?_, ?_, fun u v huv _ => ?_⟩
  · obtain ⟨w, hw⟩ := partner v hv
    refine ⟨w, hw, fun u hu => Fin.ext ?_⟩
    have h₁ := Fin.val_ne_of_ne hw.1
    have h₂ := Fin.val_ne_of_ne hu.1
    have h₃ := hw.2
    have h₄ := hu.2
    omega
  · have sub : M.edgeSet ⊆ {s(⟨0, by omega⟩, ⟨1, by omega⟩), s(⟨2, by omega⟩, ⟨3, by omega⟩)} := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        intro hab
        rw [SimpleGraph.Subgraph.mem_edgeSet] at hab
        have h₁ := Fin.val_ne_of_ne hab.1
        have h₂ := hab.2
        have h₃ : a.val < n := a.isLt
        have h₄ : b.val < n := b.isLt
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]
        omega
    refine (Set.ncard_le_ncard sub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans ?_)
    rw [Set.ncard_singleton]
  · by_cases hu : u.val < 4
    · exact (partner u hu).imp fun _ => Or.inl
    · have h₁ := Fin.val_ne_of_ne huv.ne
      have h₂ : u.val < n := u.isLt
      have h₃ : v.val < n := v.isLt
      exact (partner v (by omega)).imp fun _ => Or.inr

/-- A single edge of `K₄` misses the edge between the other two vertices. -/
private theorem four_one_infeasible : ¬MinimumMaximalMatchingFeasible (four 1) := by
  rintro ⟨M, -, hcard, hmax⟩
  have one := (Set.ncard_le_one (Set.toFinite M.edgeSet)).1 hcard
  have hit (a b : Fin 4) (hab : a ≠ b) : ∃ c w, (c = a ∨ c = b) ∧ M.Adj c w := by
    by_cases h : M.Adj a b
    · exact ⟨a, b, .inl rfl, h⟩
    · obtain ⟨w, hw | hw⟩ := hmax a b ((four_adj 1 a b).2 hab) h
      exacts [⟨a, w, .inl rfl, hw⟩, ⟨b, w, .inr rfl, hw⟩]
  have others : ∀ a b : Fin 4, a ≠ b → ∃ c d, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b := by
    decide
  obtain ⟨a, b, -, hab⟩ := hit 0 1 (by decide)
  obtain ⟨c, d, hcd, hca, hcb, hda, hdb⟩ := others a b (M.adj_sub hab).ne
  obtain ⟨u, w, hu, huw⟩ := hit c d hcd
  have h := one s(u, w) huw s(a, b) hab
  rw [Sym2.eq_iff] at h
  rcases hu with rfl | rfl <;> rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> contradiction

/-- Each edge of the star contains the center, so one edge is a maximal matching. -/
private theorem star_feasible : MinimumMaximalMatchingFeasible star := by
  have h : (Graph star).Adj 0 1 := (star_adj 0 1).2 (by decide)
  refine ⟨(Graph star).subgraphOfAdj h, .subgraphOfAdj h, ?_, fun u v huv _ => ?_⟩
  · rw [SimpleGraph.edgeSet_subgraphOfAdj, Set.ncard_singleton]
  · rcases ((star_adj u v).1 huv).2 with rfl | rfl
    exacts [⟨1, .inl rfl⟩, ⟨1, .inr rfl⟩]

/-! ### The restriction to planar graphs of maximum degree 3 -/

open Classical in
private theorem degree_le_three (G : SimpleGraph (Fin 4)) (v : Fin 4) : G.degree v ≤ 3 := by
  have h := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at h
  omega

private theorem four_wellFormed {K : ℕ} (h₀ : 0 < K) (h₆ : K ≤ 6) : WellFormed (four K) :=
  ⟨⟨⟨by dsimp only; decide, by dsimp only; decide⟩, h₀, h₆⟩, CompleteGraphFour.k4Graph_isPlanar,
    degree_le_three _⟩

/-- The star is planar: the center is drawn at the origin and the leaves on a vertical line. -/
private theorem star_isPlanar : (Graph star).IsPlanar := by
  let f : Fin 5 → ℝ × ℝ := fun v => (if v = 0 then 0 else 1, v.val)
  have hf : Function.Injective f := fun a b h =>
    Fin.ext (Nat.cast_injective (R := ℝ) (congrArg Prod.snd h))
  have ray {a b : Fin 5} (hab : (Graph star).Adj a b) {p : ℝ × ℝ}
      (hp : p ∈ SimpleGraph.Segment (f a) (f b)) :
      ∃ m : Fin 5, ({a, b} : Set (Fin 5)) = {0, m} ∧ ∃ r : ℝ, p.1 = r ∧ p.2 = r * m.val := by
    obtain ⟨s, -, -, hx, hy⟩ := hp
    obtain ⟨hne, rfl | rfl⟩ := (star_adj a b).1 hab
    · refine ⟨b, rfl, s, ?_, ?_⟩
      · simpa [f, hne.symm] using hx
      · simpa [f] using hy
    · refine ⟨a, Set.pair_comm _ _, 1 - s, ?_, ?_⟩
      · rw [hx]
        simp only [f, ite_eq_right hne, ite_true]
        ring
      · rw [hy]
        simp only [f, Fin.val_zero, Nat.cast_zero]
        ring
  refine Or.inr ⟨f, hf, fun v w h e => h.ne (hf e), ?_⟩
  rintro a b c d hab hcd hne p ⟨h₁, h₂⟩
  obtain ⟨m, e₁, r, hx, hy⟩ := ray hab h₁
  obtain ⟨k, e₂, s, hx', hy'⟩ := ray hcd h₂
  have hmk : (m.val : ℝ) - k.val ≠ 0 := by
    intro h
    have : m = k := Fin.ext (by exact_mod_cast sub_eq_zero.1 h)
    exact hne (by rw [e₁, e₂, this])
  obtain rfl : r = s := hx.symm.trans hx'
  have hr : r = 0 := by
    have h : r * ((m.val : ℝ) - k.val) = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_right hmk
  have hp : f 0 = p := Prod.ext (by simp [f, hx, hr]) (by simp [f, hy, hr])
  rw [← Set.image_pair, ← Set.image_pair, e₁, e₂]
  exact ⟨⟨0, by simp, hp⟩, ⟨0, by simp, hp⟩⟩

/-- The center of the star has degree 4. -/
private theorem star_not_wellFormed : ¬WellFormed star := by
  classical
  intro h
  have sub : ({1, 2, 3, 4} : Finset (Fin 5)) ⊆ (Graph star).neighborFinset 0 := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset, star_adj]
    exact ⟨by rintro rfl; revert hv; decide, .inl rfl⟩
  have hd := Finset.card_le_card sub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hd
  have h₃ := h.2.2 0
  have h₄ : ({1, 2, 3, 4} : Finset (Fin 5)).card = 4 := by decide
  have h₅ : (Graph star).degree 0 ≤ 3 := by convert h₃
  omega

/-- `K₅` has more edges than a planar graph on five vertices can have. -/
private theorem five_not_isPlanar : ¬(Graph five).IsPlanar := by
  intro h
  have e : Graph five = (⊤ : SimpleGraph (Fin 5)) := by
    ext a b
    rw [five_adj, SimpleGraph.top_adj]
  rw [e] at h
  have := (SimpleGraph.IsPlanar.degree_sum_bounds _ h (by simp)).1
  simp at this

/-! ### The verifier -/

/-- Some certificate within the length bound `p` makes the verifier `V` accept `x`. -/
private def Certified (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) (x : List Bool) :
    Prop :=
  ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true

/-- One verifier and one length bound serve all instances. -/
private theorem exists_verifier : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    IsPolyTime V ∧ (∀ i : MinimumMaximalMatchingInstance,
      Certified p V (bitEncode i) ↔ WellFormed i ∧ MinimumMaximalMatchingFeasible i) ∧
    ∀ x, bitDecode (α := MinimumMaximalMatchingInstance) x = none → ¬Certified p V x := by
  obtain ⟨p, V, hV, h⟩ := minimumMaximalMatchingPlanarDegreeThree_mem_NP
  refine ⟨p, V, hV, fun i => (h _).symm.trans ?_, fun x hx hc => ?_⟩
  · simp [minimumMaximalMatchingPlanarDegreeThreeDec, bitDecode_bitEncode]
  · have := (h x).2 hc
    simp [minimumMaximalMatchingPlanarDegreeThreeDec, hx] at this

/-- The verifier accepts `K₄` with the bound `2` for some certificate. It rejects every certificate
within the length bound for `K₄` with the infeasible bound `1`, for `K₄` with a bound above its
number of edges, for the star, which is planar and feasible but has a vertex of degree 4, for `K₅`,
which is feasible but not planar, and for a bit string that encodes no instance. -/
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    Certified p V (bitEncode (four 2)) ∧
    (WellFormed (four 1) ∧ ¬Certified p V (bitEncode (four 1))) ∧
    ¬Certified p V (bitEncode (four 7)) ∧
    ((Graph star).IsPlanar ∧ MinimumMaximalMatchingFeasible star ∧
      ¬Certified p V (bitEncode star)) ∧
    (MinimumMaximalMatchingFeasible five ∧ ¬Certified p V (bitEncode five)) ∧
    ¬Certified p V [true] := by
  obtain ⟨p, V, hV, h, hn⟩ := exists_verifier
  refine ⟨p, V, hV, (h _).2 ⟨four_wellFormed (by decide) (by decide), ?_⟩,
    ⟨four_wellFormed (by decide) (by decide), fun c => four_one_infeasible ((h _).1 c).2⟩,
    fun c => absurd ((h _).1 c).1.1.2.2 (by decide),
    ⟨star_isPlanar, star_feasible, fun c => star_not_wellFormed ((h _).1 c).1⟩,
    ⟨?_, fun c => five_not_isPlanar ((h _).1 c).1.2.1⟩, hn _ rfl⟩
  · exact feasible_of_complete le_rfl (by decide) fun a b => (four_adj 2 a b).2
  · exact feasible_of_complete (by decide) le_rfl fun a b => (five_adj a b).2

end CSLibExtTest.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThreeMinimumMaximalMatchingPlanarDegreeThreeMemNP
