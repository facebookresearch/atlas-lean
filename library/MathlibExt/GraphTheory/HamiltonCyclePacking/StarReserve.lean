/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Cascade
public import MathlibExt.GraphTheory.HamiltonCyclePacking.MinVertex
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Piece

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import Mathlib.Tactic

/-!
# The last reserve, and degrees of unions
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

open Classical in
/-- The pairs of `D` at the vertex `x₀`. -/
noncomputable def starOf {n : ℕ} (D : Finset (Sym2 (Fin n))) (x₀ : Fin n) :
    Finset (Sym2 (Fin n)) := D.filter fun e => x₀ ∈ e

open Classical in
/-- Under the stated size, splitting and cut bounds, deleting the star at `x₀` from both parts
gives a reserve of scale `ρ n`. -/
theorem isReserve_of_star {n : ℕ} {D Dc : Finset (Sym2 (Fin n))} {ρ l : ℝ} (hn : 10 ≤ n)
    (hl : 10 ^ 6 ≤ l) (hln : l = Real.log n) (hρ : 0 < ρ) (hln8 : 4 * l ^ 8 ≤ n)
    (hd8 : 1000 ≤ ρ * n / l ^ 8) (hDc : Dc ⊆ D)
    (hup : UpperPairs (fun x y => s(x, y) ∈ D) (4 * ρ) (48 * l))
    (e1 : Even₂ n (ρ / 16) (n / l ^ 8) Dc) (e2 : Even₂ n (15 / 16 * ρ) (n / l ^ 8) (D \ Dc))
    (x₀ : Fin n) :
    IsReserve n ((D \ Dc) \ starOf D x₀) (Dc \ starOf D x₀) (ρ * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hκ : 4 ≤ (n : ℝ) / l ^ 8 := by rw [le_div_iff₀ (by positivity)]; exact hln8
  have h8 : ∀ x : ℝ, (n : ℝ) / l ^ 8 ≤ x → 1000 ≤ ρ * x := by
    intro x hx
    calc 1000 ≤ ρ * n / l ^ 8 := hd8
      _ = ρ * (n / l ^ 8) := by ring
      _ ≤ ρ * x := by gcongr
  -- pairs between two sets after the removal
  have hrem : ∀ (F : Finset (Sym2 (Fin n))) (_ : F ⊆ D) (X Y : Finset (Fin n)),
      (pairCount (fun x y => s(x, y) ∈ F) X Y : ℝ) ≤
        pairCount (fun x y => s(x, y) ∈ F \ starOf D x₀) X Y + (#X + #Y) := by
    intro F hF X Y
    have h1 : pairCount (fun x y => s(x, y) ∈ F) X Y ≤
        pairCount (fun x y => s(x, y) ∈ F \ starOf D x₀) X Y + (#X + #Y) := by
      let A₁ : Finset (Fin n × Fin n) := (X ×ˢ Y).filter fun e => s(e.1, e.2) ∈ F \ starOf D x₀
      let A₂ : Finset (Fin n × Fin n) := X.image fun x => (x, x₀)
      let A₃ : Finset (Fin n × Fin n) := Y.image fun y => (x₀, y)
      have h2 : ((X ×ˢ Y).filter fun e => s(e.1, e.2) ∈ F) ⊆ A₁ ∪ (A₂ ∪ A₃) := by
        intro e he
        simp only [A₁, A₂, A₃, mem_filter, mem_product, mem_union, mem_sdiff, mem_image,
          starOf] at he ⊢
        obtain ⟨⟨h2, h3⟩, h4⟩ := he
        by_cases h5 : x₀ ∈ s(e.1, e.2)
        · right
          rcases Sym2.mem_iff.mp h5 with h6 | h6
          · exact .inr ⟨e.2, h3, Prod.ext h6 rfl⟩
          · exact .inl ⟨e.1, h2, Prod.ext rfl h6⟩
        · exact .inl ⟨⟨h2, h3⟩, h4, fun h => h5 h.2⟩
      have a1 := (card_le_card h2).trans (card_union_le _ _)
      have a2 := card_union_le A₂ A₃
      have a3 : #A₂ ≤ #X := card_image_le
      have a4 : #A₃ ≤ #Y := card_image_le
      have a5 : #A₁ = pairCount (fun x y => s(x, y) ∈ F \ starOf D x₀) X Y := by
        unfold pairCount; congr!
      have a6 : #((X ×ˢ Y).filter fun e => s(e.1, e.2) ∈ F) =
          pairCount (fun x y => s(x, y) ∈ F) X Y := by unfold pairCount; congr!
      omega
    exact_mod_cast h1
  refine ⟨?_, ?_, fun C hC => ?_, fun X Y hX hY => ?_⟩
  · rw [disjoint_left]
    intro e he he'
    exact (mem_sdiff.mp (mem_sdiff.mp he).1).2 (mem_sdiff.mp he').1
  · have h1 : 4 * (ρ * n) / n = 4 * ρ := by field_simp
    rw [h1, ← hln]
    exact hup.mono fun x y h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  · rw [← hln] at hC ⊢
    set T : Finset (Fin n) := {v | (#{p ∈ C | s(v, p) ∈ (D \ Dc) \ starOf D x₀} : ℝ) <
      ρ * n / (16 * n) * #C} with hT
    by_contra hno
    push Not at hno
    have hC8 : (n : ℝ) / l ^ 8 ≤ #C := by
      refine le_trans ?_ hC
      exact div_le_div_of_nonneg_left hn0.le (by positivity) (pow_le_pow_right₀ hl1 (by norm_num))
    have h1 := lowerPairs_of_even (B := fun x y => s(x, y) ∈ D \ Dc) (by positivity) hκ e2 e2
      (fun _ _ _ h => h) (fun _ _ _ h => h) T C hno.le hC8
    have h2 := hrem (D \ Dc) sdiff_subset T C
    have h3 : (pairCount (fun x y => s(x, y) ∈ (D \ Dc) \ starOf D x₀) T C : ℝ) ≤
        #T * (ρ / 16 * #C) := by
      rw [pairCount_eq_sum]
      push_cast
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun v hv => ?_
      have h4 := (mem_filter.mp hv).2.le
      have h5 : ρ * n / (16 * n) = ρ / 16 := by field_simp
      rw [h5] at h4
      refine le_trans (le_of_eq ?_) h4
      congr!
    have h4 := h8 _ hno.le
    have h5 := h8 _ hC8
    have hT0 : (0 : ℝ) < #T := lt_of_le_of_lt (by positivity) hno
    have hC0 : (0 : ℝ) < #C := lt_of_lt_of_le (by linarith) hC8
    have h6 : 1000 * (#C : ℝ) ≤ ρ * #T * #C := by gcongr
    have h7 : 1000 * (#T : ℝ) ≤ ρ * #C * #T := by gcongr
    nlinarith
  · rw [← hln] at hX hY
    have hle : (n : ℝ) / l ^ 8 ≤ n / l ^ 6 :=
      div_le_div_of_nonneg_left hn0.le (by positivity) (pow_le_pow_right₀ hl1 (by norm_num))
    have h1 := lowerPairs_of_even (B := fun x y => s(x, y) ∈ Dc) (by positivity) hκ e1 e1
      (fun _ _ _ h => h) (fun _ _ _ h => h) X Y (hle.trans hX) (hle.trans hY)
    have h2 := hrem Dc hDc X Y
    have h4 := h8 _ (hle.trans hX)
    have h5 := h8 _ (hle.trans hY)
    have h6 : 1000 * (#Y : ℝ) ≤ ρ * #X * #Y := by gcongr
    have h7 : 1000 * (#X : ℝ) ≤ ρ * #Y * #X := by gcongr
    have h8 : ρ * n / (1000 * n) = ρ / 1000 := by field_simp
    rw [h8]
    nlinarith

/-- With the stated splitting and degree bounds, a vertex other than `x₀` retains degree at least
`0.9 ρ n - 1` outside the closing part and the star at `x₀`. -/
theorem card_star_reserve {n : ℕ} {D Dc : Finset (Sym2 (Fin n))} {ρ s : ℝ} (hρ1 : ρ ≤ 1)
    (hs : s ≤ ρ * n / 100)
    (h1 : ∀ v, |(#{y | s(v, y) ∈ D} : ℝ) - ρ * n| < s / 2 + ρ * (1 : ℕ))
    (h3 : ∀ v, |(#{y | s(v, y) ∈ Dc} : ℝ) - ρ / 16 * n| < s / 2 + ρ / 16 * (1 : ℕ))
    {x₀ v : Fin n} (hv : v ≠ x₀) (hd : 1000 ≤ ρ * n) :
    9 / 10 * (ρ * n) - 1 ≤ #{p | s(v, p) ∈ (D \ Dc) \ starOf D x₀} := by
  classical
  have h4 : #{y | s(v, y) ∈ D} ≤ #{p | s(v, p) ∈ (D \ Dc) \ starOf D x₀} +
      (#{y | s(v, y) ∈ Dc} + 1) := by
    refine le_trans (card_le_card (t := ({p | s(v, p) ∈ (D \ Dc) \ starOf D x₀} : Finset (Fin n)) ∪
      (({y | s(v, y) ∈ Dc} : Finset (Fin n)) ∪ {x₀})) fun u hu => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans (by simp)) _))
    simp only [mem_filter, mem_union, mem_sdiff, mem_univ, true_and, mem_singleton, starOf] at hu ⊢
    by_cases h5 : s(v, u) ∈ Dc
    · exact .inr (.inl h5)
    · by_cases h6 : u = x₀
      · exact .inr (.inr h6)
      · refine .inl ⟨⟨hu, h5⟩, fun h => ?_⟩
        rcases Sym2.mem_iff.mp h.2 with h7 | h7
        · exact hv h7.symm
        · exact h6 h7.symm
  have h5 : (#{y | s(v, y) ∈ D} : ℝ) ≤ #{p | s(v, p) ∈ (D \ Dc) \ starOf D x₀} +
      (#{y | s(v, y) ∈ Dc} + 1) := by exact_mod_cast h4
  have h6 := (abs_lt.mp (h1 v)).1
  have h7 := (abs_lt.mp (h3 v)).2
  push_cast at h6 h7
  linarith

/- The degree in a union of disjoint sets of pairs. -/
private theorem card_star_union {n : ℕ} {A B : Finset (Sym2 (Fin n))} (h : Disjoint A B)
    (v : Fin n) :
    #{u | s(v, u) ∈ A ∪ B} = #{u | s(v, u) ∈ A} + #{u | s(v, u) ∈ B} := by
  classical
  rw [← card_union_of_disjoint]
  · congr 1; ext u; simp
  · rw [disjoint_left]
    intro u hu hu'
    exact disjoint_left.mp h (mem_filter.mp hu).2 (mem_filter.mp hu').2

/-- For `B ⊆ A`, the degrees in the difference and in `B` add up to the degree in `A` at each
vertex. -/
theorem card_star_sdiff {n : ℕ} {A B : Finset (Sym2 (Fin n))} (h : B ⊆ A) (v : Fin n) :
    #{u | s(v, u) ∈ A \ B} + #{u | s(v, u) ∈ B} = #{u | s(v, u) ∈ A} := by
  classical
  rw [← card_star_union sdiff_disjoint, sdiff_union_of_subset h]

/-- At each vertex the degree in a union of pairwise disjoint pair sets is the sum of the
individual degrees. -/
theorem card_star_biUnion {n m : ℕ} {P : ℕ → Finset (Sym2 (Fin n))}
    (h : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (P i) (P j)) (v : Fin n) :
    #{u | s(v, u) ∈ (range m).biUnion P} = ∑ i ∈ range m, #{u | s(v, u) ∈ P i} := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (range (m + 1)).biUnion P = (range m).biUnion P ∪ P m := by
      rw [range_add_one, biUnion_insert, union_comm]
    rw [h1, card_star_union, ih fun i hi j hj => h i (by omega) j (by omega), sum_range_succ]
    rw [disjoint_biUnion_left]
    intro i hi
    rw [mem_range] at hi
    exact h i (by omega) m (by omega) (by omega)

/-- A packing of `m` Hamilton cycles persists when more pairs are allowed. -/
theorem HasCycles.mono {n m : ℕ} {F F' : Finset (Sym2 (Fin n))} (h : F ⊆ F')
    (hF : HasCycles F m) : HasCycles F' m := by
  obtain ⟨τ, h1, h2, h3⟩ := hF
  exact ⟨τ, h1, fun i hi x => h (h2 i hi x), h3⟩

/-- On at least three vertices, a packing of `m` full cycles in `F` gives `m` disjoint Hamiltonian
spanning subgraphs of the graph with pair set `F`. -/
theorem HasCycles.hasHamPacking {n m : ℕ} (hn : 3 ≤ n) {F : Finset (Sym2 (Fin n))}
    (hF : HasCycles F m) : HasHamPacking (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))) m := by
  obtain ⟨τ, h1, h2, h3⟩ := hF
  refine ⟨fun i => permGraph (τ i) (h1 i i.2).2, fun i => permGraph_isHamiltonian hn (h1 i i.2),
    fun i u v h => ?_, fun i j hij => ?_⟩
  · have h4 : u ≠ v := h.ne
    have h5 : s(u, v) ∈ F := by
      rcases h with h | h
      · have := h2 i i.2 u; rwa [h] at this
      · have := h2 i i.2 v; rwa [h, Sym2.eq_swap] at this
    exact ⟨h5, h4⟩
  · rw [disjoint_iff_inf_le]
    intro u v h
    have key : ∀ (k : Fin m), (permGraph (τ k) (h1 k k.2).2).Adj u v →
        ∃ x, s(x, τ k x) = s(u, v) := by
      rintro k (h | h)
      · exact ⟨u, by rw [h]⟩
      · exact ⟨v, by rw [h, Sym2.eq_swap]⟩
    obtain ⟨x, hx⟩ := key i h.1
    obtain ⟨y, hy⟩ := key j h.2
    exact hij (Fin.ext (h3 i i.2 j j.2 x y (hx.trans hy.symm)).1)

end MathlibExt.GraphTheory.HamiltonCyclePacking
