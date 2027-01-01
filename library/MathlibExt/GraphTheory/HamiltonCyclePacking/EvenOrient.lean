/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.FewCycles
public import Mathlib.Data.Sym.Sym2

import MathlibExt.Combinatorics.SimpleGraph.HakimiOrientation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Regular orientations of even regular graphs, and permutations with few cycles
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- A loopless `2p`-regular graph admits an orientation with indegree and outdegree `p` at every
vertex. -/
theorem exists_even_orientation {n p : ℕ} (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ v, #{u | s(v, u) ∈ E} = 2 * p) :
    ∃ S : Fin n → Finset (Fin n), (∀ x, #(S x) = p) ∧ (∀ y, #{x | y ∈ S x} = p) ∧
      (∀ x, ∀ y ∈ S x, s(x, y) ∈ E) ∧ ∀ x y, y ∈ S x → x ∉ S y := by
  classical
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y => s(x, y) ∈ E
      symm := ⟨fun x y h => by rw [Sym2.eq_swap]; exact h⟩
      loopless := ⟨fun x h => hE _ h (by simp)⟩ }
  have hG : ∀ x y, G.Adj x y ↔ s(x, y) ∈ E := fun x y => Iff.rfl
  have hcond : ∀ X : Finset (Fin n), (G.induce (X : Set (Fin n))).edgeSet.ncard ≤
      ∑ _v ∈ X, p := by
    intro X
    have h1 := (G.induce (X : Set (Fin n))).sum_degrees_eq_twice_card_edges
    have h2 : ∀ x : (X : Set (Fin n)), (G.induce (X : Set (Fin n))).degree x ≤ 2 * p := by
      intro x
      rw [← hdeg x, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine card_le_card_of_injOn (fun y => (y : Fin n)) (fun y hy => ?_)
        fun y _ z _ h => Subtype.ext h
      have h3 : (G.induce (X : Set (Fin n))).Adj x y := by simpa using hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact h3
    have h3 : 2 * #(G.induce (X : Set (Fin n))).edgeFinset ≤ #X * (2 * p) := by
      rw [← h1]
      refine (sum_le_sum fun x _ => h2 x).trans ?_
      rw [sum_const, smul_eq_mul, card_univ]
      simp
    have h4 : (G.induce (X : Set (Fin n))).edgeSet.ncard =
        #(G.induce (X : Set (Fin n))).edgeFinset := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [h4, sum_const, smul_eq_mul]
    nlinarith
  obtain ⟨D, hD, hDp⟩ := (G.exists_orientation_outDegree_le_iff fun _ => p).mpr hcond
  let S : Fin n → Finset (Fin n) := fun x => {y | D.Adj x y}
  have hS : ∀ x y, y ∈ S x ↔ D.Adj x y := fun x y => by simp [S]
  have hSp : ∀ x, #(S x) ≤ p := by
    intro x
    refine le_trans (le_of_eq ?_) (hDp x)
    have h1 : Digraph.SecondNeighborhood.outNeighborhood D x = (S x : Set (Fin n)) := by
      ext y
      rw [mem_coe, hS]
      rfl
    unfold Digraph.SecondNeighborhood.outDegree
    rw [h1, Set.ncard_coe_finset]
  have hboth : ∀ x, #(S x) + #{y | x ∈ S y} = 2 * p := by
    intro x
    rw [← hdeg x, ← card_union_of_disjoint]
    · congr 1
      ext y
      simp only [mem_union, mem_filter, mem_univ, true_and, hS, ← hG]
      constructor
      · rintro (h | h)
        · exact hD.1 _ _ h
        · exact (hD.1 _ _ h).symm
      · intro h
        exact (hD.2 x y h).imp And.left And.left
    · rw [disjoint_left]
      intro y hy hy'
      rw [hS] at hy
      have hy' := (hS _ _).mp (mem_filter.mp hy').2
      rcases hD.2 x y (hD.1 _ _ hy) with h | h
      · exact h.2 hy'
      · exact h.2 hy
  have hswap : ∑ x, #(S x) = ∑ x, #{y | x ∈ S y} := by
    simp only [card_eq_sum_ones, sum_filter]
    have h1 : ∀ x, ∑ _y ∈ S x, 1 = ∑ y, if y ∈ S x then 1 else 0 := fun x => by
      rw [sum_ite_mem, univ_inter]
    simp only [h1]
    exact sum_comm
  have htot : ∑ x, #(S x) = ∑ _x : Fin n, p := by
    have h1 : ∑ x, (#(S x) + #{y | x ∈ S y}) = ∑ _x : Fin n, 2 * p :=
      sum_congr rfl fun x _ => hboth x
    rw [sum_add_distrib, ← hswap, sum_const, smul_eq_mul] at h1
    rw [sum_const, smul_eq_mul]
    nlinarith
  have hSe : ∀ x, #(S x) = p := fun x =>
    (sum_eq_sum_iff_of_le (fun x _ => hSp x)).mp htot x (mem_univ x)
  refine ⟨S, hSe, fun y => ?_, fun x y hy => hD.1 _ _ ((hS _ _).mp hy), fun x y hy hx => ?_⟩
  · have h1 := hboth y
    rw [hSe] at h1
    omega
  · rw [hS] at hy hx
    rcases hD.2 x y (hD.1 _ _ hy) with h | h
    · exact h.2 hx
    · exact h.2 hy

/-- A relation with every row and column of size `p` admits `p` arc-disjoint permutations with the
stated per-permutation bounds on the number of cycles. -/
theorem exists_perm_family {n : ℕ} (p : ℕ) : ∀ S : Fin n → Finset (Fin n), (∀ x, #(S x) = p) →
    (∀ y, #{x | y ∈ S x} = p) → ∃ σ : ℕ → Equiv.Perm (Fin n), (∀ i < p, ∀ x, σ i x ∈ S x) ∧
      (∀ i < p, ∀ j < p, ∀ x, σ i x = σ j x → i = j) ∧
      ∀ i < p, ∀ B : Finset (Fin n), OnDistinctCycles (σ i) B →
        (#B : ℝ) ≤ 8 * n / √((i : ℝ) + 1) + 1 := by
  classical
  induction p with
  | zero => exact fun S _ _ => ⟨fun _ => 1, by simp, by simp, by simp⟩
  | succ p ih =>
    intro S h1 h2
    have hs0 : 0 < √((p : ℝ) + 1) := by positivity
    obtain ⟨π, hπ, hπB⟩ := exists_perm_few_cycles (r := p + 1)
      (j := ⌈8 * (n : ℝ) / √((p : ℝ) + 1)⌉₊ + 1) (by omega) S h1 h2 (by omega) (by
        have h3 := Nat.le_ceil (8 * (n : ℝ) / √((p : ℝ) + 1))
        rw [div_le_iff₀ hs0] at h3
        push_cast
        nlinarith)
    let S' : Fin n → Finset (Fin n) := fun x => (S x).erase (π x)
    have h1' : ∀ x, #(S' x) = p := fun x => by
      rw [card_erase_of_mem (hπ x), h1]; omega
    have h2' : ∀ y, #{x | y ∈ S' x} = p := by
      intro y
      have h3 : ({x | y ∈ S' x} : Finset (Fin n)) =
          ({x | y ∈ S x} : Finset (Fin n)).erase (π⁻¹ y) := by
        ext x
        simp only [S', mem_filter, mem_univ, true_and, mem_erase]
        refine and_congr_left fun _ => not_congr ?_
        rw [Equiv.Perm.eq_inv_iff_eq]
        exact eq_comm
      have h4 : π (π⁻¹ y) = y := π.apply_symm_apply y
      rw [h3, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by
        have := hπ (π⁻¹ y); rwa [h4] at this⟩), h2]
      omega
    obtain ⟨σ, s1, s2, s3⟩ := ih S' h1' h2'
    refine ⟨fun i => if i = p then π else σ i, fun i hi x => ?_, fun i hi j hj x hx => ?_,
      fun i hi B hB => ?_⟩
    · by_cases h : i = p
      · simp only [h, ite_true]; exact hπ x
      · simp only [h, ite_false]; exact mem_of_mem_erase (s1 i (by omega) x)
    · by_cases h : i = p <;> by_cases h' : j = p
      · rw [h, h']
      · simp only [h, h', ite_true, ite_false] at hx
        exact absurd hx.symm (ne_of_mem_erase (s1 j (by omega) x))
      · simp only [h, h', ite_true, ite_false] at hx
        exact absurd hx (ne_of_mem_erase (s1 i (by omega) x))
      · simp only [h, h', ite_false] at hx
        exact s2 i (by omega) j (by omega) x hx
    · by_cases h : i = p
      · simp only [h, ite_true] at hB ⊢
        have h3 := hπB B hB
        have h4 : (#B : ℝ) ≤ ⌈8 * (n : ℝ) / √((p : ℝ) + 1)⌉₊ := by
          exact_mod_cast Nat.lt_succ_iff.mp h3
        exact h4.trans (Nat.ceil_lt_add_one (by positivity)).le
      · simp only [h, ite_false] at hB
        exact s3 i (by omega) B hB

/-- The sum of the reciprocal square roots of the first `p` positive integers is at most `2 √p`. -/
theorem sum_inv_sqrt_le (p : ℕ) : ∑ i ∈ range p, 1 / √((i : ℝ) + 1) ≤ 2 * √p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ]
    have h0 : 0 ≤ √(p : ℝ) := Real.sqrt_nonneg _
    have h1 : 0 < √((p : ℝ) + 1) := by positivity
    have h2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt (by positivity)
    have h3 : √((p : ℝ) + 1) ^ 2 = p + 1 := Real.sq_sqrt (by positivity)
    have h4 : 1 / √((p : ℝ) + 1) ≤ 2 * (√((p : ℝ) + 1) - √(p : ℝ)) := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (√((p : ℝ) + 1) - √(p : ℝ))]
    push_cast
    linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
