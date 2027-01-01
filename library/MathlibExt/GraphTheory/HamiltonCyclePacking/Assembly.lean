/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.StarReserve

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.Regularize
import Mathlib.Tactic

/-!
# Hamilton cycles from a chain of random halves
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- In a decreasing finite chain, earlier sets contain later ones and successive differences are
disjoint from one another and from the last set. -/
theorem chain_disjoint {α : Type*} [DecidableEq α] {U : ℕ → Finset α} {J : ℕ}
    (hU : ∀ i < J, U (i + 1) ⊆ U i) : (∀ i j, i ≤ j → j ≤ J → U j ⊆ U i) ∧
      (∀ i j, i < j → j < J → Disjoint (U i \ U (i + 1)) (U j \ U (j + 1))) ∧
      ∀ i < J, Disjoint (U i \ U (i + 1)) (U J) := by
  have h1 : ∀ i j, i ≤ j → j ≤ J → U j ⊆ U i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact Subset.rfl
    | succ j hij ih => intro hj; exact (hU j (by omega)).trans (ih (by omega))
  refine ⟨h1, fun i j hij hj => ?_, fun i hi => ?_⟩
  · rw [disjoint_left]
    intro e he he'
    exact (mem_sdiff.mp he).2 (h1 (i + 1) j (by omega) (by omega) (mem_sdiff.mp he').1)
  · rw [disjoint_left]
    intro e he he'
    exact (mem_sdiff.mp he).2 (h1 (i + 1) J (by omega) le_rfl he')

open Classical in
/-- For sufficiently large `n`, a chain satisfying the stated degree, correction and reserve
conditions yields a packing of the prescribed size. -/
theorem hasCycles_of_chain : ∀ᶠ n : ℕ in Filter.atTop, ∀ (m : ℕ) (F : Finset (Sym2 (Fin n)))
    (U : ℕ → Finset (Sym2 (Fin n))) (d : ℕ → ℝ) (c : ℕ → ℕ) (x₀ : Fin n)
    (S₁ R₁ R₂ : Finset (Sym2 (Fin n))) (q E δ β τ : ℝ) (κ : ℕ),
    0 < m → F ⊆ completeBoard n → U 0 = F → (∀ i < m + 1, U (i + 1) ⊆ U i) →
    S₁ ⊆ U 0 \ U 1 → 0 < q → 4 ≤ κ → Even₂ n q κ S₁ → Even₂ n q κ ((U 0 \ U 1) \ S₁) →
    UpperPairs (fun x y => s(x, y) ∈ U 0 \ U 1) β τ → 0 ≤ β → 0 ≤ τ →
    (∀ i < m, Piece n (U (i + 1) \ U (i + 1 + 1)) (d i) (c i)) →
    R₁ ∪ R₂ ⊆ U (m + 1) → IsReserve n R₁ R₂ (d m) → (∀ e ∈ R₁ ∪ R₂, x₀ ∉ e) →
    (∀ v, v ≠ x₀ → 9 / 10 * d m - 1 ≤ #{p | s(v, p) ∈ R₁}) →
    (∀ i ≤ m, Real.log n ^ 30 ≤ d i ∧ d i ≤ n) → 0 < δ →
    (∀ v, v ≠ x₀ → 2 * δ + 1 + #{u | s(v, u) ∈ U (m + 1)} + #{u | s(x₀, u) ∈ F} ≤
      (#{u | s(v, u) ∈ F} : ℝ)) →
    (∀ v, (#{u | s(v, u) ∈ F} : ℝ) + 2 ≤ #{u | s(x₀, u) ∈ F} + 2 * E) → 1 ≤ E →
    E ≤ 3 / 16 * q * κ → (E / δ + 1) * (β * κ + τ) + E + τ ≤ q * ((n : ℝ) - 1) / 4 →
    ∑ i ∈ range m, c i ≤ #{u | s(x₀, u) ∈ F} / 2 →
    ((#{u | s(x₀, u) ∈ F} / 2 - ∑ i ∈ range m, c i : ℕ) : ℝ) ≤ 101 / 100 * d 0 →
    (∀ i, i + 1 < m → (c i : ℝ) ≤ 101 / 100 * d (i + 1)) → (c (m - 1) : ℝ) ≤ 6 / 10 * d m →
    HasCycles F (#{u | s(x₀, u) ∈ F} / 2) := by
  filter_upwards [exists_chain_cycles] with n hchain m F U d c x₀ S₁ R₁ R₂ q E δ β τ κ hm hF hU0 hU
    hS₁ hq hκ e1 e2 hup hβ hτ hP hR hRr hRx hRd hd hδ hgap hspread hE1 n1 n2 hc hc0 hcs hcm
  obtain ⟨g1, g2, g3⟩ := chain_disjoint hU
  -- the pieces
  have hP' : ∀ i, ∃ P : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)), i < m →
      P.1 ∪ P.2 ⊆ U (i + 1) \ U (i + 1 + 1) ∧ IsReserve n P.1 P.2 (d i) ∧
        (∀ v, #{u | s(v, u) ∈ P.1 ∪ P.2} = 2 * c i) ∧ ∀ v, 9 / 10 * d i ≤ #{p | s(v, p) ∈ P.1} := by
    intro i
    by_cases hi : i < m
    · obtain ⟨Ea, Ec, h⟩ := hP i hi
      exact ⟨(Ea, Ec), fun _ => h⟩
    · exact ⟨(∅, ∅), fun h => absurd h hi⟩
  choose P hP'' using hP'
  let Ea : ℕ → Finset (Sym2 (Fin n)) := fun i => if i < m then (P i).1 else R₁
  let Ec : ℕ → Finset (Sym2 (Fin n)) := fun i => if i < m then (P i).2 else R₂
  have hEa : ∀ i < m, Ea i = (P i).1 := fun i hi => ite_eq_left hi
  have hEc : ∀ i < m, Ec i = (P i).2 := fun i hi => ite_eq_left hi
  have hEam : Ea m = R₁ := ite_eq_right (lt_irrefl m)
  have hEcm : Ec m = R₂ := ite_eq_right (lt_irrefl m)
  have hsub : ∀ i < m, Ea i ∪ Ec i ⊆ U (i + 1) \ U (i + 1 + 1) := fun i hi => by
    rw [hEa i hi, hEc i hi]; exact (hP'' i hi).1
  have hsubm : Ea m ∪ Ec m ⊆ U (m + 1) := by rw [hEam, hEcm]; exact hR
  have hdisP : ∀ i ≤ m, ∀ j ≤ m, i ≠ j → Disjoint (Ea i ∪ Ec i) (Ea j ∪ Ec j) := by
    have key : ∀ i j, i < j → j ≤ m → Disjoint (Ea i ∪ Ec i) (Ea j ∪ Ec j) := by
      intro i j hij hj
      rcases Nat.lt_or_eq_of_le hj with hj' | rfl
      · exact disjoint_of_subset_left (hsub i (by omega)) (disjoint_of_subset_right (hsub j hj')
          (g2 (i + 1) (j + 1) (by omega) (by omega)))
      · exact disjoint_of_subset_left (hsub i hij) (disjoint_of_subset_right hsubm
          (g3 (i + 1) (by omega)))
    intro i hi j hj hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h hj
    · exact (key j i h hi).symm
  set Al := (range (m + 1)).biUnion fun i => Ea i ∪ Ec i with hAl
  have hAlU : Al ⊆ U 1 := by
    intro e he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
    rw [mem_range] at hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
    · exact g1 1 (i + 1) (by omega) (by omega) (mem_sdiff.mp (hsub i hi' hei)).1
    · exact g1 1 (i + 1) (by omega) (by omega) (hsubm hei)
  have hAlF : Al ⊆ F := hU0 ▸ hAlU.trans (g1 0 1 (by omega) (by omega))
  have hdegAl : ∀ v, #{u | s(v, u) ∈ Al} = 2 * ∑ i ∈ range m, c i + #{u | s(v, u) ∈ R₁ ∪ R₂} := by
    intro v
    rw [hAl, card_star_biUnion (fun i hi j hj hij => hdisP i (by omega) j (by omega) hij) v,
      sum_range_succ, hEam, hEcm, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [hEa i hi, hEc i hi]
    exact (hP'' i hi).2.2.1 v
  -- the degrees that have to be corrected
  set N := #{u | s(x₀, u) ∈ F} / 2 with hN
  set C := ∑ i ∈ range m, c i with hC
  have hdegF : ∀ v, #{u | s(v, u) ∈ F \ Al} + #{u | s(v, u) ∈ Al} = #{u | s(v, u) ∈ F} :=
    fun v => card_star_sdiff hAlF v
  have hRx0 : #{u | s(x₀, u) ∈ R₁ ∪ R₂} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u _ h
    exact hRx _ h (Sym2.mem_mk_left _ _)
  have hRv : ∀ v, #{u | s(v, u) ∈ R₁ ∪ R₂} ≤ #{u | s(v, u) ∈ U (m + 1)} := fun v =>
    card_le_card fun u hu => by
      rw [mem_filter] at hu ⊢
      exact ⟨hu.1, hR hu.2⟩
  have hbase : ∀ v, 2 * N + #{u | s(v, u) ∈ R₁ ∪ R₂} ≤ #{u | s(v, u) ∈ F} := by
    intro v
    by_cases hv : v = x₀
    · subst hv; rw [hRx0]; omega
    · have h1 := hgap v hv
      have h2 : (#{u | s(v, u) ∈ U (m + 1)} : ℝ) + #{u | s(x₀, u) ∈ F} ≤ #{u | s(v, u) ∈ F} := by
        linarith
      have h3 : #{u | s(v, u) ∈ U (m + 1)} + #{u | s(x₀, u) ∈ F} ≤ #{u | s(v, u) ∈ F} := by
        exact_mod_cast h2
      have h4 := hRv v
      omega
  let f : Fin n → ℕ := fun v => #{u | s(v, u) ∈ F} - 2 * N - #{u | s(v, u) ∈ R₁ ∪ R₂}
  have hfe : ∀ v, #{u | s(v, u) ∈ F \ Al} = f v + 2 * (N - C) := by
    intro v
    have h1 := hdegF v
    have h2 := hdegAl v
    have h3 := hbase v
    simp only [f]
    omega
  have hFd : ∀ e ∈ F, ¬ e.IsDiag := fun e he => not_isDiag_of_mem_completeBoard (hF he)
  have hfeven : Even (∑ v, f v) := by
    have h4 : ∑ v, f v + ∑ _v : Fin n, 2 * (N - C) = 2 * #(F \ Al) := by
      rw [← sum_pairDeg fun e he => hFd e (mem_sdiff.mp he).1, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [pairDeg_eq_card_nbrs, ← hfe v]
    have h5 : Even (∑ v, f v + ∑ _v : Fin n, 2 * (N - C)) := by rw [h4]; exact even_two_mul _
    refine (Nat.even_add.mp h5).mpr ?_
    rw [sum_const, smul_eq_mul]
    exact (even_two_mul (N - C)).mul_left _
  have hf1 : ∀ v, v ≠ x₀ → 2 * δ + 1 ≤ f v := by
    intro v hv
    have h1 := hgap v hv
    have h2 : (#{u | s(v, u) ∈ R₁ ∪ R₂} : ℝ) ≤ #{u | s(v, u) ∈ U (m + 1)} := by
      exact_mod_cast hRv v
    have h3 : f v + 2 * N + #{u | s(v, u) ∈ R₁ ∪ R₂} = #{u | s(v, u) ∈ F} := by
      have := hbase v
      simp only [f]; omega
    have h4 : (f v : ℝ) + 2 * N + #{u | s(v, u) ∈ R₁ ∪ R₂} = #{u | s(v, u) ∈ F} := by
      exact_mod_cast h3
    have h5 : 2 * N ≤ #{u | s(x₀, u) ∈ F} := by omega
    have h6 : 2 * (N : ℝ) ≤ #{u | s(x₀, u) ∈ F} := by exact_mod_cast h5
    linarith
  have hf2 : ∀ v, (f v : ℝ) + 1 ≤ 2 * E := by
    intro v
    have h1 := hspread v
    have h3 : f v + 2 * N ≤ #{u | s(v, u) ∈ F} := by
      have := hbase v
      simp only [f]; omega
    have h4 : (f v : ℝ) + 2 * N ≤ #{u | s(v, u) ∈ F} := by exact_mod_cast h3
    have h5 : #{u | s(x₀, u) ∈ F} ≤ 2 * N + 1 := by omega
    have h6 : (#{u | s(x₀, u) ∈ F} : ℝ) ≤ 2 * N + 1 := by exact_mod_cast h5
    linarith
  obtain ⟨Rm, r1, r2⟩ := exists_removal_set hS₁ hq hκ e1 e2 hup hβ hτ hfeven hδ hf1 hf2 n1 n2
  have hRmF : Rm ⊆ F \ Al := by
    intro e he
    have h1 := mem_sdiff.mp (r1 he)
    exact mem_sdiff.mpr ⟨hU0 ▸ h1.1, fun h => h1.2 (hAlU h)⟩
  set W := (F \ Al) \ Rm with hW
  have hWdeg : ∀ v, #{u | s(v, u) ∈ W} = 2 * (N - C) := by
    intro v
    have h1 := card_star_sdiff hRmF v
    have h2 := hfe v
    have h3 := r2 v
    rw [hW]
    omega
  have hWAl : Disjoint W Al := by
    rw [disjoint_left]
    intro e he
    exact (mem_sdiff.mp (mem_sdiff.mp he).1).2
  have hmem : ∀ i ≤ m, Ea i ∪ Ec i ⊆ Al := fun i hi e he =>
    mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), he⟩
  have hfinal := hchain m (N - C) W Ea Ec d c {x₀}
    (fun i hi => ⟨(hd i hi).1, (hd i hi).2, by
      rcases Nat.lt_or_eq_of_le hi with h | rfl
      · rw [hEa i h, hEc i h]; exact (hP'' i h).2.1
      · rw [hEam, hEcm]; exact hRr⟩)
    (fun i hi => by rw [hEa i hi, hEc i hi]; exact (hP'' i hi).2.2)
    (fun e he => hFd e (mem_sdiff.mp (mem_sdiff.mp he).1).1)
    (fun i hi e he => hFd e (hAlF (hmem i hi he))) hWdeg
    (fun i hi => disjoint_of_subset_right (hmem i hi) hWAl) hdisP (by simp)
    (fun _ => hc0) hcs (fun v hv => by rw [hEam]; exact hRd v (by simpa using hv))
    (fun _ => hcm) (fun h => absurd h hm.ne')
  have hsum : N - C + C = N := Nat.sub_add_cancel hc
  rw [hsum] at hfinal
  refine hfinal.mono (union_subset ?_ hAlF)
  exact sdiff_subset.trans sdiff_subset

end MathlibExt.GraphTheory.HamiltonCyclePacking
