/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.RandomSpread
public import MathlibExt.GraphTheory.HamiltonCyclePacking.ReserveStage

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.Compose
import MathlibExt.GraphTheory.HamiltonCyclePacking.PrescribedFlow
import MathlibExt.GraphTheory.HamiltonCyclePacking.Regularize
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseCore
import MathlibExt.GraphTheory.HamiltonCyclePacking.Thinning
import Mathlib.Tactic

/-!
# Regular pieces of a random graph
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

open Classical in
/-- Under the splitting, cut, degree and demand hypotheses, `D` contains a pair set of the
prescribed degree `f v` at each vertex. -/
theorem exists_removal_set {n : ℕ} {D S₁ : Finset (Sym2 (Fin n))}
    (hS₁ : S₁ ⊆ D) {q E δ τ β : ℝ} {κ : ℕ} (hq : 0 < q) (hκ : 4 ≤ κ) (e1 : Even₂ n q κ S₁)
    (e2 : Even₂ n q κ (D \ S₁)) (hup : UpperPairs (fun x y => s(x, y) ∈ D) β τ) (hβ : 0 ≤ β)
    (hτ : 0 ≤ τ) {f : Fin n → ℕ} (hf : Even (∑ v, f v)) {x₀ : Fin n} (hδ : 0 < δ)
    (hf1 : ∀ x, x ≠ x₀ → 2 * δ + 1 ≤ f x) (hf2 : ∀ x, (f x : ℝ) + 1 ≤ 2 * E)
    (n1 : E ≤ 3 / 16 * q * κ) (n2 : (E / δ + 1) * (β * κ + τ) + E + τ ≤ q * ((n : ℝ) - 1) / 4) :
    ∃ Rm ⊆ D, ∀ v, #{u | s(v, u) ∈ Rm} = f v := by
  let B : Fin n → Fin n → Prop := fun x y => (x < y ∧ s(x, y) ∈ S₁) ∨ (y < x ∧ s(x, y) ∈ D \ S₁)
  have hBD : ∀ x y, B x y → s(x, y) ∈ D := by
    rintro x y (h | h)
    · exact hS₁ h.2
    · exact (mem_sdiff.mp h.2).1
  have hanti : ∀ x y, B x y → ¬ B y x := by
    rintro x y (h | h) (h' | h')
    · exact absurd h.1 (not_lt.mpr h'.1.le)
    · rw [Sym2.eq_swap] at h'; exact (mem_sdiff.mp h'.2).2 h.2
    · rw [Sym2.eq_swap] at h'; exact (mem_sdiff.mp h.2).2 h'.2
    · exact absurd h.1 (not_lt.mpr h'.1.le)
  have b1 : ∀ x y, x < y → s(x, y) ∈ S₁ → B x y := fun x y h h' => .inl ⟨h, h'⟩
  have b2 : ∀ x y, y < x → s(x, y) ∈ D \ S₁ → B x y := fun x y h h' => .inr ⟨h, h'⟩
  have hdeg := degree_of_even hq e1 e2 b1 b2
  obtain ⟨S, s1, s2⟩ := exists_prescribed_removal (B := B) hf (x₀ := x₀) (β := β)
    (β' := 3 / 16 * q) (τ := τ) (d := q * ((n : ℝ) - 1) / 4) (δ := δ) (E := E) (κ := κ)
    (hup.mono hBD) (fun X Y hX hY => lowerPairs_of_even hq (by exact_mod_cast hκ) e1 e2 b1 b2 X Y
      (by exact_mod_cast hX) (by exact_mod_cast hY)) hβ (by positivity) hτ
    (fun v => (hdeg v).1) (fun v => (hdeg v).2) hδ hf1 hf2 n1 n2
  refine ⟨D.filter fun e => ∃ x, ∃ y ∈ S x, s(x, y) = e, filter_subset _ _, fun v => ?_⟩
  rw [← s2 v, ← card_union_of_disjoint]
  · congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨-, x, y, hy, hxy⟩
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl hy
      · exact .inr hy
    · rintro (h | h)
      · exact ⟨hBD _ _ (s1 v u h), v, u, h, rfl⟩
      · refine ⟨?_, u, v, h, Sym2.eq_swap⟩
        rw [Sym2.eq_swap]; exact hBD _ _ (s1 u v h)
  · rw [disjoint_left]
    intro u hu hu'
    exact hanti _ _ (s1 v u hu) (s1 u v (mem_filter.mp hu').2)

open Classical in
/-- A regular reserve inside a graph. -/
def Piece (n : ℕ) (D : Finset (Sym2 (Fin n))) (d : ℝ) (c : ℕ) : Prop :=
  ∃ Ea Ec : Finset (Sym2 (Fin n)), Ea ∪ Ec ⊆ D ∧ IsReserve n Ea Ec d ∧
    (∀ v, #{u | s(v, u) ∈ Ea ∪ Ec} = 2 * c) ∧ ∀ v, 9 / 10 * d ≤ #{p | s(v, p) ∈ Ea}

open Classical in
/- Reserves from evenly distributed parts. Removing few pairs at every vertex keeps the
properties of a reserve. -/
private theorem isReserve_of_removal {n : ℕ} {D Dc Rm : Finset (Sym2 (Fin n))} {ρ E l : ℝ}
    (hn : 10 ≤ n) (hl : 10 ^ 6 ≤ l) (hln : l = Real.log n) (hρ : 0 < ρ)
    (hln8 : 4 * l ^ 8 ≤ n)
    (hup : UpperPairs (fun x y => s(x, y) ∈ D) (4 * ρ) (48 * l))
    (e1 : Even₂ n (ρ / 16) (n / l ^ 8) Dc) (e2 : Even₂ n (15 / 16 * ρ) (n / l ^ 8) (D \ Dc))
    (hRm : ∀ v, (#{u | s(v, u) ∈ Rm} : ℝ) ≤ 2 * E) (hE : E ≤ ρ * n / l ^ 7) :
    IsReserve n ((D \ Dc) \ Rm) (Dc \ Rm) (ρ * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hκ : 4 ≤ (n : ℝ) / l ^ 8 := by rw [le_div_iff₀ (by positivity)]; exact hln8
  have hE' : 2 * E ≤ ρ / 200 * (n / l ^ 6) := by
    calc 2 * E ≤ 2 * (ρ * n / l ^ 7) := by gcongr
      _ = ρ * (n / l ^ 6) * (2 / l) := by field_simp
      _ ≤ ρ * (n / l ^ 6) * (1 / 200) := by
          gcongr ρ * (n / l ^ 6) * ?_
          rw [div_le_div_iff₀ hl0 (by norm_num)]; linarith
      _ = _ := by ring
  have hE0 : 0 ≤ 2 * E := (Nat.cast_nonneg _).trans (hRm ⟨0, by omega⟩)
  -- pairs between two sets after the removal
  have hrem : ∀ (F : Finset (Sym2 (Fin n))) (X Y : Finset (Fin n)),
      (pairCount (fun x y => s(x, y) ∈ F) X Y : ℝ) ≤
        pairCount (fun x y => s(x, y) ∈ F \ Rm) X Y + #X * (2 * E) := by
    intro F X Y
    have h1 : pairCount (fun x y => s(x, y) ∈ F) X Y ≤
        pairCount (fun x y => s(x, y) ∈ F \ Rm) X Y + ∑ x ∈ X, #{u | s(x, u) ∈ Rm} := by
      rw [pairCount_eq_sum, pairCount_eq_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      refine le_trans (card_le_card fun y hy => ?_) (card_union_le _ _)
      simp only [mem_filter, mem_union, mem_sdiff, mem_univ, true_and] at hy ⊢
      by_cases h4 : s(x, y) ∈ Rm
      · exact .inr h4
      · exact .inl ⟨hy.1, hy.2, h4⟩
    have h2 : ((∑ x ∈ X, #{u | s(x, u) ∈ Rm} : ℕ) : ℝ) ≤ #X * (2 * E) := by
      push_cast
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x _ => hRm x
    have h3 : (pairCount (fun x y => s(x, y) ∈ F) X Y : ℝ) ≤
        pairCount (fun x y => s(x, y) ∈ F \ Rm) X Y +
          ((∑ x ∈ X, #{u | s(x, u) ∈ Rm} : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  refine ⟨?_, ?_, fun C hC => ?_, fun X Y hX hY => ?_⟩
  · rw [disjoint_left]
    intro e he he'
    exact (mem_sdiff.mp (mem_sdiff.mp he).1).2 (mem_sdiff.mp he').1
  · have h1 : 4 * (ρ * n) / n = 4 * ρ := by field_simp
    rw [h1, ← hln]
    exact hup.mono fun x y h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  · rw [← hln] at hC ⊢
    set T : Finset (Fin n) := {v | (#{p ∈ C | s(v, p) ∈ (D \ Dc) \ Rm} : ℝ) <
      ρ * n / (16 * n) * #C} with hT
    by_contra hno
    push Not at hno
    have hC8 : (n : ℝ) / l ^ 8 ≤ #C := by
      refine le_trans ?_ hC
      exact div_le_div_of_nonneg_left hn0.le (by positivity) (pow_le_pow_right₀ hl1 (by norm_num))
    have h1 := lowerPairs_of_even (B := fun x y => s(x, y) ∈ D \ Dc) (by positivity) hκ e2 e2
      (fun _ _ _ h => h) (fun _ _ _ h => h) T C hno.le hC8
    have h2 := hrem (D \ Dc) T C
    have hT0 : (0 : ℝ) < #T := lt_of_le_of_lt (by positivity) hno
    have h3 : (pairCount (fun x y => s(x, y) ∈ (D \ Dc) \ Rm) T C : ℝ) ≤ #T * (ρ / 16 * #C) := by
      rw [pairCount_eq_sum]
      push_cast
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun v hv => ?_
      have h4 := (mem_filter.mp hv).2.le
      have h5 : ρ * n / (16 * n) = ρ / 16 := by field_simp
      rw [h5] at h4
      refine le_trans (le_of_eq ?_) h4
      congr!
    have h4 : (#T : ℝ) * (3 / 16 * (15 / 16 * ρ) * #C) ≤ #T * (ρ / 16 * #C + 2 * E) := by linarith
    have h5 := le_of_mul_le_mul_left h4 hT0
    have h6 : (n : ℝ) / l ^ 6 ≤ #C := by
      refine le_trans ?_ hC
      exact div_le_div_of_nonneg_left hn0.le (by positivity) (pow_le_pow_right₀ hl1 (by norm_num))
    have h7 : ρ / 200 * (n / l ^ 6) ≤ ρ / 200 * #C := by gcongr
    have hC0 : (0 : ℝ) < ρ * #C := by
      have : (0 : ℝ) < #C := lt_of_lt_of_le (by positivity) h6
      positivity
    linarith
  · rw [← hln] at hX hY
    have hle : (n : ℝ) / l ^ 8 ≤ n / l ^ 6 :=
      div_le_div_of_nonneg_left hn0.le (by positivity) (pow_le_pow_right₀ hl1 (by norm_num))
    have h1 := lowerPairs_of_even (B := fun x y => s(x, y) ∈ Dc) (by positivity) hκ e1 e1
      (fun _ _ _ h => h) (fun _ _ _ h => h) X Y (hle.trans hX) (hle.trans hY)
    have h2 := hrem Dc X Y
    have h3 : (#X : ℝ) * (2 * E) ≤ #X * (ρ / 200 * #Y) := by
      refine mul_le_mul_of_nonneg_left (hE'.trans ?_) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left hY (by positivity)
    have h4 : ρ * n / (1000 * n) = ρ / 1000 := by field_simp
    have h5 : 0 ≤ ρ * ((#X : ℝ) * #Y) := by positivity
    rw [h4]
    linarith

/-- For the given large logarithmic scale and degree range, there is an integer cut threshold
satisfying the size, error and slack bounds for a regular piece. -/
theorem piece_numerics {n : ℕ} {l d : ℝ} (hl : 10 ^ 6 ≤ l) (hd : l ^ 30 ≤ d) (hdn : d ≤ n) :
    ∃ κ : ℕ, 11 * (n / l ^ 7) ≤ κ ∧ 4 ≤ κ ∧ 1 ≤ (n : ℝ) / l ^ 7 ∧
      (d / l ^ 7 / (d / (4 * l ^ 7)) + 1) * (4 * (d / n) * κ + 48 * l) + d / l ^ 7 + 48 * l ≤
        d / n / 2 * ((n : ℝ) - 1) / 4 ∧ 100 ≤ d / l ^ 8 ∧ d / l ^ 8 * 10 ^ 6 ≤ d / l ^ 7 ∧
      d / l ^ 7 * 10 ^ 6 ≤ d ∧ 40 * l ≤ (d / l ^ 8) ^ 2 / (16 * d) ∧
      400 * (n : ℝ) ≤ d / n / 2 * (κ : ℝ) ^ 2 ∧ 400 * l ≤ d / 16 ∧
      400 * (n : ℝ) ≤ d / n / 16 * (n / l ^ 8) ^ 2 ∧ 4 * l ^ 8 ≤ n := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hn0 : (0 : ℝ) < n := hd0.trans_le hdn
  have mono : ∀ {i j : ℕ}, i ≤ j → l ^ i ≤ l ^ j := fun h => pow_le_pow_right₀ hl1 h
  have hdi : ∀ i : ℕ, i ≤ 29 → 10 ^ 6 * l ^ i ≤ d := by
    intro i hi
    calc 10 ^ 6 * l ^ i ≤ l * l ^ i := by gcongr
      _ = l ^ (i + 1) := by ring
      _ ≤ l ^ 30 := mono (by omega)
      _ ≤ d := hd
  have hx : 10 ^ 6 ≤ (n : ℝ) / l ^ 7 := by
    rw [le_div_iff₀ (by positivity)]
    exact (hdi 7 (by norm_num)).trans hdn
  obtain ⟨κ, k1, k2⟩ : ∃ κ : ℕ, 11 * ((n : ℝ) / l ^ 7) ≤ κ ∧ (κ : ℝ) ≤ 11 * (n / l ^ 7) + 1 :=
    ⟨⌈11 * ((n : ℝ) / l ^ 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have hd8 : d / l ^ 8 * 10 ^ 6 ≤ d / l ^ 7 := by
    calc d / l ^ 8 * 10 ^ 6 ≤ d / l ^ 8 * l := by gcongr
      _ = _ := by field_simp
  have hd7 : d / l ^ 7 * 10 ^ 6 ≤ d := by
    calc d / l ^ 7 * 10 ^ 6 ≤ d / l ^ 7 * l ^ 7 := by
          gcongr; exact hl.trans (le_self_pow₀ hl1 (by norm_num))
      _ = _ := by field_simp
  have hl48 : 10 ^ 6 * l ≤ d / l ^ 7 := by
    rw [le_div_iff₀ (by positivity)]
    calc 10 ^ 6 * l * l ^ 7 = 10 ^ 6 * l ^ 8 := by ring
      _ ≤ d := hdi 8 (by norm_num)
  have hn1 : (1 : ℝ) ≤ n / 100 := by
    have := hdi 0 (by norm_num)
    rw [pow_zero, mul_one] at this
    linarith
  refine ⟨κ, k1, ?_, by linarith, ?_, ?_, hd8, hd7, ?_, ?_, ?_, ?_, ?_⟩
  · have : (4 : ℝ) ≤ κ := by linarith
    exact_mod_cast this
  · have h1 : d / l ^ 7 / (d / (4 * l ^ 7)) + 1 = 5 := by field_simp; norm_num
    have h2 : 4 * (d / n) * κ ≤ 48 * (d / l ^ 7) := by
      calc 4 * (d / n) * κ ≤ 4 * (d / n) * (12 * (n / l ^ 7)) := by gcongr; linarith
        _ = _ := by field_simp; norm_num
    have h3 : d / n / 2 * ((n : ℝ) - 1) / 4 = d / 8 - d / n / 8 := by field_simp; ring
    have h4 : d / n ≤ 1 := by rw [div_le_one hn0]; exact hdn
    have h5 := hdi 0 (by norm_num)
    rw [pow_zero, mul_one] at h5
    rw [h1, h3]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have := hdi 8 (by norm_num)
    have h1 : 0 < l ^ 8 := by positivity
    linarith
  · have h1 : (d / l ^ 8) ^ 2 / (16 * d) = d / (16 * l ^ 16) := by field_simp
    rw [h1, le_div_iff₀ (by positivity)]
    calc 40 * l * (16 * l ^ 16) = 640 * l ^ 17 := by ring
      _ ≤ 10 ^ 6 * l ^ 17 := by gcongr; norm_num
      _ ≤ d := hdi 17 (by norm_num)
  · have h1 : 400 * (n : ℝ) ≤ d / n / 2 * (11 * (n / l ^ 7)) ^ 2 := by
      have h2 : d / n / 2 * (11 * (n / l ^ 7)) ^ 2 = 121 / 2 * n * d / l ^ 14 := by
        field_simp; norm_num
      rw [h2, le_div_iff₀ (by positivity)]
      calc 400 * (n : ℝ) * l ^ 14 = n * (400 * l ^ 14) := by ring
        _ ≤ n * (10 ^ 6 * l ^ 14) := by gcongr; norm_num
        _ ≤ n * d := by gcongr; exact hdi 14 (by norm_num)
        _ ≤ 121 / 2 * n * d := by
            have : 0 < n * d := by positivity
            linarith
    refine h1.trans ?_
    gcongr
  · have := hdi 1 (by norm_num)
    rw [pow_one] at this
    linarith
  · have h2 : d / n / 16 * (n / l ^ 8) ^ 2 = n * d / (16 * l ^ 16) := by field_simp
    rw [h2, le_div_iff₀ (by positivity)]
    calc 400 * (n : ℝ) * (16 * l ^ 16) = n * (6400 * l ^ 16) := by ring
      _ ≤ n * (10 ^ 6 * l ^ 16) := by gcongr; norm_num
      _ ≤ n * d := by gcongr; exact hdi 16 (by norm_num)
  · have := hdi 8 (by norm_num)
    have h1 : 0 < l ^ 8 := by positivity
    linarith

open Classical in
/- A regular reserve from two splittings. -/
private theorem exists_piece {n c κ : ℕ} {ρ l s : ℝ} (hn : 10 ≤ n) (hl : 10 ^ 6 ≤ l)
    (hln : l = Real.log n)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (k1 : 11 * ((n : ℝ) / l ^ 7) ≤ κ)
    (k2 : 4 ≤ κ)
    (k4 : (ρ * n / l ^ 7 / (ρ * n / (4 * l ^ 7)) + 1) * (4 * ρ * κ + 48 * l) + ρ * n / l ^ 7 +
      48 * l ≤ ρ / 2 * ((n : ℝ) - 1) / 4) (k5 : 100 ≤ s) (k6 : s * 10 ^ 6 ≤ ρ * n / l ^ 7)
    (k7 : ρ * n / l ^ 7 * 10 ^ 6 ≤ ρ * n) (k12 : 4 * l ^ 8 ≤ n)
    (hc : |2 * (c : ℝ) - (ρ * n - ρ * n / l ^ 7)| ≤ 4) {D : Finset (Sym2 (Fin n))}
    (hD : D ⊆ completeBoard n)
    (h1 : ∀ v, |(#{y | s(v, y) ∈ D} : ℝ) - ρ * n| < s / 2 + ρ * (1 : ℕ))
    (h2 : UpperPairs (fun x y => s(x, y) ∈ D) (4 * ρ) (48 * Real.log n))
      {S₁ Dc : Finset (Sym2 (Fin n))}
    (hS₁ : S₁ ⊆ D) (e1 : Even₂ n (ρ / 2) κ S₁) (e2 : Even₂ n (ρ / 2) κ (D \ S₁)) (hDc : Dc ⊆ D)
    (e3 : Even₂ n (ρ / 16) (n / l ^ 8) Dc)
    (h3 : ∀ v, |(#{y | s(v, y) ∈ Dc} : ℝ) - ρ / 16 * n| < s / 2 + ρ / 16 * (1 : ℕ))
    (e4 : Even₂ n (15 / 16 * ρ) (n / l ^ 8) (D \ Dc)) : Piece n D (ρ * n) c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl0 : 0 < l := by linarith
  set x := ρ * n / l ^ 7 with hx
  have hx0 : 0 < x := by positivity
  have hc' := abs_le.mp hc
  have hdeg : ∀ v, 2 * c ≤ #{y | s(v, y) ∈ D} := by
    intro v
    have h4 := (abs_lt.mp (h1 v)).1
    push_cast at h4
    have h5 : ((2 * c : ℕ) : ℝ) ≤ #{y | s(v, y) ∈ D} := by push_cast; linarith
    exact_mod_cast h5
  let f : Fin n → ℕ := fun v => #{y | s(v, y) ∈ D} - 2 * c
  have hfe : ∀ v, (f v : ℝ) = #{y | s(v, y) ∈ D} - 2 * c := fun v => by
    simp only [f]; rw [Nat.cast_sub (hdeg v)]; push_cast; ring
  have hflow : ∀ v, x / 2 + 1 ≤ f v := fun v => by
    have h4 := (abs_lt.mp (h1 v)).1
    push_cast at h4
    rw [hfe]; linarith
  have hfup : ∀ v, (f v : ℝ) + 1 ≤ 2 * x := fun v => by
    have h4 := (abs_lt.mp (h1 v)).2
    push_cast at h4
    rw [hfe]; linarith
  have hDd : ∀ e ∈ D, ¬ e.IsDiag := fun e he => not_isDiag_of_mem_completeBoard (hD he)
  have hfeven : Even (∑ v, f v) := by
    have h4 : ∑ v, f v + ∑ _v : Fin n, 2 * c = 2 * #D := by
      rw [← sum_pairDeg hDd, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have h5 := hdeg v
      rw [pairDeg_eq_card_nbrs]
      simp only [f]
      have h6 : #{y | s(v, y) ∈ D} = #{y | s(v, y) ∈ D} := rfl
      convert Nat.sub_add_cancel h5
    have h5 : Even (∑ v, f v + ∑ _v : Fin n, 2 * c) := by rw [h4]; exact even_two_mul _
    refine (Nat.even_add.mp h5).mpr ?_
    rw [sum_const, smul_eq_mul]
    exact (even_two_mul c).mul_left _
  have hδ : 2 * (ρ * n / (4 * l ^ 7)) = x / 2 := by rw [hx]; field_simp; norm_num
  have hup : UpperPairs (fun x y => s(x, y) ∈ D) (4 * ρ) (48 * l) := by rw [hln]; exact h2
  obtain ⟨Rm, r1, r2⟩ := exists_removal_set (x₀ := ⟨0, by omega⟩) (E := x)
    (δ := ρ * n / (4 * l ^ 7)) hS₁ (by positivity) k2 e1 e2 hup (by positivity) (by positivity)
    hfeven (by positivity) (fun v _ => by rw [hδ]; exact hflow v) hfup (by
      calc x ≤ 3 / 16 * (ρ / 2) * (11 * (n / l ^ 7)) := by
            have h4 : 3 / 16 * (ρ / 2) * (11 * (n / l ^ 7)) = 33 / 32 * x := by rw [hx]; ring
            rw [h4]; linarith
        _ ≤ _ := by gcongr) k4
  have hR := isReserve_of_removal (Rm := Rm) (E := x) hn hl hln hρ k12 hup e3 e4
    (fun v => by rw [r2]; linarith [hfup v]) le_rfl
  have hunion : (D \ Dc) \ Rm ∪ Dc \ Rm = D \ Rm := by
    ext e
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (h | h)
      · exact ⟨h.1.1, h.2⟩
      · exact ⟨hDc h.1, h.2⟩
    · intro h
      by_cases h4 : e ∈ Dc
      · exact .inr ⟨h4, h.2⟩
      · exact .inl ⟨⟨h.1, h4⟩, h.2⟩
  have hdegP : ∀ v, #{u | s(v, u) ∈ D \ Rm} = 2 * c := by
    intro v
    have h4 : #{u | s(v, u) ∈ D \ Rm} + #{u | s(v, u) ∈ Rm} = #{u | s(v, u) ∈ D} := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext u
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_sdiff]
        constructor
        · rintro (h | h)
          · exact h.1
          · exact r1 h
        · intro h
          by_cases h5 : s(v, u) ∈ Rm
          · exact .inr h5
          · exact .inl ⟨h, h5⟩
      · rw [disjoint_left]
        intro u hu hu'
        exact (mem_sdiff.mp (mem_filter.mp hu).2).2 (mem_filter.mp hu').2
    have h5 := r2 v
    have h6 := hdeg v
    simp only [f] at h5
    omega
  refine ⟨(D \ Dc) \ Rm, Dc \ Rm, by rw [hunion]; exact sdiff_subset, hR,
    fun v => by rw [hunion]; exact hdegP v, fun v => ?_⟩
  have h4 : #{u | s(v, u) ∈ D \ Rm} ≤ #{p | s(v, p) ∈ (D \ Dc) \ Rm} + #{u | s(v, u) ∈ Dc} := by
    refine le_trans (card_le_card fun u hu => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_sdiff, mem_univ, true_and] at hu ⊢
    by_cases h5 : s(v, u) ∈ Dc
    · exact .inr h5
    · exact .inl ⟨⟨hu.1, h5⟩, hu.2⟩
  rw [hdegP v] at h4
  have h5 : (2 * (c : ℝ)) ≤ #{p | s(v, p) ∈ (D \ Dc) \ Rm} + #{u | s(v, u) ∈ Dc} := by
    exact_mod_cast h4
  have h6 := (abs_lt.mp (h3 v)).2
  push_cast at h6
  linarith

open Classical in
/-- The events that make a random graph a good source of reserves. -/
structure Splits (n : ℕ) (D : Finset (Sym2 (Fin n))) (ρ l s : ℝ) (κ : ℕ) : Prop where
  deg : ∀ v, |(#{y | s(v, y) ∈ D} : ℝ) - ρ * n| < s / 2 + ρ * (1 : ℕ)
  upper : UpperPairs (fun x y => s(x, y) ∈ D) (4 * ρ) (48 * Real.log n)
  halves : ∃ S₁ ⊆ D, Even₂ n (ρ / 2) κ S₁ ∧ Even₂ n (ρ / 2) κ (D \ S₁)
  small : ∃ Dc ⊆ D, (Even₂ n (ρ / 16) (n / l ^ 8) Dc ∧
    ∀ v, |(#{y | s(v, y) ∈ Dc} : ℝ) - ρ / 16 * n| < s / 2 + ρ / 16 * (1 : ℕ)) ∧
      Even₂ n (15 / 16 * ρ) (n / l ^ 8) (D \ Dc)

open Classical in
/-- Under the stated order, rate and scale hypotheses, a random board subset of density `ρ` fails
the splitting conditions with probability at most `50 / n³`. -/
theorem pr_not_splits_le {n κ : ℕ} {ρ l : ℝ} (hn : 100 ≤ n) (hl : 10 ^ 6 ≤ l)
    (hlq : l = Real.log n) (hρ1 : ρ ≤ 1) (hd : l ^ 30 ≤ ρ * n) (k2 : 4 ≤ κ)
    (k5 : 100 ≤ ρ * n / l ^ 8) (k6 : ρ * n / l ^ 8 * 10 ^ 6 ≤ ρ * n / l ^ 7)
    (k7 : ρ * n / l ^ 7 * 10 ^ 6 ≤ ρ * n) (k8 : 40 * l ≤ (ρ * n / l ^ 8) ^ 2 / (16 * (ρ * n)))
    (k9 : 400 * (n : ℝ) ≤ ρ / 2 * (κ : ℝ) ^ 2) (k10 : 400 * l ≤ ρ * n / 16)
    (k11 : 400 * (n : ℝ) ≤ ρ / 16 * (n / l ^ 8) ^ 2) :
    pr (completeBoard n) ρ (fun D => ¬ Splits n D ρ l (ρ * n / l ^ 8) κ) ≤ 50 / (n : ℝ) ^ 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 < l := by linarith
  have hd0 : 0 < ρ * n := lt_of_lt_of_le (by positivity) hd
  have hρ0 : 0 < ρ := pos_of_mul_pos_left hd0 hn0.le
  -- the four events
  set s := ρ * n / l ^ 8 with hs
  have E1 : pr (completeBoard n) ρ (fun D => ∃ v, s / 2 + ρ * (1 : ℕ) ≤
      |(#{y | s(v, y) ∈ D} : ℝ) - ρ * n|) ≤ 1 / (n : ℝ) ^ 3 := by
    refine (pr_degree_deviation
      (fun v => card_not_mem_completeBoard v) hρ0.le hρ1 (by linarith) (by linarith)).trans
      (large_deviation hn1 ?_)
    rw [← hlq]
    have h1 : (s / 2) ^ 2 / (4 * (ρ * n)) = s ^ 2 / (16 * (ρ * n)) := by field_simp; norm_num
    rw [h1]; linarith
  have E2 := pr_not_upper_le (n := n) (by omega) hρ0.le hρ1
  have E3 := (pr_no_split_le hρ0.le hρ1 (q := 1 / 2) (by norm_num) (by norm_num) (completeBoard n)
    (fun S => ¬ Even₂ n (ρ / 2) κ S) fun S => ¬ Even₂ n (ρ / 2) κ S)
  have hhalf : ρ * (1 - 1 / 2) = ρ / 2 := by ring
  have hhalf' : ρ * (1 / 2) = ρ / 2 := by ring
  rw [hhalf, hhalf'] at E3
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have E3' : pr (completeBoard n) (ρ / 2) (fun S => ¬ Even₂ n (ρ / 2) κ S) ≤ 6 / (n : ℝ) ^ 3 :=
    pr_not_even_le (by omega) (by positivity) (by linarith) hκ0 k9 (by rw [← hlq]; linarith)
  have E4 := (pr_no_split_le hρ0.le hρ1 (q := 1 / 16) (by norm_num) (by norm_num) (completeBoard n)
    (fun S => ¬ Even₂ n (ρ / 16) (n / l ^ 8) S ∨ ∃ v, s / 2 + ρ / 16 * (1 : ℕ) ≤
      |(#{y | s(v, y) ∈ S} : ℝ) - ρ / 16 * n|) fun S => ¬ Even₂ n (15 / 16 * ρ) (n / l ^ 8) S)
  have h16 : ρ * (1 - 1 / 16) = 15 / 16 * ρ := by ring
  have h16' : ρ * (1 / 16) = ρ / 16 := by ring
  rw [h16, h16'] at E4
  have E4a : pr (completeBoard n) (ρ / 16) (fun S => ¬ Even₂ n (ρ / 16) (n / l ^ 8) S) ≤
      6 / (n : ℝ) ^ 3 :=
    pr_not_even_le (by omega) (by positivity) (by linarith) (by positivity) k11
      (by rw [← hlq]; linarith)
  have E4b : pr (completeBoard n) (ρ / 16) (fun D => ∃ v, s / 2 + ρ / 16 * (1 : ℕ) ≤
      |(#{y | s(v, y) ∈ D} : ℝ) - ρ / 16 * n|) ≤ 1 / (n : ℝ) ^ 3 := by
    refine (pr_degree_deviation
      (fun v => card_not_mem_completeBoard v) (by positivity) (by linarith) (by linarith)
      (by linarith)).trans (large_deviation hn1 ?_)
    rw [← hlq]
    have h1 : (s / 2) ^ 2 / (4 * (ρ / 16 * n)) = 16 * (s ^ 2 / (16 * (ρ * n))) := by
      field_simp; norm_num
    rw [h1]; linarith
  have E4c : pr (completeBoard n) (15 / 16 * ρ) (fun S =>
      ¬ Even₂ n (15 / 16 * ρ) (n / l ^ 8) S) ≤ 6 / (n : ℝ) ^ 3 := by
    refine pr_not_even_le (by omega) (by positivity) (by linarith) (by positivity) ?_
      (by rw [← hlq]; linarith)
    refine k11.trans ?_
    gcongr
    linarith
  have E4d := pr_or_le (E := completeBoard n) (ρ := ρ / 16)
    (A := fun S => ¬ Even₂ n (ρ / 16) (n / l ^ 8) S)
    (B := fun S => ∃ v, s / 2 + ρ / 16 * (1 : ℕ) ≤ |(#{y | s(v, y) ∈ S} : ℝ) - ρ / 16 * n|)
    (by positivity) (by linarith)
  -- the events
  have F1 := (pr_or_le (E := completeBoard n) hρ0.le hρ1).trans (add_le_add E3 E4)
  have F2 := (pr_or_le (E := completeBoard n) hρ0.le hρ1).trans (add_le_add E2 F1)
  have F3 := (pr_or_le (E := completeBoard n) hρ0.le hρ1).trans (add_le_add E1 F2)
  refine le_trans (pr_mono hρ0.le hρ1 fun D hD hno => ?_) (F3.trans ?_)
  · by_contra hall
    simp only [not_or, not_not] at hall
    obtain ⟨c1, c2, ⟨S₁, c3, c4, c5⟩, ⟨Dc, c6, ⟨c7, c8⟩, c9⟩⟩ := hall
    push Not at c1 c8
    exact hno ⟨fun v => c1 v, c2, ⟨S₁, c3, c4, c5⟩, ⟨Dc, c6, ⟨c7, fun v => c8 v⟩, c9⟩⟩
  · have h1 : 1 / (n : ℝ) ^ 3 + (8 / (n : ℝ) ^ 3 + (6 / (n : ℝ) ^ 3 + 6 / (n : ℝ) ^ 3 +
        ((6 / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3) + 6 / (n : ℝ) ^ 3))) = 34 / (n : ℝ) ^ 3 := by ring
    have h2 : 34 / (n : ℝ) ^ 3 ≤ 50 / (n : ℝ) ^ 3 := by gcongr; norm_num
    linarith

open Classical in
/-- For sufficiently large `n`, if `ρ ≤ 1`, `ρ n ≥ (log n) ^ 30` and `2c` is within four of
`ρ n - ρ n / (log n) ^ 7`, a board subset of density `ρ` fails `Piece` at scale `ρ n` and index `c`
with probability at most `50 / n³`. -/
theorem pr_no_piece_le : ∀ᶠ n : ℕ in Filter.atTop, ∀ (ρ : ℝ) (c : ℕ), ρ ≤ 1 →
    Real.log n ^ 30 ≤ ρ * n → |2 * (c : ℝ) - (ρ * n - ρ * n / Real.log n ^ 7)| ≤ 4 →
    pr (completeBoard n) ρ (fun D => ¬ Piece n D (ρ * n) c) ≤ 50 / (n : ℝ) ^ 3 := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (10 ^ 6), Filter.eventually_ge_atTop 100] with n hl hn
    ρ c hρ1 hd hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨l, hlq⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hlq] at hl hd hc
  have hl0 : 0 < l := by linarith
  have hd0 : 0 < ρ * n := lt_of_lt_of_le (by positivity) hd
  have hρ0 : 0 < ρ := pos_of_mul_pos_left hd0 hn0.le
  have hdn : ρ * n ≤ n := by nlinarith
  have hdq : ρ * n / n = ρ := by field_simp
  obtain ⟨κ, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ := piece_numerics hl hd hdn
  rw [hdq] at k4 k9 k11
  refine le_trans (pr_mono hρ0.le hρ1 (B := fun D => ¬ Splits n D ρ l (ρ * n / l ^ 8) κ)
    fun D hD hno h => hno ?_) (pr_not_splits_le hn hl hlq hρ1 hd k2 k5 k6 k7 k8 k9 k10 k11)
  obtain ⟨c1, c2, ⟨S₁, c3, c4, c5⟩, ⟨Dc, c6, ⟨c7, c8⟩, c9⟩⟩ := h
  exact exists_piece (κ := κ) (s := ρ * n / l ^ 8) (by omega) hl hlq hρ0 hρ1 k1 k2 k4 k5 k6 k7
    k12 hc hD c1 c2 c3 c4 c5 c6 c7 c8 c9

end MathlibExt.GraphTheory.HamiltonCyclePacking
