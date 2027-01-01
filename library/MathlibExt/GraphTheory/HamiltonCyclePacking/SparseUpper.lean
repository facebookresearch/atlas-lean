/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Jumbled
public import MathlibExt.GraphTheory.HamiltonCyclePacking.ProductLaw
public import MathlibExt.GraphTheory.HamiltonCyclePacking.ColourSplit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation
import MathlibExt.GraphTheory.HamiltonCyclePacking.LocalLemma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Few pairs between small sets of a sparse random graph
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- For `0 ≤ ρ ≤ 1` and `t ≥ 0`, the probability of selecting at least `T` elements of `F` from `E`
is at most `exp (ρ * #F * exp t - t T)`. -/
theorem pr_card_ge_le {α : Type*} [DecidableEq α] {E F : Finset α} {ρ t T : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (ht : 0 ≤ t) :
    pr E ρ (fun S => T ≤ #(S ∩ F)) ≤ Real.exp (ρ * #F * Real.exp t - t * T) := by
  classical
  have h2 : pr E ρ (fun S => T ≤ #(S ∩ F)) ≤
      ex E ρ fun S => Real.exp (-(t * T)) * Real.exp (t * #(S ∩ F)) := by
    rw [pr_eq_ex]
    refine ex_mono h0 h1 fun S _ => ?_
    by_cases h : T ≤ #(S ∩ F)
    · rw [ite_eq_left h, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left h ht
      linarith
    · rw [ite_eq_right h]; positivity
  refine h2.trans ?_
  rw [ex_const_mul, ex_exp_card]
  have h3 : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht]
  have h4 : 1 + ρ * (Real.exp t - 1) ≤ Real.exp (ρ * Real.exp t) := by
    have := Real.add_one_le_exp (ρ * Real.exp t)
    linarith
  have h5 : 1 ≤ 1 + ρ * (Real.exp t - 1) := by have := mul_nonneg h0 h3; linarith
  calc Real.exp (-(t * T)) * (1 + ρ * (Real.exp t - 1)) ^ #(E ∩ F) ≤
        Real.exp (-(t * T)) * Real.exp (ρ * Real.exp t) ^ #F := by
        gcongr
        refine (pow_le_pow_right₀ h5 (card_le_card inter_subset_right)).trans ?_
        gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- The entropy `x log (e n / x)`. -/
private noncomputable def entr (n : ℕ) (x : ℕ) : ℝ := x * (1 + Real.log n - Real.log x)

private theorem entr_mono {n x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ n) :
    entr n x ≤ entr n y := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y := by exact_mod_cast hx.trans_le hxy
  have hyn : Real.log y ≤ Real.log n := Real.log_le_log hy' (by exact_mod_cast hy)
  have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have h1 : Real.log y - Real.log x ≤ y / x - 1 := by
    rw [← Real.log_div hy'.ne' hx'.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have h2 : x * (Real.log y - Real.log x) ≤ y - x := by
    calc x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := by gcongr
      _ = _ := by field_simp
  have h3 : 0 ≤ ((y : ℝ) - x) * (Real.log n - Real.log y) :=
    mul_nonneg (by linarith) (by linarith)
  unfold entr
  nlinarith

/- The number of sets of a given size. -/
private theorem choose_le_exp_entr {n x : ℕ} (hx : 0 < x) (hn : 0 < n) :
    (n.choose x : ℝ) ≤ Real.exp (entr n x) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.pow_div_factorial_le_exp (x : ℝ) hx'.le x
  have h2 : (0 : ℝ) < x.factorial := by exact_mod_cast x.factorial_pos
  refine (Nat.choose_le_pow_div (α := ℝ) x n).trans ?_
  have h3 : Real.exp (entr n x) = Real.exp x * (n : ℝ) ^ x / (x : ℝ) ^ x := by
    have e1 : entr n x = x + (x * Real.log n - x * Real.log x) := by unfold entr; ring
    rw [e1, Real.exp_add, Real.exp_sub, mul_comm (x : ℝ) (Real.log n), Real.exp_mul,
      Real.exp_log hn', mul_comm (x : ℝ) (Real.log x), Real.exp_mul, Real.exp_log hx',
      Real.rpow_natCast, Real.rpow_natCast, mul_div_assoc]
  rw [h3, div_le_div_iff₀ h2 (by positivity)]
  rw [div_le_iff₀ h2] at h1
  calc (n : ℝ) ^ x * (x : ℝ) ^ x ≤ (n : ℝ) ^ x * (Real.exp x * x.factorial) := by gcongr
    _ = _ := by ring

/- The sum of the weights of all nonempty sets. -/
private theorem sum_exp_entr_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅, Real.exp (-(4 * entr n #X)) ≤
      1 / (n : ℝ) ^ 2 := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅, Real.exp (-(4 * entr n #X)) =
      ∑ x ∈ Icc 1 n, ∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅ with #X = x,
        Real.exp (-(4 * entr n #X)) :=
    (sum_fiberwise_of_maps_to (fun X hX => mem_Icc.mpr
      ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hX)), by
        simpa using card_le_univ X⟩) _).symm
  rw [h1]
  have h2 : ∀ x ∈ Icc 1 n, ∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅ with #X = x,
      Real.exp (-(4 * entr n #X)) ≤ 1 / (n : ℝ) ^ 3 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_Icc.mp hx
    have h3 : ∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅ with #X = x,
        Real.exp (-(4 * entr n #X)) ≤ n.choose x * Real.exp (-(4 * entr n x)) := by
      rw [sum_congr rfl fun X hX => by rw [(mem_filter.mp hX).2], sum_const, nsmul_eq_mul]
      gcongr
      have h4 : #{X ∈ (univ : Finset (Finset (Fin n))).erase ∅ | #X = x} ≤
          #(powersetCard x (univ : Finset (Fin n))) := card_le_card fun X hX =>
        mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hX).2⟩
      rwa [card_powersetCard, card_univ, Fintype.card_fin] at h4
    refine h3.trans ?_
    calc (n.choose x : ℝ) * Real.exp (-(4 * entr n x)) ≤
          Real.exp (entr n x) * Real.exp (-(4 * entr n x)) := by
          gcongr; exact choose_le_exp_entr hx1 hn
      _ = Real.exp (-(3 * entr n x)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(3 * Real.log n)) := by
          refine Real.exp_le_exp.mpr ?_
          have h4 := entr_mono (n := n) one_pos hx1 hx2
          have h5 : entr n 1 = 1 + Real.log n := by simp [entr]
          rw [h5] at h4
          linarith
      _ = 1 / (n : ℝ) ^ 3 := by
          rw [Real.exp_neg, one_div]
          congr 1
          rw [mul_comm, Real.exp_mul, Real.exp_log hn']
          norm_cast
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  refine le_of_eq ?_
  field_simp

/- The exponent for one pair of sets. -/
private theorem sparse_exponent {n x y m : ℕ} {q τ l₂ : ℝ} (hn : 1 ≤ n) (hx : 0 < x) (hy : 0 < y)
    (hxm : x ≤ m) (hym : y ≤ m) (hm : m = x ∨ m = y) (hmn : m ≤ n) (hq : 0 ≤ q) (hl₂ : 1 ≤ l₂)
    (hd : q * n ≤ Real.exp l₂) (hτ : 100 * l₂ ≤ τ) : ∃ t : ℝ, 0 ≤ t ∧
      q * (x * y) * Real.exp t - t * ((8 * q * x * y + τ * (x + y)) / 2) ≤ -(8 * entr n m) := by
  have hm0 : 0 < m := hx.trans_le hxm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hxr : (x : ℝ) ≤ m := by exact_mod_cast hxm
  have hyr : (y : ℝ) ≤ m := by exact_mod_cast hym
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hmxy : (m : ℝ) ≤ x + y := by rcases hm with h | h <;> rw [h] <;> linarith
  have hτ0 : 0 < τ := by linarith
  set Λ := Real.log n - Real.log m with hΛ
  have hΛ0 : 0 ≤ Λ := sub_nonneg.mpr (Real.log_le_log hm' (by exact_mod_cast hmn))
  have hent : entr n m = m * (1 + Λ) := by unfold entr; rw [hΛ]; ring
  have hqxy : 0 ≤ q * (x * y) := by positivity
  rw [hent]
  rcases le_total Λ (2 * l₂) with h | h
  · refine ⟨1, zero_le_one, ?_⟩
    have h1 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
    have h2 : q * (x * y) * Real.exp 1 ≤ q * (x * y) * 4 := by gcongr
    have h3 : 100 * l₂ * m ≤ τ * (x + y) := by gcongr
    have h4 : (m : ℝ) * Λ ≤ m * (2 * l₂) := by gcongr
    have h5 : (m : ℝ) * 1 ≤ m * l₂ := by gcongr
    nlinarith
  · refine ⟨Λ / 2, by positivity, ?_⟩
    have h1 : q * (x * y) * Real.exp (Λ / 2) ≤ m := by
      have h2 : Real.exp (Λ / 2) * Real.exp (Λ / 2) * m = n := by
        rw [← Real.exp_add, add_halves, hΛ, Real.exp_sub, Real.exp_log hn', Real.exp_log hm']
        field_simp
      have h3 : q * n ≤ Real.exp (Λ / 2) := hd.trans (Real.exp_le_exp.mpr (by linarith))
      have h4 : q * m * Real.exp (Λ / 2) ≤ 1 := by
        have h5 : q * m * Real.exp (Λ / 2) * Real.exp (Λ / 2) ≤ 1 * Real.exp (Λ / 2) := by
          calc q * m * Real.exp (Λ / 2) * Real.exp (Λ / 2) =
              q * (Real.exp (Λ / 2) * Real.exp (Λ / 2) * m) := by ring
            _ = q * n := by rw [h2]
            _ ≤ _ := by rw [one_mul]; exact h3
        exact le_of_mul_le_mul_right h5 (Real.exp_pos _)
      calc q * (x * y) * Real.exp (Λ / 2) ≤ q * (m * m) * Real.exp (Λ / 2) := by gcongr
        _ = q * m * Real.exp (Λ / 2) * m := by ring
        _ ≤ 1 * m := by gcongr
        _ = m := one_mul _
    have h2 : 100 * m ≤ τ * (x + y) := by
      calc (100 : ℝ) * m ≤ 100 * l₂ * m := by gcongr; linarith
        _ ≤ _ := by gcongr
    have h3 : Λ / 2 * (100 * m / 2) ≤ Λ / 2 * ((8 * q * x * y + τ * (x + y)) / 2) := by
      gcongr
      have : 0 ≤ 8 * q * x * y := by positivity
      linarith
    have h4 : (m : ℝ) * 2 ≤ m * Λ := by gcongr; linarith
    nlinarith

/-- Under the stated sparse degree and error hypotheses, a board subset of density `q` fails
`UpperPairs` with parameters `8q` and `τ` with probability at most `1 / n⁴`. -/
theorem pr_not_upper_sparse_le {n : ℕ} (hn : 1 ≤ n) {q τ l₂ : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hl₂ : 1 ≤ l₂) (hd : q * n ≤ Real.exp l₂) (hτ : 100 * l₂ ≤ τ) :
    pr (completeBoard n) q (fun S => ¬ UpperPairs (fun x y => s(x, y) ∈ S) (8 * q) τ) ≤
      1 / (n : ℝ) ^ 4 := by
  classical
  let F : Finset (Fin n) × Finset (Fin n) → Finset (Sym2 (Fin n)) := fun P =>
    (P.1 ×ˢ P.2).image fun e => s(e.1, e.2)
  let I : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((univ : Finset (Finset (Fin n))).erase ∅) ×ˢ ((univ : Finset (Finset (Fin n))).erase ∅)
  let B : Finset (Fin n) × Finset (Fin n) → ℝ := fun P =>
    (8 * q * #P.1 * #P.2 + τ * (#P.1 + #P.2)) / 2
  have hsub : ∀ S ⊆ completeBoard n, ¬ UpperPairs (fun x y => s(x, y) ∈ S) (8 * q) τ →
      ∃ P ∈ I, B P ≤ #(S ∩ F P) := by
    intro S hS h
    unfold UpperPairs at h
    push Not at h
    obtain ⟨X, Y, hXY⟩ := h
    have hc : pairCount (fun x y => s(x, y) ∈ S) X Y ≤ 2 * #(S ∩ F (X, Y)) :=
      pairCount_le_of_mem fun x hx y hy h1 => mem_inter.mpr ⟨h1,
        mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩
    have hc' : (pairCount (fun x y => s(x, y) ∈ S) X Y : ℝ) ≤ 2 * #(S ∩ F (X, Y)) := by
      exact_mod_cast hc
    have h0 : (0 : ℝ) < pairCount (fun x y => s(x, y) ∈ S) X Y :=
      lt_of_le_of_lt (by have : 0 ≤ τ := by linarith
                         positivity) hXY
    have hne : X ≠ ∅ ∧ Y ≠ ∅ := by
      constructor
      · rintro rfl; simp [pairCount] at h0
      · rintro rfl; simp [pairCount] at h0
    refine ⟨(X, Y), mem_product.mpr ⟨mem_erase.mpr ⟨hne.1, mem_univ _⟩,
      mem_erase.mpr ⟨hne.2, mem_univ _⟩⟩, ?_⟩
    simp only [B]
    linarith
  have hone : ∀ P ∈ I, pr (completeBoard n) q (fun S => B P ≤ #(S ∩ F P)) ≤
      Real.exp (-(4 * entr n #P.1)) * Real.exp (-(4 * entr n #P.2)) := by
    intro P hP
    obtain ⟨h1, h2⟩ := mem_product.mp hP
    have x0 : 0 < #P.1 := card_pos.mpr (nonempty_iff_ne_empty.mpr (ne_of_mem_erase h1))
    have y0 : 0 < #P.2 := card_pos.mpr (nonempty_iff_ne_empty.mpr (ne_of_mem_erase h2))
    have xn : #P.1 ≤ n := by simpa using card_le_univ P.1
    have yn : #P.2 ≤ n := by simpa using card_le_univ P.2
    obtain ⟨t, ht, ht'⟩ := sparse_exponent (m := max #P.1 #P.2) hn x0 y0 (le_max_left _ _)
      (le_max_right _ _) (max_choice _ _) (max_le xn yn) hq hl₂ hd hτ
    refine (pr_card_ge_le hq hq1 ht).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hF : (#(F P) : ℝ) ≤ #P.1 * #P.2 := by
      have : #(F P) ≤ #P.1 * #P.2 := by rw [← card_product]; exact card_image_le
      exact_mod_cast this
    have h3 : q * #(F P) * Real.exp t ≤ q * (#P.1 * #P.2) * Real.exp t := by gcongr
    have h4 := entr_mono (n := n) x0 (le_max_left #P.1 #P.2) (max_le xn yn)
    have h5 := entr_mono (n := n) y0 (le_max_right #P.1 #P.2) (max_le xn yn)
    simp only [B]
    linarith
  calc _ ≤ pr (completeBoard n) q (fun S => ∃ P ∈ I, B P ≤ #(S ∩ F P)) := pr_mono hq hq1 hsub
    _ ≤ ∑ P ∈ I, Real.exp (-(4 * entr n #P.1)) * Real.exp (-(4 * entr n #P.2)) :=
        (pr_exists_le _ _ hq hq1).trans (sum_le_sum hone)
    _ = (∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅, Real.exp (-(4 * entr n #X))) *
          ∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅, Real.exp (-(4 * entr n #X)) := by
        rw [sum_product, sum_mul_sum]
    _ ≤ 1 / (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) := by
        have h0 : 0 ≤ ∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          Real.exp (-(4 * entr n #X)) := sum_nonneg fun _ _ => (Real.exp_pos _).le
        have := sum_exp_entr_le hn
        gcongr
    _ = _ := by ring

end MathlibExt.GraphTheory.HamiltonCyclePacking
