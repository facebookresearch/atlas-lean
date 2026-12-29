/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.SparsePivots
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import MathlibExt.GraphTheory.HamiltonCyclePacking.HostHam
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Bounds for the potential and for the number of pairs
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- For `θ > 0`, sufficiently large `r` satisfies `r ≥ 100`, `θ r ≥ 200` and
`0 ≤ 2000000 log (5r) ≤ θ r`. -/
theorem sparse_numerics₁ {θ : ℝ} (hθ0 : 0 < θ) : ∀ᶠ r : ℝ in Filter.atTop,
    100 ≤ r ∧ 200 ≤ θ * r ∧ 2000000 * Real.log (5 * r) ≤ θ * r ∧ 0 ≤ Real.log (5 * r) := by
  have h1 : Filter.Tendsto (fun r : ℝ => θ * r) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hθ0 Filter.tendsto_id
  have h2 : (fun r : ℝ => Real.log (5 * r)) =o[Filter.atTop] fun r : ℝ => r := by
    have h3 := Real.isLittleO_log_id_atTop.comp_tendsto
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 5) Filter.tendsto_id)
    have h4 : (fun r : ℝ => 5 * r) =O[Filter.atTop] fun r : ℝ => r :=
      Asymptotics.isBigO_const_mul_self 5 _ _
    exact h3.trans_isBigO h4
  filter_upwards [Filter.eventually_ge_atTop 100, h1.eventually_ge_atTop 200,
    h2.bound (show 0 < θ / 2000000 by positivity)] with r r1 r2 r3
  have h5 : 0 ≤ Real.log (5 * r) := Real.log_nonneg (by linarith)
  refine ⟨r1, r2, ?_, h5⟩
  rw [Real.norm_of_nonneg h5, Real.norm_of_nonneg (by linarith)] at r3
  linarith

/-- Under the sparse-stage size and exponential bounds, a growth factor `g ≥ 1` satisfies the
stated potential and loss inequalities. -/
theorem sparse_growth {n a r' : ℕ} {A c r Λ η lam : ℝ} (hn : 0 < n) (hη : 0 < η)
    (hlam : lam = 400 / η) (hl : η * Real.log n ≤ r) (ha : (a : ℝ) ≤ Λ * r) (hr1 : 100 ≤ r)
    (hΛ : 0 ≤ Λ) (hrΛ : Λ * η ≤ r) (hr' : (r' : ℝ) ≤ 102 / 100 * r) (hc : c = 5 * Real.log (5 * r))
    (hA0 : 0 ≤ A) (hA : A * Λ ≤ lam / 400) : ∃ g : ℝ, 1 ≤ g ∧
      Real.exp A ≤ g * (1 - 12 * (3 * r') * Real.exp (-c)) ∧
      12 * (3 * (r' : ℝ)) * Real.exp (-c) < 1 ∧ 8 * ((r' : ℝ) * (3 * r') + 1) * Real.exp (-c) ≤ 1 ∧
      (n : ℝ) * g ^ a ≤ Real.exp (lam * (r / 100)) := by
  have hr0 : 0 < r := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr'0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
  have he : Real.exp (-c) = 1 / (5 * r) ^ 5 := by
    rw [hc, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by positivity), one_div]
    norm_cast
  have hr2 : r ^ 2 * 100 ^ 3 ≤ r ^ 5 := by
    calc r ^ 2 * 100 ^ 3 ≤ r ^ 2 * r ^ 3 := by gcongr
      _ = r ^ 5 := by ring
  have hr3 : r * 100 ^ 4 ≤ r ^ 5 := by
    calc r * 100 ^ 4 ≤ r * r ^ 4 := by gcongr
      _ = r ^ 5 := by ring
  obtain ⟨x, hx⟩ : ∃ x, x = 12 * (3 * (r' : ℝ)) * Real.exp (-c) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 / (10 * r) := by
    rw [hx, he, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 12 * (3 * (r' : ℝ)) * (10 * r) ≤ 12 * (3 * (102 / 100 * r)) * (10 * r) := by gcongr
      _ = 3672 / 10 * r ^ 2 := by ring
      _ ≤ 1 * (5 * r) ^ 5 := by nlinarith
  have hx2 : x ≤ 1 / 2 := hx1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  refine ⟨Real.exp A * (1 + 2 * x), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 1 ≤ Real.exp A := Real.one_le_exp hA0
    nlinarith
  · rw [← hx]
    have h1 : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
    calc Real.exp A = Real.exp A * 1 := (mul_one _).symm
      _ ≤ Real.exp A * ((1 + 2 * x) * (1 - x)) := by gcongr
      _ = _ := by ring
  · rw [← hx]; linarith
  · rw [he, mul_one_div, div_le_one (by positivity)]
    calc 8 * ((r' : ℝ) * (3 * r') + 1) ≤ 8 * (102 / 100 * r * (3 * (102 / 100 * r)) + 1) := by
          gcongr
      _ ≤ (5 * r) ^ 5 := by nlinarith
  · have h1 : (1 + 2 * x) ^ a ≤ Real.exp (2 * x * a) := by
      calc (1 + 2 * x) ^ a ≤ Real.exp (2 * x) ^ a := by
            gcongr; linarith [Real.add_one_le_exp (2 * x)]
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : 2 * x * a ≤ r / η := by
      have h3 : 2 * x * a ≤ 2 * (1 / (10 * r)) * (Λ * r) := by gcongr
      have h4 : 2 * (1 / (10 * r)) * (Λ * r) = Λ / 5 := by field_simp; ring
      have h5 : Λ ≤ r / η := by rw [le_div_iff₀ hη]; exact hrΛ
      linarith
    have h3 : Real.log n ≤ r / η := by rw [le_div_iff₀ hη]; linarith
    have h4 : a * A ≤ r / η := by
      calc (a : ℝ) * A ≤ Λ * r * A := by gcongr
        _ = A * Λ * r := by ring
        _ ≤ lam / 400 * r := by gcongr
        _ = r / η := by rw [hlam]; field_simp
    calc (n : ℝ) * (Real.exp A * (1 + 2 * x)) ^ a =
        Real.exp (Real.log n) * (Real.exp (a * A) * (1 + 2 * x) ^ a) := by
          rw [Real.exp_log hn', mul_pow, ← Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log n) * (Real.exp (a * A) * Real.exp (2 * x * a)) := by gcongr
      _ = Real.exp (Real.log n + (a * A + 2 * x * a)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have h5 : lam * (r / 100) = 4 * (r / η) := by rw [hlam]; field_simp; norm_num
          have h6 : 0 ≤ r / η := by positivity
          rw [h5]; linarith

/-- Under the stated degree, order and count assumptions, `T` is bounded by both `18 Λ n √r` and
`18 Λ n r`. -/
theorem sparse_arcs {T n r Λ : ℝ} (hΛ : 1 ≤ Λ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (hT : T ≤ 17 * n * √(Λ * r) + Λ * r) : T ≤ 18 * Λ * n * √r ∧ T ≤ 18 * Λ * n * r := by
  have hΛ0 : 0 < Λ := by linarith
  have hr0 : 0 < r := by linarith
  have hn0 : 0 < n := by linarith
  have hself : ∀ x : ℝ, 1 ≤ x → √x ≤ x := fun x hx => by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsr : √(Λ * r) ≤ Λ * √r := by
    rw [Real.sqrt_mul hΛ0.le]
    gcongr
    exact hself Λ hΛ
  have hsq : √r * √r = r := Real.mul_self_sqrt hr0.le
  have hT1 : T ≤ 18 * Λ * n * √r := by
    have h1 : 17 * n * √(Λ * r) ≤ 17 * n * (Λ * √r) := by gcongr
    have h2 : Λ * r ≤ Λ * (n * √r) := by
      gcongr
      calc r = √r * √r := hsq.symm
        _ ≤ n * √r := by gcongr; exact (hself r hr).trans hrn
    linarith
  refine ⟨hT1, hT1.trans ?_⟩
  gcongr
  exact hself r hr

/-- If at least `h + 1` vertices lie outside `X`, twice the number of non-diagonal pairs outside
`X` is at least `h²`. -/
theorem card_pairs_off {n h : ℕ} {X : Finset (Fin n)} (hX : h + 1 ≤ #Xᶜ) :
    h * h ≤ 2 * #({e : Sym2 (Fin n) | ¬ e.IsDiag ∧ ∀ x ∈ e, x ∉ X} : Finset _) := by
  refine le_trans (Nat.mul_le_mul_right h (by omega : h ≤ #Xᶜ)) (card_star_pairs_le Xᶜ
    (fun x => Xᶜ.erase x) h (fun x hx => ?_) fun x hx y hy => ?_)
  · rw [card_erase_of_mem hx]; omega
  · obtain ⟨h2, h3⟩ := mem_erase.mp hy
    refine mem_filter.mpr ⟨mem_univ _, ⟨by simpa using h2.symm, fun z hz => ?_⟩⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact mem_compl.mp hx
    · exact mem_compl.mp h3

end MathlibExt.GraphTheory.HamiltonCyclePacking
