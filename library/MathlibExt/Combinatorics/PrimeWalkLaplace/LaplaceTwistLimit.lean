/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceMass
public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceSquareAverage
public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceTriangular
import Mathlib.Tactic

/-!
# Additive twists at rational frequencies

For a unit coefficient modulo a positive `q`, subtract the mean over square translates
on the units. This removes the character coefficients of order at most two. The mean
is small for large moduli. For large `X` and `q ≤ X^512` the finite difference estimate
controls the remaining characters.
-/

open Finset Filter
open scoped Topology ArithmeticFunction.vonMangoldt

namespace MathlibExt.Combinatorics.PrimeWalk

variable {q : ℕ} [NeZero q]

private lemma square_projection {a : ZMod q} (ha : IsUnit a) :
    ∃ c : DirichletCharacter ℂ q → ℂ, (∀ χ, ‖c χ‖ ≤ 2) ∧ (∀ χ, χ ^ 2 = 1 → c χ = 0) ∧
      ∀ x : ZMod q, IsUnit x →
        ‖ZMod.stdAddChar (a * x) - ∑ χ, c χ * χ x‖ ≤
          256 ^ 6 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 4) : ℝ) := by
  let F (u : (ZMod q)ˣ) := ZMod.stdAddChar (a * u.val)
  let G (u : (ZMod q)ˣ) := (∑ v : (ZMod q)ˣ, F (u * v ^ 2)) / (q.totient : ℂ)
  have hq : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have ht : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hF (u : (ZMod q)ˣ) : ‖F u‖ = 1 := AddChar.norm_apply _ _
  have hG (u : (ZMod q)ˣ) : ‖G u‖ ≤ 1 := by
    rw [show G u = _ from rfl, norm_div, Complex.norm_natCast, div_le_iff₀ hq, one_mul]
    simpa [hF, ZMod.card_units_eq_totient] using
      (norm_sum_le univ fun v : (ZMod q)ˣ => F (u * v ^ 2))
  let c (χ : DirichletCharacter ℂ q) :=
    (∑ u : (ZMod q)ˣ, (F u - G u) * χ (u.val⁻¹)) / (q.totient : ℂ)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro χ
    unfold c
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hq, mul_comm]
    have h (u : (ZMod q)ˣ) :
        ‖(F u - G u) * χ (u.val⁻¹)‖ ≤ 2 := by
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans
        ((norm_sub_le ..).trans ?_)
      linarith [hF u, hG u]
    simpa [ZMod.card_units_eq_totient] using norm_sum_le_of_le univ (fun u _ => h u)
  · intro χ hχ
    have he (v : (ZMod q)ˣ) :
        (∑ u : (ZMod q)ˣ, F (u * v ^ 2) * χ (u.val⁻¹)) =
          ∑ u : (ZMod q)ˣ, F u * χ (u.val⁻¹) := by
      refine Fintype.sum_equiv (Equiv.mulRight (v ^ 2)) _ _ fun u => ?_
      have hv := DFunLike.congr_fun hχ (v⁻¹).val
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hv
      rw [show Equiv.mulRight (v ^ 2) u = u * v ^ 2 from rfl]
      rw [ZMod.inv_coe_unit, ZMod.inv_coe_unit, mul_inv, ← inv_pow, Units.val_mul,
        Units.val_pow_eq_pow_val,
        map_mul, map_pow, hv, mul_one]
    have hg : (∑ u : (ZMod q)ˣ, G u * χ (u.val⁻¹)) =
        ∑ u : (ZMod q)ˣ, F u * χ (u.val⁻¹) := by
      simp only [G, div_mul_eq_mul_div, sum_mul, ← sum_div]
      rw [sum_comm]
      simp_rw [he]
      rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_div_cancel_left₀ _ ht]
    simp only [c, sub_mul, sum_sub_distrib, hg, sub_self, zero_div]
  · rintro _ ⟨u, rfl⟩
    have he : (∑ χ, c χ * χ u.val) = F u - G u := by
      simp only [c, div_mul_eq_mul_div, sum_mul, ← sum_div, mul_assoc]
      rw [sum_comm]
      simp_rw [← mul_sum, fun v : (ZMod q)ˣ =>
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit u.val]
      simp [← Units.ext_iff, mul_ite, ht]
    rw [he]
    change ‖F u - (F u - G u)‖ ≤ _
    rw [sub_sub_cancel]
    simpa only [G, F, Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc] using
      norm_unit_square_average_le (ha.mul u.isUnit)


/-- Summing a multiplier of norm at most one against the mass of positive scale gives
an absolutely convergent series. -/
public lemma summable_mass_mul {X : ℝ} (hx : 0 < X) (j : ℕ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) :
    Summable fun n => (mass X j n : ℂ) * f n := by
  refine (summable_mass hx j).of_norm_bounded fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg hx _ _)]
  exact mul_le_of_le_one_right (mass_nonneg hx _ _) (hf _)

private lemma projected_sum_bound {X : ℝ} (hx : 1 ≤ X) (hq : (q : ℝ) ≤ X ^ 512)
    (c : DirichletCharacter ℂ q → ℂ) (hc : ∀ χ, ‖c χ‖ ≤ 2) (hz : ∀ χ, χ ^ 2 = 1 → c χ = 0)
    (ht : ∀ χ : DirichletCharacter ℂ q, χ ^ 2 ≠ 1 →
      step X * ‖moment (fun n => χ n * (Λ n : ℂ)) (1 + step X) (step X) 200‖ ≤ (X ^ 603)⁻¹) :
    ‖∑' n : ℕ, (mass X 200 n : ℂ) * ∑ χ, c χ * χ n‖ ≤ 2 * X⁻¹ := by
  have hp : 0 < X := by linarith
  let F (χ : DirichletCharacter ℂ q) (n : ℕ) := c χ * ((mass X 200 n : ℂ) * χ n)
  have hf (χ : DirichletCharacter ℂ q) (_ : χ ∈ univ) : Summable (F χ) :=
    (summable_mass_mul hp 200 fun n => DirichletCharacter.norm_le_one χ (n : ZMod q)).mul_left _
  have he (n : ℕ) : (mass X 200 n : ℂ) * ∑ χ, c χ * χ n = ∑ χ, F χ n := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  simp_rw [he]
  rw [Summable.tsum_finsetSum hf]
  have hb (χ : DirichletCharacter ℂ q) (_ : χ ∈ univ) : ‖∑' n, F χ n‖ ≤ 2 * (X ^ 603)⁻¹ := by
    unfold F
    rw [tsum_mul_left]
    by_cases hχ : χ ^ 2 = 1
    · rw [hz χ hχ, zero_mul, norm_zero]
      positivity
    have hχ' : (∑' n : ℕ, (mass X 200 n : ℂ) * χ n) =
        (step X : ℂ) * moment (fun n => χ n * (Λ n : ℂ)) (1 + step X) (step X) 200 := by
      rw [moment, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      simp only [mass, Complex.ofReal_mul]
      ac_rfl
    rw [hχ', norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (step_pos hp)]
    exact mul_le_mul (hc χ) (ht χ hχ) (by have := step_pos hp; positivity) (by norm_num)
  refine (norm_sum_le_of_le _ hb).trans ?_
  rw [sum_const, card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul, mul_left_comm]
  have htq : (q.totient : ℝ) ≤ X ^ 512 :=
    le_trans (by exact_mod_cast Nat.totient_le q : (q.totient : ℝ) ≤ q) hq
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_succ X 602, mul_comm (X ^ 602),
    inv_mul_cancel_left₀ hp.ne']
  exact htq.trans (pow_le_pow_right₀ hx (by decide))


private lemma remainder_bound {X D : ℝ} (hx : 0 < X) (hD : 0 ≤ D)
    (ht : ∑' n, mass X 200 n ≤ 2)
    (he : ∀ S : Finset ℕ, (∀ n ∈ S, n.Prime → (n : ℝ) ≤ Real.exp X) →
      ∑ n ∈ S, mass X 200 n ≤ X⁻¹)
    (hq : (q : ℝ) ≤ Real.exp X) (a : ZMod q) (c : DirichletCharacter ℂ q → ℂ)
    (hc : ∀ x : ZMod q, IsUnit x → ‖ZMod.stdAddChar (a * x) - ∑ χ, c χ * χ x‖ ≤ D) :
    ‖(∑' n : ℕ, (mass X 200 n : ℂ) * ZMod.stdAddChar (a * (n : ZMod q))) -
      ∑' n : ℕ, (mass X 200 n : ℂ) * ∑ χ, c χ * χ n‖ ≤ D * 2 + X⁻¹ := by
  classical
  have hf := summable_mass_mul hx 200 (fun n : ℕ =>
    (AddChar.norm_apply ZMod.stdAddChar (a * (n : ZMod q))).le)
  have hg : Summable (fun n : ℕ => (mass X 200 n : ℂ) * ∑ χ, c χ * χ n) := by
    simp_rw [mul_sum, mul_left_comm (mass X 200 _ : ℂ)]
    exact summable_sum fun χ _ =>
      (summable_mass_mul hx 200 fun n => DirichletCharacter.norm_le_one χ (n : ZMod q)).mul_left _
  apply le_of_tendsto (hf.hasSum.tendsto_sum_nat.sub hg.hasSum.tendsto_sum_nat).norm
  filter_upwards with b
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ range b, (D * mass X 200 n +
        if ¬IsUnit (n : ZMod q) then mass X 200 n else 0) := by
      apply norm_sum_le_of_le
      intro n _
      have hn := mass_nonneg hx 200 n
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn, mul_comm]
      by_cases hu : IsUnit (n : ZMod q)
      · rw [ite_eq_right (not_not.mpr hu), add_zero]
        exact mul_le_mul_of_nonneg_right (hc _ hu) hn
      · simp only [fun χ : DirichletCharacter ℂ q => MulChar.map_nonunit χ hu, mul_zero,
          sum_const_zero, sub_zero, AddChar.norm_apply, one_mul, ite_eq_left hu]
        exact le_add_of_nonneg_left (mul_nonneg hD hn)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (((summable_mass hx 200).sum_le_tsum _ fun n _ => mass_nonneg hx _ n).trans ht) hD
      · apply he
        intro n hn hp
        have hnu := (mem_filter.mp hn).2
        rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd, not_not] at hnu
        exact le_trans (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hnu : (n : ℝ) ≤ q) hq

/-- At order 200 and sufficiently large scale `X`, for every positive modulus `q ≤ X^512`
and unit coefficient `a` modulo `q`, the mass twisted by the standard additive character
at `a n` sums to a number of norm at most `3/X + 2·256⁶ √2 q^(-1/4)`. -/
public theorem rational_bound :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ X ^ 512 →
      ∀ {a : ZMod q}, IsUnit a →
        ‖∑' n : ℕ, (mass X 200 n : ℂ) * ZMod.stdAddChar (a * (n : ZMod q))‖ ≤
          3 * X⁻¹ + 2 * (256 ^ 6 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 4) : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), norm_twist_moment_le 200, exceptional_mass,
    (tendsto_mass 200).eventually (gt_mem_nhds (by norm_num : 1 / ((200 : ℕ) + 1 : ℝ) < 2)),
    (Real.isLittleO_pow_exp_atTop (n := 512)).bound one_pos] with X hx ht he hm hb
  intro q inst hq a ha
  have hp : 0 < X := by linarith
  have hx' : X ^ 512 ≤ Real.exp X := by
    simpa [Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (Real.exp_pos _)] using hb
  obtain ⟨c, hc, hz, hd⟩ := square_projection ha
  have h₁ := projected_sum_bound hx hq c hc hz (fun χ hχ => ht χ hχ hq)
  have h₂ := remainder_bound hp (by positivity) hm.le (he 200) (hq.trans hx') a c hd
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₂ h₁).trans (le_of_eq (by ring)))

end MathlibExt.Combinatorics.PrimeWalk
