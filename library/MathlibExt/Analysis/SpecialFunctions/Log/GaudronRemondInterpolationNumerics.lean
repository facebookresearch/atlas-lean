/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical estimates for the interpolation lemma

With `u_S = 4^S (S - 1)!² / (2S - 1)!`, the sequence `(u_S)` decreases, `u_S ≤ u_2 = 8/3` for
`S ≥ 2`, `8 sh π / (3π) ≤ 10` and `sh π / cos(π/12) ≤ 12`: the numerical end of the proof of
Proposition 5.1 in É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux
d'isogénies*, arXiv:1105.1230v1, p. 16, stated together as `GaudronRemond.interpolation_numerics`.
-/

@[expose] public section

open Real
open scoped Nat

namespace GaudronRemond

-- `e^π ≤ 23.18`, from `π < 22/7` and `e^22 ≤ 23.18^7`.
private lemma exp_pi_le : exp π ≤ 23.18 := by
  have hpi : π ≤ 22 / 7 := by linarith [pi_lt_d6]
  have h7 : exp (22 / 7) ^ 7 ≤ (23.18 : ℝ) ^ 7 := by
    rw [← exp_nat_mul, show ((7 : ℕ) : ℝ) * (22 / 7) = ((22 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
    calc exp 1 ^ 22 ≤ (2.7182818286 : ℝ) ^ 22 :=
          pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 22
      _ ≤ (23.18 : ℝ) ^ 7 := by norm_num
  exact (exp_le_exp.2 hpi).trans (le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h7)

-- `sh π ≤ 11.569`, from `sh π = (e^π - e^(-π))/2` and `e^π ≤ 23.18`.
private lemma sinh_pi_le : sinh π ≤ 11.569 := by
  have hE := exp_pi_le
  have hE0 := exp_pos π
  have hinv : (1 / 23.18 : ℝ) ≤ (exp π)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hE0 hE
  rw [sinh_eq, exp_neg]
  have : (23.18 : ℝ) - 1 / 23.18 ≤ 2 * 11.569 := by norm_num
  linarith

-- `cos(π/12) ≥ 0.9659`, from `cos²(π/12) = 1/2 + √3/4` and `√3 ≥ 1.732`.
private lemma cos_pi_div_twelve_ge : (0.9659 : ℝ) ≤ cos (π / 12) := by
  have hc0 : 0 < cos (π / 12) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsq : cos (π / 12) ^ 2 = 1 / 2 + √3 / 4 := by
    rw [cos_sq, show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six]
    ring
  have h3 : (1.732 : ℝ) ≤ √3 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  nlinarith [mul_pos hc0 hc0]

-- The recursion `u_(S+1) (2S + 1) = 2S u_S` of `u_S = 4^S (S - 1)!² / (2S - 1)!`, for `S ≥ 1`.
private lemma u_succ_mul (u : ℕ → ℝ)
    (hu : ∀ S, 1 ≤ S → u S = 4 ^ S * ((S - 1)! : ℝ) ^ 2 / ((2 * S - 1)! : ℝ))
    (S : ℕ) (hS : 1 ≤ S) : u (S + 1) * (2 * S + 1) = 2 * S * u S := by
  obtain ⟨k, rfl⟩ : ∃ k, S = k + 1 := ⟨S - 1, by omega⟩
  rw [hu (k + 1 + 1) (by omega), hu (k + 1) hS,
    show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
    show 2 * (k + 1 + 1) - 1 = (2 * k + 1) + 1 + 1 by omega,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
    Nat.factorial_succ (2 * k + 1 + 1), Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
  push_cast
  field_simp
  ring

-- `u_S > 0` for `S ≥ 1`.
private lemma u_pos (u : ℕ → ℝ)
    (hu : ∀ S, 1 ≤ S → u S = 4 ^ S * ((S - 1)! : ℝ) ^ 2 / ((2 * S - 1)! : ℝ))
    (S : ℕ) (hS : 1 ≤ S) : 0 < u S := by
  rw [hu S hS]
  positivity

/-- **Numerical estimates for the interpolation lemma.** For an integer $S \ge 1$ put
$u_S = 4^S (S - 1)!^2 / (2S - 1)!$. Then:

1. $u_S / u_{S+1} = 1 + 1/(2S)$, so $(u_S)$ is decreasing and $u_S \le u_2 = 8/3$ for every
   $S \ge 2$; hence
   $(S - 1)!^2 \operatorname{sh}(\pi) / (\pi (2S - 1)!) \le (8 \operatorname{sh}(\pi) / (3 \pi))\,
   4^{-S}$ for $S \ge 2$;
2. $8 \operatorname{sh}(\pi) / (3 \pi) \le 10$;
3. $\operatorname{sh}(\pi) / \cos(\pi/12) \le 12$.

Here the sequence is any `u : ℕ → ℝ` given by this formula for $S \ge 1$, and "decreasing" is
`StrictAntiOn u (Set.Ici 1)`. Gaudron and Rémond use these estimates to pass from the first form
of their analytic interpolation lemma to the second, with $\varepsilon = 1/12$. The proof uses
$\pi < 22/7$, $e < 2.7182818286$ (so $e^\pi \le 23.18$ and $\operatorname{sh} \pi \le 11.569$),
$\cos^2(\pi/12) = 1/2 + \sqrt{3}/4$ and $\sqrt{3} \ge 1.732$.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
arXiv:1105.1230v1, <https://arxiv.org/abs/1105.1230v1>, the end of the proof of Proposition 5.1,
p. 16. -/
theorem interpolation_numerics (u : ℕ → ℝ)
    (hu : ∀ S, 1 ≤ S → u S = 4 ^ S * ((S - 1)! : ℝ) ^ 2 / ((2 * S - 1)! : ℝ)) :
    ((∀ S, 1 ≤ S → u S / u (S + 1) = 1 + 1 / (2 * (S : ℝ))) ∧ StrictAntiOn u (Set.Ici 1) ∧
      (∀ S, 2 ≤ S → u S ≤ u 2) ∧ u 2 = 8 / 3 ∧
      ∀ S : ℕ, 2 ≤ S → ((S - 1)! : ℝ) ^ 2 * sinh π / (π * ((2 * S - 1)! : ℝ)) ≤
        8 * sinh π / (3 * π) * (4 : ℝ) ^ (-(S : ℤ))) ∧
    8 * sinh π / (3 * π) ≤ 10 ∧
    sinh π / cos (π / 12) ≤ 12 := by
  have hsucc := u_succ_mul u hu
  have hpos := u_pos u hu
  -- The ratio `u_S / u_(S+1)`.
  have hratio : ∀ S, 1 ≤ S → u S / u (S + 1) = 1 + 1 / (2 * (S : ℝ)) := by
    intro S hS
    have h1 := hsucc S hS
    have h2 := hpos (S + 1) (by omega)
    have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
    rw [div_eq_iff h2.ne']
    field_simp
    linarith
  -- `u_(S+1) < u_S`.
  have hlt : ∀ S, 1 ≤ S → u (S + 1) < u S := by
    intro S hS
    have h1 := hsucc S hS
    have h2 := hpos S hS
    have h3 := hpos (S + 1) (by omega)
    have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
    nlinarith
  have hanti : StrictAntiOn u (Set.Ici 1) := by
    intro a ha b hb hab
    have ha' : 1 ≤ a := ha
    have h' : a + 1 ≤ b := hab
    clear hb hab
    induction b, h' using Nat.le_induction with
    | base => exact hlt a ha'
    | succ n hn ih => exact (hlt n (by omega)).trans ih
  have hle2 : ∀ S, 2 ≤ S → u S ≤ u 2 := fun S hS ↦
    hanti.antitoneOn (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by omega)) hS
  have hu2 : u 2 = 8 / 3 := by
    rw [hu 2 (by norm_num)]
    norm_num [Nat.factorial]
  have hsh0 : 0 < sinh π := by
    rw [sinh_eq]
    linarith [exp_lt_exp.2 (by linarith [pi_pos] : -π < π)]
  have hsh := sinh_pi_le
  refine ⟨⟨hratio, hanti, hle2, hu2, fun S hS ↦ ?_⟩, ?_, ?_⟩
  · -- The bound with `4^(-S)`.
    have hS1 : 1 ≤ S := by omega
    have hform : ((S - 1)! : ℝ) ^ 2 * sinh π / (π * ((2 * S - 1)! : ℝ)) =
        u S * (sinh π / π) * ((4 : ℝ) ^ S)⁻¹ := by
      rw [hu S hS1]
      field_simp
    rw [hform, zpow_neg, zpow_natCast]
    have hcoef : 8 * sinh π / (3 * π) = 8 / 3 * (sinh π / π) := by ring
    rw [hcoef]
    gcongr
    exact (hle2 S hS).trans hu2.le
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_d6]
  · rw [div_le_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)]
    linarith [cos_pi_div_twelve_ge]

end GaudronRemond
