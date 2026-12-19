/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RiemannThetaNormBounds

/-!
# Pazuki's constant in the upper bound for the theta norm, for `g ≥ 7`

F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, read in
arXiv:0907.1458v2, Proposition 5.5 (ii), p. 19, states that for `τ` in Siegel's fundamental
domain `𝔉_g` and `z ∈ ℂ^g`, `‖θ‖²(τ, z) ≤ c(g) (det Im τ)^{1/2}`, where one can take
`c(g) = (2 + (2/3^{1/4}) 2^{g³/4})^g`, citing Graftieaux. This file proves the bound with this
constant for `g ≥ 7`, by comparing it with the constant
`c_D(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}` (`Siegel.davidThetaConst`) of the unconditional bound
`Siegel.thetaNorm_sq_le_pow_mul_det_rpow`, the constant of its proof (David's argument with
`c₀ = (g μ_g)⁻¹` and the bound `2/(1 - e^{-πcκ})` for each Gaussian sum), where
`μ_g = g^g (9/4)^{(g-1)(g-2)/2}`.

With `x = π c₀ √3/2 ∈ (0, 1]`, `1 - e^{-x} ≥ x/(1 + x)` gives
`2 / (1 - e^{-x}) ≤ 2 + 2/x ≤ 4/x ≤ 4 g μ_g`, and
`(4 g μ_g)² ≤ 2^{g³/4} ≤ 2 + (2/3^{1/4}) 2^{g³/4}` for `g ≥ 7`: raised to the fourth power, the
first inequality is an inequality between integers, checked for `7 ≤ g ≤ 15` and bounded through
`g < 2^g` and `9 ≤ 16` for `g ≥ 16`. So `c_D(g) ≤ c(g)` for `g ≥ 7`.

## Main results

* `Siegel.davidThetaConst_le`: `c_D(g) ≤ (2 + (2/3^{1/4}) 2^{g³/4})^g` for `g ≥ 7`.
* `Siegel.thetaNorm_sq_le_pazuki_const_mul_det_rpow`: Pazuki's Proposition 5.5 (ii) with his
  constant, for `g ≥ 7`.
-/

@[expose] public section

open Complex Matrix
open scoped Real

namespace Siegel

variable {g : ℕ}

/-- The integer inequality `4^8 g^{8g+8} 9^{8m} ≤ 2^{g³} 4^{8m}` with `m = (g-1)(g-2)/2`, for
`g ≥ 7`: the eighth power of `(4 g μ_g)² ≤ 2^{g³/4}`, cleared of denominators. -/
private theorem four_pow_mul_pow_mul_nine_pow_le (hg : 7 ≤ g) :
    4 ^ 8 * g ^ (8 * g + 8) * 9 ^ (8 * ((g - 1) * (g - 2) / 2)) ≤
      2 ^ (g ^ 3) * 4 ^ (8 * ((g - 1) * (g - 2) / 2)) := by
  rcases le_or_gt g 15 with h | h
  · interval_cases g <;> decide +kernel
  · set m := (g - 1) * (g - 2) / 2 with hm
    have hm2 : 2 * m ≤ (g - 1) * (g - 2) := by
      rw [hm, mul_comm]
      exact Nat.div_mul_le_self _ 2
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 16 := ⟨g - 16, by omega⟩
    have hm2' : 2 * m ≤ (k + 15) * (k + 14) := by
      have e1 : k + 16 - 1 = k + 15 := by omega
      have e2 : k + 16 - 2 = k + 14 := by omega
      rwa [e1, e2] at hm2
    have hexp : 16 + (k + 16) * (8 * (k + 16) + 8) + 16 * m ≤ (k + 16) ^ 3 := by
      nlinarith [hm2']
    calc 4 ^ 8 * (k + 16) ^ (8 * (k + 16) + 8) * 9 ^ (8 * m)
        ≤ 2 ^ 16 * (2 ^ (k + 16)) ^ (8 * (k + 16) + 8) * 16 ^ (8 * m) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
            (Nat.pow_le_pow_left (by norm_num) _)
      _ = 2 ^ (16 + (k + 16) * (8 * (k + 16) + 8) + 32 * m) := by
          have h16 : (16 : ℕ) ^ (8 * m) = 2 ^ (32 * m) := by
            rw [show 32 * m = 4 * (8 * m) by ring, pow_mul 2 4 (8 * m)]
            norm_num
          rw [h16, ← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ ((k + 16) ^ 3 + 16 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ ((k + 16) ^ 3) * 4 ^ (8 * m) := by
          have h4 : (4 : ℕ) ^ (8 * m) = 2 ^ (16 * m) := by
            rw [show 16 * m = 2 * (8 * m) by ring, pow_mul 2 2 (8 * m)]
            norm_num
          rw [h4, pow_add]

/-- `(4 g μ_g)² ≤ 2^{g³/4}` for `g ≥ 7`, with `μ_g = g^g (9/4)^{(g-1)(g-2)/2}`
(`Matrix.minkowskiReducedConst`). -/
private theorem four_mul_minkowskiReducedConst_sq_le (hg : 7 ≤ g) :
    (4 * g * minkowskiReducedConst g) ^ 2 ≤ (2 : ℝ) ^ ((g : ℝ) ^ 3 / 4) := by
  set m := (g - 1) * (g - 2) / 2 with hm
  have hnat := four_pow_mul_pow_mul_nine_pow_le hg
  rw [← hm] at hnat
  have hreal : (4 : ℝ) ^ 8 * (g : ℝ) ^ (8 * g + 8) * 9 ^ (8 * m) ≤
      (2 : ℝ) ^ (g ^ 3) * 4 ^ (8 * m) := by
    exact_mod_cast hnat
  have h8 : ((4 * g * minkowskiReducedConst g) ^ 2) ^ 4 ≤ (2 : ℝ) ^ (g ^ 3) := by
    have e : ((4 * g * minkowskiReducedConst g) ^ 2) ^ 4 =
        (4 : ℝ) ^ 8 * (g : ℝ) ^ (8 * g + 8) * 9 ^ (8 * m) / 4 ^ (8 * m) := by
      rw [minkowskiReducedConst, ← hm, div_pow, eq_div_iff (by positivity)]
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    exact hreal
  have hrhs : ((2 : ℝ) ^ ((g : ℝ) ^ 3 / 4)) ^ 4 = (2 : ℝ) ^ (g ^ 3) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), ← Nat.cast_pow, Real.rpow_natCast]
  rw [← hrhs] at h8
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h8

/-- `1 ≤ μ_g` for `g ≥ 1`. -/
private theorem one_le_minkowskiReducedConst (hg : 1 ≤ g) : 1 ≤ minkowskiReducedConst g := by
  rw [minkowskiReducedConst]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hg))
    (one_le_pow₀ (by norm_num))

/-- **The constant of the unconditional bound is at most Pazuki's for $g \ge 7$**:
$(2 / (1 - \exp(-\pi c_0 \sqrt{3}/2)))^{2g} \le (2 + (2/3^{1/4}) 2^{g^3/4})^g$ for $g \ge 7$, with
$c_0 = (g \mu_g)^{-1}$ (`Siegel.davidC₀`). With $x = \pi c_0 \sqrt{3}/2$, which lies in $(0, 1]$,
$2 / (1 - e^{-x}) \le 2 (1 + 1/x)$ (`Javanpeykar.tsum_exp_neg_pi_mul_add_sq_le`) gives
$2 / (1 - e^{-x}) \le 4/x \le 4 g \mu_g$, and $(4 g \mu_g)^2 \le 2^{g^3/4}$ for $g \ge 7$.

The comparison is derived here. Source of the constant $c(g)$: F. Pazuki, *Theta height and
Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, read in arXiv:0907.1458v2,
Proposition 5.5 (ii), p. 19. -/
theorem davidThetaConst_le (hg : 7 ≤ g) :
    davidThetaConst g ≤ (2 + 2 / (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((g : ℝ) ^ 3 / 4)) ^ g := by
  have hg0 : 0 < g := by omega
  have hμ := one_le_minkowskiReducedConst (g := g) (by omega)
  have hgR : (7 : ℝ) ≤ g := by exact_mod_cast hg
  set μ := minkowskiReducedConst g with hμdef
  have hgμ : 0 < (g : ℝ) * μ := by positivity
  set x := π * (davidC₀ g * (√3 / 2)) with hxdef
  have hxe : x = π * √3 / (2 * ((g : ℝ) * μ)) := by
    rw [hxdef, davidC₀, ← hμdef]
    field_simp
  have hs3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs1 : 1 ≤ √3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hx : 0 < x := by rw [hxe]; positivity
  have hπs : π * √3 ≤ 4 * 2 := mul_le_mul Real.pi_le_four hs3 (by positivity) (by norm_num)
  have hπs' : 2 * 1 ≤ π * √3 := mul_le_mul Real.two_le_pi hs1 zero_le_one Real.pi_pos.le
  have hgμ7 : 7 ≤ (g : ℝ) * μ := by nlinarith
  have hx1 : x ≤ 1 := by
    rw [hxe, div_le_one (by positivity)]
    linarith
  -- `2 / (1 - e^{-x}) ≤ 2 (1 + 1/x) ≤ 4 g μ_g`
  have hneg : -π * (davidC₀ g * (√3 / 2)) = -x := by rw [hxdef]; ring
  have hB : 2 / (1 - Real.exp (-x)) ≤ 4 * g * μ := by
    have hmain := (Javanpeykar.tsum_exp_neg_pi_mul_add_sq_le
      (mul_pos (davidC₀_pos hg0) (by positivity : (0 : ℝ) < √3 / 2)) 0).2
    rw [hneg, ← hxdef] at hmain
    calc 2 / (1 - Real.exp (-x)) ≤ 2 * (1 + 1 / x) := hmain
      _ = 2 * (1 + x) / x := by field_simp; ring
      _ ≤ 4 / x := div_le_div_of_nonneg_right (by linarith) hx.le
      _ ≤ 4 * g * μ := by
          rw [div_le_iff₀ hx, hxe]
          field_simp
          nlinarith [hπs', hgμ]
  have hB0 : 0 ≤ 2 / (1 - Real.exp (-x)) :=
    div_nonneg zero_le_two (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -x < 0)])
  -- `(4 g μ_g)² ≤ 2 + (2/3^{1/4}) 2^{g³/4}`
  have h3 : (1 : ℝ) ≤ 2 / (3 : ℝ) ^ (1 / 4 : ℝ) := by
    have h34 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      calc (3 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by
            rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hC : (4 * g * μ) ^ 2 ≤ 2 + 2 / (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((g : ℝ) ^ 3 / 4) := by
    have h := four_mul_minkowskiReducedConst_sq_le hg
    rw [← hμdef] at h
    have hp : (0 : ℝ) ≤ (2 : ℝ) ^ ((g : ℝ) ^ 3 / 4) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h3 hp]
  rw [davidThetaConst, hneg, pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ hB0 hB 2).trans hC) g

/-- **Pazuki's upper bound for the theta norm with his constant, for $g \ge 7$**: for $g \ge 7$,
$\tau \in \mathfrak F_g$ and $z \in \mathbb C^g$,
$\|\theta\|^2(\tau, z) \le c(g) (\det \operatorname{Im} \tau)^{1/2}$ with
$c(g) = (2 + (2/3^{1/4}) 2^{g^3/4})^g$. It follows from the unconditional bound
`Siegel.thetaNorm_sq_le_pow_mul_det_rpow` and `Siegel.davidThetaConst_le`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, Proposition 5.5 (ii), p. 19, where the constant is credited to
Graftieaux; the comparison with $c_D(g)$, and so the restriction $g \ge 7$, is derived
here. -/
theorem thetaNorm_sq_le_pazuki_const_mul_det_rpow (hg : 7 ≤ g) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ fundamentalDomain g) (z : Fin g → ℂ) :
    thetaNorm τ z ^ 2 ≤ (2 + 2 / (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((g : ℝ) ^ 3 / 4)) ^ g *
      (τ.map im).det ^ (1 / 2 : ℝ) :=
  (thetaNorm_sq_le_pow_mul_det_rpow hτ z).trans
    (mul_le_mul_of_nonneg_right (davidThetaConst_le hg) (Real.rpow_nonneg hτ.1.2.det_pos.le _))

end Siegel
