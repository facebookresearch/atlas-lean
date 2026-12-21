/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Two-adic dissection of the Gamma quadratic ratio

The Gamma quadratic ratio `g(a, b, z)` and its two-adic dissection: with
`a_j = a / 2 ^ (j + 1) - 1 / 2`, `b_j = 1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2)`
and `z_j = z / 2 ^ (2 * j + 2)`, the ratio satisfies `g(a, b, z) = ∏' j, g(a_j, b_j, z_j)`
whenever the quadratics `m ^ 2 + 2 * a * m + b` and `m ^ 2 + 2 * a * m + b - z` vanish
nowhere on nonnegative integers or on integers of the form `-2 ^ j` (the negatives of
powers of two).

The proof passes through the shifted Gamma ratio
`Γ(a + 1 - s) Γ(a + 1 + s) / (Γ(a + 1 - t) Γ(a + 1 + t))`. Legendre's duplication
formula gives it a doubling identity; iterating the identity and letting the remainder
tend to `1` yields the infinite product. The relation `Γ(w + 1) = w Γ(w)` identifies the
whole ratio and each factor with the corresponding quadratic ratio: the cases `m = 0`
and `m = -2 ^ j` of the nonvanishing hypotheses supply the nonzero arguments this step
needs, while the remaining cases (`m ≥ 1`) only exclude poles and the proof does not
use them.

## References

* Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
  Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
  Proposition 23 (`jis-2024-24.5.5-prop-23`).
-/

namespace MetaMathlibExt

open Complex Filter Topology Asymptotics

@[expose] public section

/-- **The Gamma quadratic ratio.** For complex numbers $a$, $b$ and $z$, the Gamma quadratic ratio
is $g(a, b, z) = \dfrac{b}{b - z} \cdot
\dfrac{\Gamma(a - \sqrt{a^2 - b})\, \Gamma(a + \sqrt{a^2 - b})}
{\Gamma(a - \sqrt{a^2 - b + z})\, \Gamma(a + \sqrt{a^2 - b + z})}$, where $\sqrt{\cdot}$ is the
principal complex square root (the value does not depend on the choice of root).

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 23. -/
public noncomputable def gammaQuadraticRatio (a b z : ℂ) : ℂ :=
  b / (b - z) * (Complex.Gamma (a - (a ^ 2 - b) ^ (1 / 2 : ℂ))
      * Complex.Gamma (a + (a ^ 2 - b) ^ (1 / 2 : ℂ)))
    / (Complex.Gamma (a - (a ^ 2 - b + z) ^ (1 / 2 : ℂ))
      * Complex.Gamma (a + (a ^ 2 - b + z) ^ (1 / 2 : ℂ)))

/-- **The Gamma quadratic ratio at $z = 0$.** Let $a$ and $b$ be complex numbers with $b \ne 0$
and $\Gamma(a - \sqrt{a^2 - b})\, \Gamma(a + \sqrt{a^2 - b}) \ne 0$, where $\sqrt{\cdot}$ denotes
the principal complex square root. Then the Gamma quadratic ratio $g$ satisfies $g(a, b, 0) = 1$.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 23. -/
public theorem gammaQuadraticRatio_zero_right (a b : ℂ) (hb : b ≠ 0)
    (hΓ : Complex.Gamma (a - (a ^ 2 - b) ^ (1 / 2 : ℂ))
      * Complex.Gamma (a + (a ^ 2 - b) ^ (1 / 2 : ℂ)) ≠ 0) :
    gammaQuadraticRatio a b 0 = 1 := by
  simp only [gammaQuadraticRatio, sub_zero, add_zero]
  rw [div_self hb, one_mul, div_self hΓ]

-- The shifted Gamma ratio `Γ(a+1-s) Γ(a+1+s) / (Γ(a+1-t) Γ(a+1+t))`; the quadratic ratio
-- equals this with `s`, `t` the two square roots, and the dissection is proved for it.
private noncomputable def shiftGammaRatio (a s t : ℂ) : ℂ :=
  (Gamma (a + 1 - s) * Gamma (a + 1 + s)) / (Gamma (a + 1 - t) * Gamma (a + 1 + t))

-- Doubling identity for the shifted ratio, from Legendre's duplication formula applied to
-- the four Gamma factors. It holds at every argument, poles included, since the constants
-- cancel. The duplication consequences are proved inline from Mathlib's
-- `Gamma_mul_Gamma_add_half`, with the constant written out.
private theorem shiftGammaRatio_two_mul (u v w : ℂ) :
    shiftGammaRatio (2 * u) (2 * v) (2 * w)
      = shiftGammaRatio (u - 1 / 2) v w * shiftGammaRatio u v w := by
  have hpow : (2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 - v)) * (2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 + v))
      = (2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 - w)) * (2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 + w)) := by
    rw [← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]
    congr 1
    ring
  have hconst : ((2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 - v)) * (Real.sqrt Real.pi : ℂ))
        * ((2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 + v)) * (Real.sqrt Real.pi : ℂ))
      = ((2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 - w)) * (Real.sqrt Real.pi : ℂ))
        * ((2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 + w)) * (Real.sqrt Real.pi : ℂ)) := by
    linear_combination ((Real.sqrt Real.pi : ℂ)) ^ 2 * hpow
  have hne : ∀ s : ℂ, (2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt Real.pi : ℂ) ≠ 0 := fun s =>
    mul_ne_zero (cpow_ne_zero_iff.2 (Or.inl two_ne_zero))
      (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos))
  have hG : ∀ s : ℂ, Gamma (2 * s) = Gamma s * Gamma (s + 1 / 2)
      * ((2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt Real.pi : ℂ))⁻¹ := by
    intro s
    rw [Gamma_mul_Gamma_add_half, mul_assoc (Gamma (2 * s))]
    exact (mul_inv_cancel_right₀ (hne s) _).symm
  have hiG : ∀ s : ℂ, (Gamma (2 * s))⁻¹ = (Gamma s)⁻¹ * (Gamma (s + 1 / 2))⁻¹
      * ((2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt Real.pi : ℂ)) := by
    intro s
    rw [hG s, mul_inv, mul_inv, inv_inv]
  have h : (((2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 - v)) * (Real.sqrt Real.pi : ℂ))
        * ((2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 + v)) * (Real.sqrt Real.pi : ℂ)))⁻¹
      * (((2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 - w)) * (Real.sqrt Real.pi : ℂ))
        * ((2 : ℂ) ^ (1 - 2 * ((u - 1 / 2) + 1 + w)) * (Real.sqrt Real.pi : ℂ))) = 1 := by
    rw [hconst, inv_mul_cancel₀ (mul_ne_zero (hne _) (hne _))]
  have e₁ : 2 * u + 1 - 2 * v = 2 * ((u - v) + 1 / 2) := by ring
  have e₂ : 2 * u + 1 + 2 * v = 2 * ((u + v) + 1 / 2) := by ring
  have e₃ : 2 * u + 1 - 2 * w = 2 * ((u - w) + 1 / 2) := by ring
  have e₄ : 2 * u + 1 + 2 * w = 2 * ((u + w) + 1 / 2) := by ring
  have e₅ : (u - v) + 1 / 2 + 1 / 2 = u + 1 - v := by ring
  have e₆ : (u + v) + 1 / 2 + 1 / 2 = u + 1 + v := by ring
  have e₇ : (u - w) + 1 / 2 + 1 / 2 = u + 1 - w := by ring
  have e₈ : (u + w) + 1 / 2 + 1 / 2 = u + 1 + w := by ring
  have e₉ : (u - v) + 1 / 2 = (u - 1 / 2) + 1 - v := by ring
  have e₁₀ : (u + v) + 1 / 2 = (u - 1 / 2) + 1 + v := by ring
  have e₁₁ : (u - w) + 1 / 2 = (u - 1 / 2) + 1 - w := by ring
  have e₁₂ : (u + w) + 1 / 2 = (u - 1 / 2) + 1 + w := by ring
  simp only [shiftGammaRatio]
  rw [e₁, e₂, e₃, e₄, div_eq_mul_inv, mul_inv, hG, hG, hiG, hiG, e₅, e₆, e₇, e₈, e₉, e₁₀,
    e₁₁, e₁₂]
  linear_combination (Gamma ((u - 1 / 2) + 1 - v) * Gamma ((u - 1 / 2) + 1 + v)
    * Gamma (u + 1 - v) * Gamma (u + 1 + v) * (Gamma ((u - 1 / 2) + 1 - w))⁻¹
    * (Gamma ((u - 1 / 2) + 1 + w))⁻¹ * (Gamma (u + 1 - w))⁻¹
    * (Gamma (u + 1 + w))⁻¹) * h

-- Iterating the doubling identity `N` times.
private theorem shiftGammaRatio_eq_mul_prod (a s z : ℂ) (N : ℕ) :
    shiftGammaRatio a s z = shiftGammaRatio (a / 2 ^ N) (s / 2 ^ N) (z / 2 ^ N) *
      ∏ j ∈ Finset.range N, shiftGammaRatio (a / 2 ^ (j + 1) - 1 / 2) (s / 2 ^ (j + 1))
        (z / 2 ^ (j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := shiftGammaRatio_two_mul (a / 2 ^ (N + 1)) (s / 2 ^ (N + 1)) (z / 2 ^ (N + 1))
    have e₁ : 2 * (a / 2 ^ (N + 1)) = a / 2 ^ N := by
      rw [pow_succ]
      field_simp
    have e₂ : 2 * (s / 2 ^ (N + 1)) = s / 2 ^ N := by
      rw [pow_succ]
      field_simp
    have e₃ : 2 * (z / 2 ^ (N + 1)) = z / 2 ^ N := by
      rw [pow_succ]
      field_simp
    rw [e₁, e₂, e₃] at h
    rw [ih, h, Finset.prod_range_succ]
    ring

-- Near `t = 0` the ratio at `(a t + c, s t, z t)` is `1 + O(t)`, since all four Gamma
-- arguments tend to `c + 1`, away from the poles.
private theorem isBigO_shiftGammaRatio_sub_one (a s z c : ℂ) (hc : 0 < (c + 1).re) :
    (fun t : ℂ => shiftGammaRatio (a * t + c) (s * t) (z * t) - 1) =O[𝓝 0] id := by
  have hc' : ∀ m : ℕ, c + 1 ≠ -(m : ℂ) := by
    intro m hcon
    have hre := congrArg Complex.re hcon
    simp only [add_re, one_re, neg_re, natCast_re] at hre
    have hc0 : (0 : ℝ) < c.re + 1 := by simpa only [add_re, one_re] using hc
    have hnonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hΓ₁ : DifferentiableAt ℂ (fun t : ℂ => Gamma ((a * t + c) + 1 - (s * t))) 0 := by
    have h : DifferentiableAt ℂ Gamma ((a * 0 + c) + 1 - (s * 0)) := by
      simp only [mul_zero, zero_add, sub_zero]
      exact differentiableAt_Gamma (c + 1) hc'
    exact h.comp (0 : ℂ) (by fun_prop)
  have hΓ₂ : DifferentiableAt ℂ (fun t : ℂ => Gamma ((a * t + c) + 1 + (s * t))) 0 := by
    have h : DifferentiableAt ℂ Gamma ((a * 0 + c) + 1 + (s * 0)) := by
      simp only [mul_zero, zero_add, add_zero]
      exact differentiableAt_Gamma (c + 1) hc'
    exact h.comp (0 : ℂ) (by fun_prop)
  have hinv₁ : DifferentiableAt ℂ (fun t : ℂ => (Gamma ((a * t + c) + 1 - (z * t)))⁻¹) 0 :=
    (differentiable_one_div_Gamma _).comp (0 : ℂ) (by fun_prop)
  have hinv₂ : DifferentiableAt ℂ (fun t : ℂ => (Gamma ((a * t + c) + 1 + (z * t)))⁻¹) 0 :=
    (differentiable_one_div_Gamma _).comp (0 : ℂ) (by fun_prop)
  have hd := ((hΓ₁.mul hΓ₂).mul (hinv₁.mul hinv₂)).isBigO_sub
  have h₀ : Gamma ((a * 0 + c) + 1 - (s * 0)) * Gamma ((a * 0 + c) + 1 + (s * 0)) *
      ((Gamma ((a * 0 + c) + 1 - (z * 0)))⁻¹ * (Gamma ((a * 0 + c) + 1 + (z * 0)))⁻¹) = 1 := by
    simp only [mul_zero, zero_add, add_zero, sub_zero]
    rw [← mul_inv]
    exact mul_inv_cancel₀ (mul_ne_zero (Gamma_ne_zero hc') (Gamma_ne_zero hc'))
  simp only [Pi.mul_apply, h₀, sub_zero] at hd
  refine hd.congr_left fun t => ?_
  simp only [shiftGammaRatio, div_eq_mul_inv, mul_inv]

-- The infinite dissection of the shifted ratio: the factors differ from `1` by a summable
-- amount, so the product is multipliable, and the remainder tends to `1`.
private theorem shiftGammaRatio_eq_tprod (a s z : ℂ) :
    shiftGammaRatio a s z
      = ∏' j : ℕ, shiftGammaRatio (a / 2 ^ (j + 1) - 1 / 2) (s / 2 ^ (j + 1))
          (z / 2 ^ (j + 1)) := by
  have hscale (x : ℂ) (n : ℕ) : x / 2 ^ n = x * (1 / 2) ^ n := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hgeom : Summable fun j : ℕ => ‖(1 / 2 : ℂ) ^ (j + 1)‖ := by
    simp only [norm_pow, norm_div, norm_one, Complex.norm_ofNat]
    exact (summable_geometric_two).comp_injective (add_left_injective 1)
  have hsum : Summable fun j : ℕ =>
      ‖shiftGammaRatio (a / 2 ^ (j + 1) - 1 / 2) (s / 2 ^ (j + 1)) (z / 2 ^ (j + 1)) - 1‖ := by
    refine ((isBigO_shiftGammaRatio_sub_one a s z (-(1 / 2)) (by norm_num)).comp_summable_norm
      hgeom).congr fun j => ?_
    simp only [hscale, sub_eq_add_neg]
  have hmul : Multipliable fun j : ℕ =>
      shiftGammaRatio (a / 2 ^ (j + 1) - 1 / 2) (s / 2 ^ (j + 1)) (z / 2 ^ (j + 1)) := by
    simpa using multipliable_one_add_of_summable hsum
  have hres : Tendsto (fun N : ℕ => shiftGammaRatio (a / 2 ^ N) (s / 2 ^ N) (z / 2 ^ N)) atTop
      (𝓝 1) := by
    have h₁ := (isBigO_shiftGammaRatio_sub_one a s z 0 (by norm_num)).trans_tendsto tendsto_id
    have h₂ : Tendsto (fun N : ℕ => (1 / 2 : ℂ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    have h₃ := (h₁.comp h₂).add_const 1
    rw [zero_add] at h₃
    refine h₃.congr fun N => ?_
    simp only [Function.comp, sub_add_cancel, hscale, add_zero]
  have hlim := hres.mul hmul.hasProd.tendsto_prod_nat
  rw [one_mul] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun N => shiftGammaRatio_eq_mul_prod a s z N)
    hlim

-- The principal square root squares back.
private theorem cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [one_div]
  exact_mod_cast Complex.cpow_nat_inv_pow w two_ne_zero

-- A pair `Γ(c-u) Γ(c+u)` depends only on `u ^ 2`: two roots of the same value agree up to
-- sign, and the sign swaps the two factors.
private theorem Gamma_pair_eq_of_sq_eq (c u u' : ℂ) (h : u ^ 2 = u' ^ 2) :
    Gamma (c - u) * Gamma (c + u) = Gamma (c - u') * Gamma (c + u') := by
  have hfu : (u - u') * (u + u') = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfu with hcon | hcon
  · have heq : u = u' := sub_eq_zero.mp hcon
    rw [heq]
  · have hneg : u = -u' := by linear_combination hcon
    rw [hneg]
    have e1 : c - -u' = c + u' := by ring
    have e2 : c + -u' = c - u' := by ring
    rw [e1, e2]
    exact mul_comm _ _

-- The prefactor identity behind the bridge: with `b` and `b - z` factored, the unshifted
-- Gamma ratio is the shifted one.
private theorem quad_ratio_algebra (b z A B C D p q r e : ℂ) (hb' : b = p * q)
    (hz' : b - z = r * e) :
    b / (b - z) * (A * B) / (C * D) = (p * A * (q * B)) / ((r * C) * (e * D)) := by
  rw [hz', hb']
  ring

-- The bridge: the quadratic ratio is the shifted ratio at any pair of roots of `a ^ 2 - b`
-- and `a ^ 2 - b + z`, via `Γ(w + 1) = w Γ(w)` and sign-independence of the Gamma pairs.
private theorem gammaQuadraticRatio_eq_shift_general (a b z u v : ℂ) (hu : u ^ 2 = a ^ 2 - b)
    (hv : v ^ 2 = a ^ 2 - b + z) (h1 : a - u ≠ 0) (h2 : a + u ≠ 0) (h3 : a - v ≠ 0)
    (h4 : a + v ≠ 0) : gammaQuadraticRatio a b z = shiftGammaRatio a u v := by
  have e1 : a + 1 - u = (a - u) + 1 := by ring
  have e2 : a + 1 + u = (a + u) + 1 := by ring
  have e3 : a + 1 - v = (a - v) + 1 := by ring
  have e4 : a + 1 + v = (a + v) + 1 := by ring
  have hb' : b = (a - u) * (a + u) := by linear_combination hu
  have hz' : b - z = (a - v) * (a + v) := by linear_combination hv
  have hsqU : u ^ 2 = ((a ^ 2 - b) ^ (1 / 2 : ℂ)) ^ 2 := hu.trans (cpow_half_sq _).symm
  have hsqV : v ^ 2 = ((a ^ 2 - b + z) ^ (1 / 2 : ℂ)) ^ 2 := hv.trans (cpow_half_sq _).symm
  have hU := Gamma_pair_eq_of_sq_eq a u _ hsqU
  have hV := Gamma_pair_eq_of_sq_eq a v _ hsqV
  simp only [gammaQuadraticRatio, shiftGammaRatio, e1, e2, e3, e4, Gamma_add_one _ h1,
    Gamma_add_one _ h2, Gamma_add_one _ h3, Gamma_add_one _ h4]
  rw [← hU, ← hV]
  exact quad_ratio_algebra b z _ _ _ _ _ _ _ _ hb' hz'

-- Exponent arithmetic for the halved parameters: `2 ^ (2 * j + 2) = (2 ^ (j + 1)) ^ 2`.
private theorem two_pow_add (j : ℕ) : (2 : ℂ) ^ (2 * j + 2) = ((2 : ℂ) ^ (j + 1)) ^ 2 := by
  have e : 2 * j + 2 = (j + 1) * 2 := by ring
  rw [e, pow_mul]

-- The rescaled parameters satisfy `a_j ^ 2 - b_j = (a ^ 2 - b) / 2 ^ (2 * j + 2)`.
private theorem factor_sq_identity (a b : ℂ) (j : ℕ) :
    (a / 2 ^ (j + 1) - 1 / 2) ^ 2 - (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2))
      = (a ^ 2 - b) / 2 ^ (2 * j + 2) := by
  have hD : (2 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [two_pow_add]
  field_simp
  ring

-- Combining the halved parameters over a common denominator.
private theorem div_combine_add (p q : ℂ) (j : ℕ) :
    p / 2 ^ (j + 1) - 1 / 2 + q / 2 ^ (j + 1) = ((p + q) - 2 ^ j) / 2 ^ (j + 1) := by
  have hP2 : (2 : ℂ) ^ j * 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) two_ne_zero
  rw [pow_succ]
  field_simp
  ring

private theorem div_combine_sub (p q : ℂ) (j : ℕ) :
    p / 2 ^ (j + 1) - 1 / 2 - q / 2 ^ (j + 1) = ((p - q) - 2 ^ j) / 2 ^ (j + 1) := by
  have hP2 : (2 : ℂ) ^ j * 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) two_ne_zero
  rw [pow_succ]
  field_simp
  ring

-- At `m = -2 ^ j` the quadratic factors through `2 ^ j - (a - s)` and `2 ^ j - (a + s)`.
private theorem quad_factor_neg_two_pow (a b s : ℂ) (hs : s ^ 2 = a ^ 2 - b) (j : ℕ) :
    (((-(2 ^ j) : ℤ)) : ℂ) ^ 2 + 2 * a * ((-(2 ^ j) : ℤ) : ℂ) + b
      = ((2 : ℂ) ^ j - (a - s)) * ((2 : ℂ) ^ j - (a + s)) := by
  have hq : (((-(2 ^ j) : ℤ)) : ℂ) = -(2 : ℂ) ^ j := by
    simp only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
  rw [hq]
  linear_combination hs

private theorem quad_factor_neg_two_pow_sub (a b z t : ℂ) (ht : t ^ 2 = a ^ 2 - b + z)
    (j : ℕ) :
    (((-(2 ^ j) : ℤ)) : ℂ) ^ 2 + 2 * a * ((-(2 ^ j) : ℤ) : ℂ) + b - z
      = ((2 : ℂ) ^ j - (a - t)) * ((2 : ℂ) ^ j - (a + t)) := by
  have hq : (((-(2 ^ j) : ℤ)) : ℂ) = -(2 : ℂ) ^ j := by
    simp only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
  rw [hq]
  linear_combination ht

-- Hence neither root sum can be a power of two: at `m = -2 ^ j` the quadratic would vanish.
private theorem sub_ne_two_pow (a b s : ℂ) (hs : s ^ 2 = a ^ 2 - b)
    (hb : ∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) → (m : ℂ) ^ 2 + 2 * a * m + b ≠ 0)
    (j : ℕ) : a - s ≠ (2 : ℂ) ^ j := by
  intro hcon
  have h0 := hb (-(2 ^ j)) (Or.inr ⟨j, rfl⟩)
  rw [quad_factor_neg_two_pow a b s hs j, hcon] at h0
  simp at h0

private theorem add_ne_two_pow (a b s : ℂ) (hs : s ^ 2 = a ^ 2 - b)
    (hb : ∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) → (m : ℂ) ^ 2 + 2 * a * m + b ≠ 0)
    (j : ℕ) : a + s ≠ (2 : ℂ) ^ j := by
  intro hcon
  have h0 := hb (-(2 ^ j)) (Or.inr ⟨j, rfl⟩)
  rw [quad_factor_neg_two_pow a b s hs j, hcon] at h0
  simp at h0

private theorem sub_ne_two_pow_sub (a b z t : ℂ) (ht : t ^ 2 = a ^ 2 - b + z)
    (hz : ∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) → (m : ℂ) ^ 2 + 2 * a * m + b - z ≠ 0)
    (j : ℕ) : a - t ≠ (2 : ℂ) ^ j := by
  intro hcon
  have h0 := hz (-(2 ^ j)) (Or.inr ⟨j, rfl⟩)
  rw [quad_factor_neg_two_pow_sub a b z t ht j, hcon] at h0
  simp at h0

private theorem add_ne_two_pow_sub (a b z t : ℂ) (ht : t ^ 2 = a ^ 2 - b + z)
    (hz : ∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) → (m : ℂ) ^ 2 + 2 * a * m + b - z ≠ 0)
    (j : ℕ) : a + t ≠ (2 : ℂ) ^ j := by
  intro hcon
  have h0 := hz (-(2 ^ j)) (Or.inr ⟨j, rfl⟩)
  rw [quad_factor_neg_two_pow_sub a b z t ht j, hcon] at h0
  simp at h0

/-- **$2$-adic dissection of the Gamma quadratic ratio.** Let $a, b, z$ be complex numbers such
that $m^2 + 2am + b \ne 0$ and $m^2 + 2am + b - z \ne 0$ for every integer $m$ that is nonnegative
or of the form $m = -2^j$ with $j \ge 0$ an integer. For $j \ge 0$ put $a_j = a / 2^{j+1} - 1/2$
and $b_j = 1/4 - a / 2^{j+1} + b / 2^{2j+2}$. Then the Gamma quadratic ratio $g$ satisfies
$g(a, b, z) = \prod_{j \ge 0} g(a_j, b_j, z / 2^{2j+2})$.

The source prints the parameters $a / 2^j - 1$ and $1 - a / 2^{j+1} + b / 2^{2j+2}$, which make
the identity false: for $a = 3/10$, $b = -2$, $z = 7/10$ the left side is about $1.6283$ and the
printed product about $6.18 \cdot 10^4$, while the product above matches. The parameters $a_j$,
$b_j$ come from the penultimate line of the source's proof, which writes
$m^2 + 2am + b = 2^{2j+2}(n^2 + 2 a_j n + b_j)$ for $m = (2n - 1) 2^j$. The hypotheses, absent
from the source, exclude the poles of every Gamma factor on both sides and the vanishing of $b$
and $b - z$.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 23
(`jis-2024-24.5.5-prop-23`). -/
public theorem gammaQuadraticRatio_eq_tprod_twoAdic (a b z : ℂ)
    (hb : ∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) → (m : ℂ) ^ 2 + 2 * a * m + b ≠ 0)
    (hz : ∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) → (m : ℂ) ^ 2 + 2 * a * m + b - z ≠ 0) :
    gammaQuadraticRatio a b z
      = ∏' j : ℕ, gammaQuadraticRatio (a / 2 ^ (j + 1) - 1 / 2)
          (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2)) (z / 2 ^ (2 * j + 2)) := by
  have hs : ((a ^ 2 - b) ^ (1 / 2 : ℂ)) ^ 2 = a ^ 2 - b := cpow_half_sq _
  have ht : ((a ^ 2 - b + z) ^ (1 / 2 : ℂ)) ^ 2 = a ^ 2 - b + z := cpow_half_sq _
  have hb0 : b ≠ 0 := by
    have h0 := hb 0 (Or.inl (le_refl 0))
    simpa using h0
  have hz0 : b - z ≠ 0 := by
    have h0 := hz 0 (Or.inl (le_refl 0))
    simpa using h0
  have hbS : b = (a - (a ^ 2 - b) ^ (1 / 2 : ℂ)) * (a + (a ^ 2 - b) ^ (1 / 2 : ℂ)) := by
    linear_combination hs
  have hbT : b - z
      = (a - (a ^ 2 - b + z) ^ (1 / 2 : ℂ)) * (a + (a ^ 2 - b + z) ^ (1 / 2 : ℂ)) := by
    linear_combination ht
  have hS1 : a - (a ^ 2 - b) ^ (1 / 2 : ℂ) ≠ 0 := by
    have hne := hb0
    rw [hbS] at hne
    exact (mul_ne_zero_iff.mp hne).1
  have hS2 : a + (a ^ 2 - b) ^ (1 / 2 : ℂ) ≠ 0 := by
    have hne := hb0
    rw [hbS] at hne
    exact (mul_ne_zero_iff.mp hne).2
  have hT1 : a - (a ^ 2 - b + z) ^ (1 / 2 : ℂ) ≠ 0 := by
    have hne := hz0
    rw [hbT] at hne
    exact (mul_ne_zero_iff.mp hne).1
  have hT2 : a + (a ^ 2 - b + z) ^ (1 / 2 : ℂ) ≠ 0 := by
    have hne := hz0
    rw [hbT] at hne
    exact (mul_ne_zero_iff.mp hne).2
  have hmain : gammaQuadraticRatio a b z
      = shiftGammaRatio a ((a ^ 2 - b) ^ (1 / 2 : ℂ)) ((a ^ 2 - b + z) ^ (1 / 2 : ℂ)) :=
    gammaQuadraticRatio_eq_shift_general a b z _ _ hs ht hS1 hS2 hT1 hT2
  have hfac : ∀ j : ℕ, shiftGammaRatio (a / 2 ^ (j + 1) - 1 / 2)
      (((a ^ 2 - b) ^ (1 / 2 : ℂ)) / 2 ^ (j + 1))
      (((a ^ 2 - b + z) ^ (1 / 2 : ℂ)) / 2 ^ (j + 1))
      = gammaQuadraticRatio (a / 2 ^ (j + 1) - 1 / 2)
        (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2)) (z / 2 ^ (2 * j + 2)) := by
    intro j
    have hu : (((a ^ 2 - b) ^ (1 / 2 : ℂ)) / 2 ^ (j + 1)) ^ 2
        = (a / 2 ^ (j + 1) - 1 / 2) ^ 2 - (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2)) := by
      rw [div_pow, hs, ← two_pow_add j]
      exact (factor_sq_identity a b j).symm
    have hv : (((a ^ 2 - b + z) ^ (1 / 2 : ℂ)) / 2 ^ (j + 1)) ^ 2
        = (a / 2 ^ (j + 1) - 1 / 2) ^ 2 - (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2))
          + z / 2 ^ (2 * j + 2) := by
      rw [div_pow, ht, ← two_pow_add j, factor_sq_identity a b j]
      ring
    have hD : (2 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have f1 : (a / 2 ^ (j + 1) - 1 / 2) - ((a ^ 2 - b) ^ (1 / 2 : ℂ)) / 2 ^ (j + 1) ≠ 0 := by
      rw [div_combine_sub]
      exact div_ne_zero (sub_ne_zero.mpr (sub_ne_two_pow a b _ hs hb j)) hD
    have f2 : (a / 2 ^ (j + 1) - 1 / 2) + ((a ^ 2 - b) ^ (1 / 2 : ℂ)) / 2 ^ (j + 1) ≠ 0 := by
      rw [div_combine_add]
      exact div_ne_zero (sub_ne_zero.mpr (add_ne_two_pow a b _ hs hb j)) hD
    have f3 : (a / 2 ^ (j + 1) - 1 / 2) - ((a ^ 2 - b + z) ^ (1 / 2 : ℂ)) / 2 ^ (j + 1) ≠ 0 := by
      rw [div_combine_sub]
      exact div_ne_zero (sub_ne_zero.mpr (sub_ne_two_pow_sub a b z _ ht hz j)) hD
    have f4 : (a / 2 ^ (j + 1) - 1 / 2) + ((a ^ 2 - b + z) ^ (1 / 2 : ℂ)) / 2 ^ (j + 1) ≠ 0 := by
      rw [div_combine_add]
      exact div_ne_zero (sub_ne_zero.mpr (add_ne_two_pow_sub a b z _ ht hz j)) hD
    exact (gammaQuadraticRatio_eq_shift_general _ _ _ _ _ hu hv f1 f2 f3 f4).symm
  rw [hmain, shiftGammaRatio_eq_tprod]
  exact tprod_congr hfac

end

end MetaMathlibExt
