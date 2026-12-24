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
# Two-adic dissection of a ratio of Gamma functions

For complex numbers $u$ and $w$ write $R(u, w) = \Gamma(u)^2 / (\Gamma(u - iw)\, \Gamma(u + iw))$.
Legendre's duplication formula at $s$, $s - it$ and $s + it$ gives
$R(2s, 2t) = R(s, t)\, R(s + 1/2, t)$: the powers of $2$ and of $\sqrt{\pi}$ cancel. Iterating
it from $R(a + 1, z) = R(a/2 + 1/2, z/2)\, R(a/2 + 1, z/2)$ gives
$R(a + 1, z) = R(a/2^N + 1, z/2^N) \prod_{j < N} R(a/2^{j+1} + 1/2, z/2^{j+1})$.

Mathlib's `Complex.Gamma` vanishes at the poles of $\Gamma$, so its inverse is the entire reciprocal
Gamma function. The recursion is proved through the duplication formula for that inverse, so it
holds at every argument, poles included, and no step divides by a value that may vanish: a factor
whose denominator has a pole is $0$.

The functions $t \mapsto R(at + 1, zt)$ and $t \mapsto R(at + 1/2, zt)$ are differentiable at
$t = 0$, where they equal $1$. So the remaining factor $R(a/2^N + 1, z/2^N)$ tends to $1$, and the
factors of the product differ from $1$ by $O(2^{-j})$. These deviations are summable, so the
product converges unconditionally (`multipliable_one_add_of_summable`), even when a factor is $0$,
and its partial products identify its value.

The source hypothesis `_ha` that $a$ is not a negative integer is retained with a leading
underscore: under Mathlib's total `Complex.Gamma` ($\Gamma(-n) = 0$), both sides vanish at
negative integers, so the proof does not need `_ha`.

## References

* Christophe Vignat and Michael Milgram, *Curious Multisection Identities by Index Factorization*,
  Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 22.
-/

namespace MetaMathlibExt

open Complex Filter Topology Asymptotics

-- The ratio `Γ(u)² / (Γ(u - i w) Γ(u + i w))`; both sides of the dissection are built from it.
private noncomputable def gammaRatio (u w : ℂ) : ℂ :=
  Gamma u ^ 2 / (Gamma (u - I * w) * Gamma (u + I * w))

-- The constant of Legendre's duplication formula.
private noncomputable def dupConst (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt Real.pi : ℂ)

private theorem dupConst_ne_zero (s : ℂ) : dupConst s ≠ 0 :=
  mul_ne_zero (cpow_ne_zero_iff.2 (Or.inl two_ne_zero))
    (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos))

private theorem Gamma_two_mul (s : ℂ) :
    Gamma (2 * s) = Gamma s * Gamma (s + 1 / 2) * (dupConst s)⁻¹ := by
  rw [Gamma_mul_Gamma_add_half, mul_assoc (Gamma (2 * s))]
  exact (mul_inv_cancel_right₀ (dupConst_ne_zero s) _).symm

-- Duplication for the reciprocal Gamma function, which is total: no hypothesis on `s`.
private theorem inv_Gamma_two_mul (s : ℂ) :
    (Gamma (2 * s))⁻¹ = (Gamma s)⁻¹ * (Gamma (s + 1 / 2))⁻¹ * dupConst s := by
  rw [Gamma_two_mul, mul_inv, mul_inv, inv_inv]

private theorem dupConst_mul_dupConst (s t : ℂ) :
    dupConst (s - I * t) * dupConst (s + I * t) = dupConst s ^ 2 := by
  have h : (2 : ℂ) ^ (1 - 2 * (s - I * t)) * (2 : ℂ) ^ (1 - 2 * (s + I * t)) =
      (2 : ℂ) ^ (1 - 2 * s) * (2 : ℂ) ^ (1 - 2 * s) := by
    rw [← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]
    congr 1
    ring
  unfold dupConst
  linear_combination ((Real.sqrt Real.pi : ℂ)) ^ 2 * h

private theorem gammaRatio_two_mul (s t : ℂ) :
    gammaRatio (2 * s) (2 * t) = gammaRatio s t * gammaRatio (s + 1 / 2) t := by
  have h : (dupConst s ^ 2)⁻¹ * (dupConst (s - I * t) * dupConst (s + I * t)) = 1 := by
    rw [dupConst_mul_dupConst, inv_mul_cancel₀ (pow_ne_zero 2 (dupConst_ne_zero s))]
  have e₁ : 2 * s - I * (2 * t) = 2 * (s - I * t) := by ring
  have e₂ : 2 * s + I * (2 * t) = 2 * (s + I * t) := by ring
  have e₃ : s - I * t + 1 / 2 = s + 1 / 2 - I * t := by ring
  have e₄ : s + I * t + 1 / 2 = s + 1 / 2 + I * t := by ring
  simp only [gammaRatio]
  rw [e₁, e₂, div_eq_mul_inv, mul_inv, inv_Gamma_two_mul, inv_Gamma_two_mul, Gamma_two_mul, e₃,
    e₄]
  linear_combination (Gamma s ^ 2 * Gamma (s + 1 / 2) ^ 2 * (Gamma (s - I * t))⁻¹ *
    (Gamma (s + I * t))⁻¹ * (Gamma (s + 1 / 2 - I * t))⁻¹ * (Gamma (s + 1 / 2 + I * t))⁻¹) * h

private theorem gammaRatio_eq_mul_prod (a z : ℂ) (N : ℕ) :
    gammaRatio (a + 1) z = gammaRatio (a / 2 ^ N + 1) (z / 2 ^ N) *
      ∏ j ∈ Finset.range N, gammaRatio (a / 2 ^ (j + 1) + 1 / 2) (z / 2 ^ (j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := gammaRatio_two_mul (a / 2 ^ (N + 1) + 1 / 2) (z / 2 ^ (N + 1))
    have e₁ : 2 * (a / 2 ^ (N + 1) + 1 / 2) = a / 2 ^ N + 1 := by
      rw [pow_succ]
      field_simp
    have e₂ : 2 * (z / 2 ^ (N + 1)) = z / 2 ^ N := by
      rw [pow_succ]
      field_simp
    have e₃ : a / 2 ^ (N + 1) + 1 / 2 + 1 / 2 = a / 2 ^ (N + 1) + 1 := by ring
    rw [e₁, e₂, e₃] at h
    rw [ih, h, Finset.prod_range_succ]
    ring

private theorem ne_neg_natCast_of_re_pos {c : ℂ} (hc : 0 < c.re) : ∀ m : ℕ, c ≠ -m := by
  rintro m rfl
  simp only [neg_re, natCast_re, Left.neg_pos_iff] at hc
  exact lt_irrefl _ (hc.trans_le (Nat.cast_nonneg m))

-- Near `t = 0` the ratio at `(a t + c, z t)` is `1 + O(t)`.
private theorem isBigO_gammaRatio_sub_one (a z c : ℂ) (hc : 0 < c.re) :
    (fun t : ℂ => gammaRatio (a * t + c) (z * t) - 1) =O[𝓝 0] id := by
  have hc' := ne_neg_natCast_of_re_pos hc
  have hΓ : DifferentiableAt ℂ (fun t : ℂ => Gamma (a * t + c)) 0 := by
    have h : DifferentiableAt ℂ Gamma (a * 0 + c) := by
      rw [mul_zero, zero_add]
      exact differentiableAt_Gamma c hc'
    exact h.comp (0 : ℂ) (by fun_prop)
  have hinv (b : ℂ) : DifferentiableAt ℂ (fun t : ℂ => (Gamma (a * t + c + b * (z * t)))⁻¹) 0 :=
    (differentiable_one_div_Gamma _).comp (0 : ℂ) (by fun_prop)
  have hd := ((hΓ.pow 2).mul ((hinv (-I)).mul (hinv I))).isBigO_sub
  have h₀ : Gamma (a * 0 + c) ^ 2 * ((Gamma (a * 0 + c + -I * (z * 0)))⁻¹ *
      (Gamma (a * 0 + c + I * (z * 0)))⁻¹) = 1 := by
    simp only [mul_zero, zero_add, add_zero]
    rw [← mul_inv, ← pow_two]
    exact mul_inv_cancel₀ (pow_ne_zero 2 (Gamma_ne_zero hc'))
  simp only [Pi.mul_apply, Pi.pow_apply, h₀, sub_zero] at hd
  refine hd.congr_left fun t => ?_
  simp only [gammaRatio, div_eq_mul_inv, mul_inv, neg_mul, ← sub_eq_add_neg]

/-- **$2$-adic dissection of a ratio of Gamma functions.** For complex numbers $a$ and $z$ write
$f(a, z) = \Gamma(a + 1)^2 / \bigl(\Gamma(a + 1 - iz)\, \Gamma(a + 1 + iz)\bigr)$. If $a$ is not a
negative integer, then for every complex number $z$,
$f(a, z) = \prod_{j \ge 0} f(a / 2^{j+1} - 1/2,\ z / 2^{j+1})$. The source hypothesis `_ha` is
`_`-prefixed because under Mathlib's total `Complex.Gamma` ($\Gamma(-n) = 0$), both sides vanish
at negative integers and the proof does not need `_ha`.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Proposition 22 (`jis-2024-24.5.5-prop-22`). -/
public theorem gamma_ratio_eq_tprod_twoAdic (a z : ℂ)
    (_ha : ∀ n : ℕ, a ≠ -((n : ℂ) + 1)) :
    Complex.Gamma (a + 1) ^ 2
        / (Complex.Gamma (a + 1 - Complex.I * z) * Complex.Gamma (a + 1 + Complex.I * z))
      = ∏' j : ℕ, Complex.Gamma (a / 2 ^ (j + 1) + 1 / 2) ^ 2
          / (Complex.Gamma (a / 2 ^ (j + 1) + 1 / 2 - Complex.I * (z / 2 ^ (j + 1)))
            * Complex.Gamma (a / 2 ^ (j + 1) + 1 / 2 + Complex.I * (z / 2 ^ (j + 1)))) := by
  change gammaRatio (a + 1) z = ∏' j : ℕ, gammaRatio (a / 2 ^ (j + 1) + 1 / 2) (z / 2 ^ (j + 1))
  have hscale (x : ℂ) (n : ℕ) : x / 2 ^ n = x * (1 / 2) ^ n := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hgeom : Summable fun j : ℕ => ‖(1 / 2 : ℂ) ^ (j + 1)‖ := by
    simp only [norm_pow, norm_div, norm_one, Complex.norm_ofNat]
    exact (summable_geometric_two).comp_injective (add_left_injective 1)
  have hsum : Summable fun j : ℕ =>
      ‖gammaRatio (a / 2 ^ (j + 1) + 1 / 2) (z / 2 ^ (j + 1)) - 1‖ := by
    refine ((isBigO_gammaRatio_sub_one a z (1 / 2) (by norm_num)).comp_summable_norm
      hgeom).congr fun j => ?_
    simp only [hscale]
  have hmul : Multipliable fun j : ℕ => gammaRatio (a / 2 ^ (j + 1) + 1 / 2) (z / 2 ^ (j + 1)) := by
    simpa using multipliable_one_add_of_summable hsum
  have hres : Tendsto (fun N : ℕ => gammaRatio (a / 2 ^ N + 1) (z / 2 ^ N)) atTop (𝓝 1) := by
    have h₁ := (isBigO_gammaRatio_sub_one a z 1 (by norm_num)).trans_tendsto tendsto_id
    have h₂ : Tendsto (fun N : ℕ => (1 / 2 : ℂ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    have h₃ := (h₁.comp h₂).add_const 1
    rw [zero_add] at h₃
    refine h₃.congr fun N => ?_
    simp only [Function.comp, sub_add_cancel, hscale]
  have hlim := hres.mul hmul.hasProd.tendsto_prod_nat
  rw [one_mul] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun N => gammaRatio_eq_mul_prod a z N) hlim

end MetaMathlibExt
