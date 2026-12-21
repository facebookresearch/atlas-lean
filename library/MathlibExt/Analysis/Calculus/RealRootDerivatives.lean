/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Derivatives of the negative even root and the real odd root

An even power has a negative inverse branch on the positive half-line. An odd power is an order
isomorphism of the real line; away from zero its inverse has the reciprocal derivative.
-/

public section

open Filter Topology

namespace Real

/-- **The negative even root and its derivative.**
For every positive even integer $n$ and every $x>0$, the unique negative solution of $y^n=x$ is
$-x^{1/n}$. Its derivative with respect to $x$ is $-(1/n)x^{1/n-1}$.

Source: Existence, uniqueness and the derivative computation are posed as an exercise in Jiří Lebl,
[*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.4, Exercise 4.4.3, p. 179.
The root order is positive, excluding the zeroth power. Corollary 4.4.3, pp. 177–178, gives the
positive-root formula for $x>0$. The negative branch and its derivative are computed here by
negating the positive branch. -/
theorem negative_even_root_and_derivative {n : ℕ} (hn : Even n) (hpos : 0 < n) {x : ℝ}
    (hx : 0 < x) :
    (∀ y : ℝ, y < 0 ∧ y ^ n = x ↔ y = -(x ^ (n : ℝ)⁻¹)) ∧
      HasDerivAt (fun t : ℝ => -(t ^ (n : ℝ)⁻¹)) (-((n : ℝ)⁻¹ * x ^ ((n : ℝ)⁻¹ - 1))) x := by
  have hroot := rpow_inv_natCast_pow hx.le hpos.ne'
  have hroot_pos := rpow_pos_of_pos hx (n : ℝ)⁻¹
  refine ⟨fun y => ⟨?_, ?_⟩, (hasDerivAt_rpow_const (p := (n : ℝ)⁻¹) (Or.inl hx.ne')).neg⟩
  · rintro ⟨hy, heq⟩
    have he : (-y) ^ n = (x ^ (n : ℝ)⁻¹) ^ n := by rw [hn.neg_pow, heq, hroot]
    have := (pow_left_inj₀ (neg_nonneg.mpr hy.le) hroot_pos.le hpos.ne').mp he
    linarith
  · rintro rfl
    exact ⟨neg_neg_of_pos hroot_pos, (hn.neg_pow _).trans hroot⟩

/-- **The unique real odd root is differentiable exactly away from zero.**
For odd $n\ge3$, each real $x$ has exactly one real $n$th root $g(x)$. At every $x\ne0$ the
function $g$ has derivative $1/(n g(x)^{n-1})$, and $g$ is not differentiable at zero.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.4, Exercise 4.4.4,
p. 179. The displayed reciprocal derivative formula for the odd root away from zero is computed
here. -/
theorem odd_root_and_derivative {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    ∃ g : ℝ → ℝ, (∀ x y : ℝ, y ^ n = x ↔ y = g x) ∧
      (∀ x ≠ 0, HasDerivAt g ((n : ℝ) * g x ^ (n - 1))⁻¹ x) ∧ ¬ DifferentiableAt ℝ g 0 := by
  have hn0 : n ≠ 0 := by omega
  have hsurj : Function.Surjective (fun y : ℝ => y ^ n) := by
    intro x
    rcases le_or_gt 0 x with hx | hx
    · exact ⟨x ^ (n : ℝ)⁻¹, rpow_inv_natCast_pow hx hn0⟩
    · refine ⟨-((-x) ^ (n : ℝ)⁻¹), ?_⟩
      change (-((-x) ^ (n : ℝ)⁻¹)) ^ n = x
      rw [hn.neg_pow, rpow_inv_natCast_pow (neg_nonneg.mpr hx.le) hn0, neg_neg]
  let e : ℝ ≃o ℝ := hn.strictMono_pow.orderIsoOfSurjective (fun y : ℝ => y ^ n) hsurj
  have hroot (x : ℝ) : e.symm x ^ n = x := e.apply_symm_apply x
  have h0 : e.symm 0 = 0 := hn.strictMono_pow.injective ((hroot 0).trans (zero_pow hn0).symm)
  refine ⟨e.symm, fun x y => ⟨fun hy => hn.strictMono_pow.injective (hy.trans (hroot x).symm),
    fun hy => hy ▸ hroot x⟩, ?_, ?_⟩
  · intro x hx
    have hne : e.symm x ≠ 0 := fun he => hx (by simpa [he, hn0] using (hroot x).symm)
    exact (hasDerivAt_pow n (e.symm x)).of_local_left_inverse e.symm.continuous.continuousAt
      (mul_ne_zero (by exact_mod_cast hn0) (pow_ne_zero _ hne)) (Eventually.of_forall hroot)
  · apply not_differentiableAt_of_local_left_inverse_hasDerivAt_zero (f := fun y : ℝ => y ^ n)
    · simpa [h0, show n - 1 ≠ 0 by omega] using hasDerivAt_pow n (e.symm 0)
    · exact Eventually.of_forall hroot

end Real
