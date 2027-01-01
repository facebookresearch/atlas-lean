/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.Convex.FirstOrderCondition
import MathlibExt.Analysis.Convex.GradientDescent

/-!
# Baillon–Haddad theorem

For a convex, everywhere Fréchet differentiable function on a real Hilbert space and `L > 0`,
`WantedExt.Analysis.BaillonHaddadWanted.baillon_haddad` proves the equivalence of an `L`-Lipschitz
gradient, the quadratic upper bound, the two-point smooth convex inequality and
`1 / L`-cocoercivity. The proof follows these implications in a cycle.

## Main results

- `WantedExt.Analysis.BaillonHaddadWanted.baillon_haddad`: the three adjacent equivalences.

## References

J.-B. Baillon and G. Haddad, "Quelques propriétés des opérateurs angle-bornés et
`n`-cycliquement monotones," _Israel Journal of Mathematics_ 26(2):137–150, 1977, Corollaire 10,
doi:10.1007/BF03007664; H. H. Bauschke and P. L. Combettes, _Convex Analysis and Monotone
Operator Theory in Hilbert Spaces_, 2nd ed., Springer, 2017, Theorem 18.15,
doi:10.1007/978-3-319-48311-5.
-/

@[expose] public section

namespace WantedExt.Analysis.BaillonHaddadWanted

/-- **Baillon–Haddad theorem.** Let `f : E → ℝ` be convex and Fréchet differentiable everywhere on
a real Hilbert space `E`, and let `L > 0`. Then the following four conditions, for all `x, y ∈ E`,
are equivalent:
(1) the gradient is `L`-Lipschitz, `‖∇f(x) - ∇f(y)‖ ≤ L * ‖x - y‖`;
(2) the descent inequality, `f(y) ≤ f(x) + ⟪∇f(x), y - x⟫ + (L / 2) * ‖y - x‖ ^ 2`;
(3) the two-point smooth convex inequality,
`f(x) + ⟪∇f(x), y - x⟫ + (1 / (2 * L)) * ‖∇f(y) - ∇f(x)‖ ^ 2 ≤ f(y)`;
(4) the gradient is `1 / L`-cocoercive,
`(1 / L) * ‖∇f(x) - ∇f(y)‖ ^ 2 ≤ ⟪∇f(x) - ∇f(y), x - y⟫`.
In particular, `L`-Lipschitz continuity of `∇f` holds if and only if `∇f` is `1 / L`-cocoercive.

Sources: J.-B. Baillon and G. Haddad, "Quelques propriétés des opérateurs angle-bornés et
`n`-cycliquement monotones," _Israel Journal of Mathematics_ 26(2):137–150, 1977, Corollaire 10,
doi:10.1007/BF03007664; H. H. Bauschke and P. L. Combettes, _Convex Analysis and Monotone
Operator Theory in Hilbert Spaces_, 2nd ed., Springer, 2017, Theorem 18.15,
doi:10.1007/978-3-319-48311-5. -/
public theorem baillon_haddad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {L : ℝ} (hL : 0 < L) :
    ((∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) ↔
      (∀ x y, f y ≤ f x + inner ℝ (gradient f x) (y - x) + L / 2 * ‖y - x‖ ^ 2)) ∧
    ((∀ x y, f y ≤ f x + inner ℝ (gradient f x) (y - x) + L / 2 * ‖y - x‖ ^ 2) ↔
      (∀ x y, f x + inner ℝ (gradient f x) (y - x) +
        1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y)) ∧
    ((∀ x y, f x + inner ℝ (gradient f x) (y - x) +
        1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y) ↔
      (∀ x y, 1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤
        inner ℝ (gradient f x - gradient f y) (x - y)))
    := by
  have hAB : (∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) →
      (∀ x y, f y ≤ f x + inner ℝ (gradient f x) (y - x) + L / 2 * ‖y - x‖ ^ 2) := by
    intro hA x y
    have hsmooth : LipschitzWith (NNReal.mk L hL.le) (gradient f) := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      simpa only [dist_eq_norm, NNReal.coe_mk] using hA u v
    simpa only [add_sub_cancel] using
      MetaMathlibExt.gradientDescent_descent_lemma hL.le hdiff hsmooth x (y - x)
  have hBC : (∀ x y, f y ≤ f x + inner ℝ (gradient f x) (y - x) +
      L / 2 * ‖y - x‖ ^ 2) →
      (∀ x y, f x + inner ℝ (gradient f x) (y - x) +
        1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y) := by
    intro hB x y
    let v := gradient f y - gradient f x
    let z := y - (1 / L) • v
    have hlo := MathlibExt.Analysis.Convex.FirstOrderCondition.add_fderiv_le_of_convexOn
      hconv (Set.mem_univ x) (Set.mem_univ z) (hdiff x).hasGradientAt.hasFDerivAt
    have hlo' : f x + inner ℝ (gradient f x) (z - x) ≤ f z := by
      simpa using hlo
    have hhi := hB y z
    have hzx : z - x = (y - x) - (1 / L) • v := by dsimp [z]; abel
    have hzy : z - y = -((1 / L) • v) := by dsimp [z]; abel
    rw [hzx, inner_sub_right, inner_smul_right] at hlo'
    rw [hzy, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL), mul_pow] at hhi
    have hv : inner ℝ (gradient f y) v - inner ℝ (gradient f x) v = ‖v‖ ^ 2 := by
      rw [← inner_sub_left]
      exact real_inner_self_eq_norm_sq v
    have hc : L / 2 * ((1 / L) ^ 2 * ‖v‖ ^ 2) = 1 / (2 * L) * ‖v‖ ^ 2 := by
      field_simp
    rw [hc] at hhi
    have hi : (1 / L) * (inner ℝ (gradient f y) v - inner ℝ (gradient f x) v) =
        2 * (1 / (2 * L) * ‖v‖ ^ 2) := by
      rw [hv]
      field_simp
    change f x + inner ℝ (gradient f x) (y - x) + 1 / (2 * L) * ‖v‖ ^ 2 ≤ f y
    linarith
  have hCD : (∀ x y, f x + inner ℝ (gradient f x) (y - x) +
      1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y) →
      (∀ x y, 1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤
        inner ℝ (gradient f x - gradient f y) (x - y)) := by
    intro hC x y
    have hxy := hC x y
    have hyx := hC y x
    rw [norm_sub_rev (gradient f y) (gradient f x)] at hxy
    have hi : inner ℝ (gradient f x - gradient f y) (x - y) =
        -inner ℝ (gradient f x) (y - x) - inner ℝ (gradient f y) (x - y) := by
      rw [inner_sub_left, ← inner_neg_right, neg_sub]
    have hc : 1 / L = 2 * (1 / (2 * L)) := by field_simp
    rw [hi, hc]
    linarith
  have hDA : (∀ x y, 1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤
      inner ℝ (gradient f x - gradient f y) (x - y)) →
      (∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) := by
    intro hD x y
    have h := (hD x y).trans (real_inner_le_norm _ _)
    have hm := mul_le_mul_of_nonneg_left h hL.le
    have hc : L * (1 / L * ‖gradient f x - gradient f y‖ ^ 2) =
        ‖gradient f x - gradient f y‖ ^ 2 := by field_simp
    rw [hc] at hm
    by_cases hz : ‖gradient f x - gradient f y‖ = 0
    · rw [hz]
      positivity
    · have hp := lt_of_le_of_ne (norm_nonneg (gradient f x - gradient f y)) (Ne.symm hz)
      nlinarith
  exact ⟨⟨hAB, fun hB => hDA (hCD (hBC hB))⟩,
    ⟨hBC, fun hC => hAB (hDA (hCD hC))⟩,
    ⟨hCD, fun hD => hBC (hAB (hDA hD))⟩⟩

end WantedExt.Analysis.BaillonHaddadWanted
