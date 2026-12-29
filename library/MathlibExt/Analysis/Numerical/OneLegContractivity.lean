/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.DissipativeSystem
public import MathlibExt.Analysis.Numerical.GStability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Contractivity of G-stable one-leg methods

A multistep solver starts from a block of values. To measure the effect of perturbing
those values, compare two numerical solutions of the same autonomous dissipative system
at a common positive step size. The matrix witnessing G-stability gives a norm on the
block of their last $k$ differences, ordered from newest to oldest. Advancing the block
by one step cannot increase this norm.

The one-leg convention in `LinearMultistepData.IsOneLegStep` normalizes both characteristic
polynomials by the nonzero value $s = \sigma(1)$ before applying the one-leg formula.
This keeps the comparison independent of a common rescaling of the method's coefficients.

## References

* [E. Süli, *Numerical Solution of Ordinary Differential Equations*, University of Oxford
  (2 March 2022, §5, Definition 15, (93) and (96) on p. 60, Definition 17 and the
  contractivity calculation on pp. 61–62)][suli2022numerical].
-/

namespace MathlibExt.Analysis.Numerical

open LinearMultistepData

/-- **Contractivity of a G-stable one-leg method.** Let $f$ be an autonomous dissipative
field on real Euclidean space. Consider a linear $k$-step method with $k > 0$,
$\alpha_k \ne 0$, at least one of $\alpha_0,\beta_0$ nonzero, and $s=\sigma(1)\ne 0$.
Two sequences $u,v$ satisfy the same one-leg equation
$\rho(E)y_n=h s f(\sigma(E)y_n/s)$ for a fixed $h>0$ and all $n\ge 0$.

Let $G$ be any symmetric positive-definite matrix witnessing G-stability. The hypothesis
`hG` is the witness condition from `gStable`, including its bound for every sequence.
For the newest-first differences $D_n=(u_{n+k-1}-v_{n+k-1},\ldots,u_n-v_n)$, the
conclusion is $\|D_{n+1}\|_G \le \|D_n\|_G$ at every step. Nonzero $s$ is already
part of the step relation.

Source: [E. Süli, *Numerical Solution of Ordinary Differential Equations*, University of
Oxford (2 March 2022, §5, Definition 15, (93), (96) and the calculation following
Definition 17, pp. 60–62)][suli2022numerical]. Here (96) is applied to the normalized
coefficients. In the last line on p. 61 a factor $h$ appears twice on the second field
term. We use the common factor on both terms as in the preceding line. -/
public theorem oneLeg_gNorm_sub_le {k m : ℕ} {hk : 0 < k} {α β : Fin (k + 1) → ℝ}
    {hα : α (Fin.last k) ≠ 0} {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}
    {G : Matrix (Fin k) (Fin k) ℝ}
    (hG : let method := linearMultistepMethod k hk α β hα h₀
          G.PosDef ∧ ∀ (z : ℕ → EuclideanSpace ℝ (Fin m)) (j : ℕ),
            gNorm k m G (fun i => z (j + 1 + (k - 1 - i.val))) ^ 2 -
              gNorm k m G (fun i => z (j + (k - 1 - i.val))) ^ 2 ≤
            2 * inner ℝ
              (method.rho.sum fun i a => a • z (j + i))
              (method.sigma.sum fun i b => b • z (j + i)) / (method.sigma.eval 1) ^ 2)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf : IsDissipativeSystem 0 (fun _ => f)) {h : ℝ} (hh : 0 < h)
    {u v : ℕ → EuclideanSpace ℝ (Fin m)}
    (hu : ∀ j, (linearMultistepMethod k hk α β hα h₀).IsOneLegStep f h u j)
    (hv : ∀ j, (linearMultistepMethod k hk α β hα h₀).IsOneLegStep f h v j) (n : ℕ) :
    gNorm k m G (fun i => (u - v) (n + 1 + (k - 1 - i.val))) ≤
      gNorm k m G (fun i => (u - v) (n + (k - 1 - i.val))) := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  apply sub_nonpos.mp
  refine (hG.2 (u - v) n).trans (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos zero_le_two ?_) (sq_nonneg _))
  -- Convert both characteristic polynomials to the finite windows in the step relation.
  have window (c : Fin (k + 1) → ℝ) :
      ((Polynomial.ofFn (k + 1) c).sum fun j a => a • (u - v) (n + j)) =
        (∑ i, c i • u (n + i.val)) - ∑ i, c i • v (n + i.val) := by
    rw [Polynomial.sum_over_range' (f := fun j a => a • (u - v) (n + j)) _
      (fun _ => zero_smul ℝ _) (k + 1) (Polynomial.ofFn_natDegree_lt (Nat.succ_pos k) c),
      Finset.sum_range, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.ofFn_coeff_eq_val_of_lt c i.isLt]
    exact smul_sub (c i) _ _
  obtain ⟨hs, hu'⟩ := isOneLegStep_iff_coefficients.mp (hu n)
  have hv' := (isOneLegStep_iff_coefficients.mp (hv n)).2
  change inner ℝ
    ((Polynomial.ofFn (k + 1) α).sum fun j a => a • (u - v) (n + j))
    ((Polynomial.ofFn (k + 1) β).sum fun j b => b • (u - v) (n + j)) ≤ 0
  rw [window α, window β, hu', hv', ← smul_sub]
  -- The two factors of s have the same sign even when the coefficients were negated.
  let s := ∑ i, β i
  let B (y : ℕ → EuclideanSpace ℝ (Fin m)) := ∑ i, β i • y (n + i.val)
  change inner ℝ ((h * s) • (f (s⁻¹ • B u) - f (s⁻¹ • B v))) (B u - B v) ≤ 0
  have scale : B u - B v = s • (s⁻¹ • B u - s⁻¹ • B v) := by
    rw [smul_sub, smul_inv_smul₀ hs, smul_inv_smul₀ hs]
  rw [scale, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_assoc h s s]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hh.le (mul_self_nonneg s))
    (hf 0 le_rfl (s⁻¹ • B u) (s⁻¹ • B v))

end MathlibExt.Analysis.Numerical
