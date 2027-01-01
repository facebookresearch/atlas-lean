/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.CauchyRow
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Periodic weights in a Cauchy row

Split the absolutely convergent sum into its residue classes before estimating their tails. This
keeps the signed sum of the weights in the main term.
-/

namespace MetaMathlibExt.StarkHeegner

open Real

/-- **Cauchy row with periodic weights.** Suppose $|w(x)|\le1$ and $w(x+k)=w(x)$ on the integers,
where $k>0$. For real $a$ and $b>0$, the sum of $w(x)b/((a+x)^2+b^2)$ converges absolutely and
differs from $(\pi/k)\sum_{j=0}^{k-1}w(j)$ by at most $2\pi r/(1-r)$, $r=e^{-2\pi b/k}$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§§5–6, (17.23) and (17.27))][openmaths2026classnumbersi]. -/
public theorem periodic_cauchy_bound (k : ℕ) [NeZero k] (a b : ℝ) (hb : 0 < b) (w : ℤ → ℝ)
    (hper : ∀ m j : ℤ, w (m * k + j) = w j) (hw : ∀ j, |w j| ≤ 1) :
    let f := fun x : ℤ ↦ w x * (b / ((a + x) ^ 2 + b ^ 2))
    let r := exp (-2 * π * (b / k))
    Summable f ∧ |(∑' x, f x) - (π / k) * ∑ j : Fin k, w j| ≤ 2 * π * r / (1 - r) := by
  intro f r
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hb' : 0 < b / k := div_pos hb hk
  have hf : Summable f := (shifted_cauchy_row_bound a b hb).1.of_norm_bounded fun x ↦ by
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ b / ((a + x) ^ 2 + b ^ 2))]
    exact mul_le_of_le_one_left (by positivity) (hw x)
  let g (j : Fin k) (m : ℤ) := (b / k) / ((((a + j.val) / k) + m) ^ 2 + (b / k) ^ 2)
  have hrow (j : Fin k) := shifted_cauchy_row_bound ((a + j.val) / k) (b / k) hb'
  let e := (Equiv.prodComm (Fin k) ℤ).trans (Int.divModEquiv k).symm
  have hsplit (j : Fin k) (m : ℤ) : f (e (j, m)) = (w j / k) * g j m := by
    change w (m * k + j) * (b / ((a + ((m * k + j : ℤ) : ℝ)) ^ 2 + b ^ 2)) = _
    rw [hper]
    dsimp only [g]
    push_cast
    have hD : 0 < (a + ((m : ℝ) * k + j.val)) ^ 2 + b ^ 2 := by positivity
    have hD' : 0 < ((a + j.val) / k + m) ^ 2 + (b / k) ^ 2 := by positivity
    field_simp
    ring
  have hpair : Summable (fun z : Fin k × ℤ ↦ f (e z)) := e.summable_iff.mpr hf
  have heq : (∑' x, f x) = ∑ j : Fin k, (w j / k) * ∑' m : ℤ, g j m := by
    rw [← e.tsum_eq f, hpair.tsum_prod, tsum_fintype]
    simp_rw [hsplit, tsum_mul_left]
  refine ⟨hf, ?_⟩
  rw [heq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin k, |(w j / k) * (∑' m, g j m) - (π / k) * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, (1 / (k : ℝ)) * (2 * π * r / (1 - r)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [show w j / k * (∑' m, g j m) - π / k * w j = w j / k * ((∑' m, g j m) - π) by ring,
        abs_mul, abs_div, abs_of_pos hk]
      exact mul_le_mul (div_le_div_of_nonneg_right (hw _) hk.le) (hrow j).2 (abs_nonneg _)
        (by positivity)
    _ = _ := by simp [hk.ne']

end MetaMathlibExt.StarkHeegner
