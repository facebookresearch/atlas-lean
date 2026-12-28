/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negligible shared-blocker charge at logarithmic moment order

The failure probability per pair of live slots is polynomially small, while the ratio
of the threshold to the stratum scale tends to zero. The estimate is uniform in the
capacity of the third slot, even if it varies with the size of the graph.
-/

@[expose] public section

namespace FourFiveColouring

namespace SharedAsymptotic

open Filter

/-- **Moment order for polynomially small tails.** For a graph size $n$, the moment order is the
nonnegative integer ceiling of $10\log n$, with the real logarithm extended by $\log0=0$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def order (n : ℕ) : ℕ := ⌈10 * Real.log (n : ℝ)⌉₊

/-- **Polynomial decay at the logarithmic moment order.** For $n\geq2$, setting $r=\lceil10\log
n\rceil$ gives $4^{-r}\leq n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem failure_le {n : ℕ} (hn : 2 ≤ n) : (1 / 4 : ℝ) ^ order n ≤ 1 / (n : ℝ) ^ 10 := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl : 1 ≤ Real.log 4 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    exact Real.exp_one_lt_three.le.trans (by norm_num)
  have hi : 10 * Real.log (n:ℝ) ≤ (order n : ℝ) := Nat.le_ceil _
  have he : 10 * Real.log (n:ℝ) ≤ order n * Real.log 4 :=
    hi.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hl)
  have hp := Real.exp_le_exp.mpr he
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)] at hp
  have h10 : Real.exp (10 * Real.log (n:ℝ)) = (n:ℝ) ^ 10 := by
    simpa only [Nat.cast_ofNat,Real.exp_log (zero_lt_one.trans hn')] using
      Real.exp_nat_mul (Real.log (n:ℝ)) 10
  rw [h10] at hp
  simpa only [one_div,inv_pow] using inv_anti₀ (show 0 < (n:ℝ) ^ 10 by positivity) hp

end SharedAsymptotic

end FourFiveColouring
