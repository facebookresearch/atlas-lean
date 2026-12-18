/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum

/-!
# Mahler interpolation of powers

## References

* Keith Conrad, [*Mahler expansions*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mahlerexpansions.pdf), §3, Example 3.3, equation (3.3) and subsequent discussion, pp. 8–9.
-/

open Filter Finset
open scoped Topology

namespace PadicInt

/-- **Mahler interpolation of powers.** Let $p$ be a prime and let $a\in\mathbb Z_p$ with
$|a-1|_p<1$. The Mahler series with coefficients $(a-1)^k$ defines a continuous function
$f:\mathbb Z_p\to\mathbb Z_p$, $f(x)=\sum_{k\ge0}(a-1)^k\binom{x}{k}$ for all $x\in\mathbb Z_p$,
satisfying $f(n)=a^n$ for every integer $n\ge0$. It is the unique continuous function
$\mathbb Z_p\to\mathbb Z_p$ with these values, and $f(x+y)=f(x)f(y)$ for all $x,y\in\mathbb Z_p$.

Source: Keith Conrad, [*Mahler expansions*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mahlerexpansions.pdf),
§3, Example 3.3, equation (3.3) and following discussion, pp. 8–9; §2, p. 5 (after Corollary
2.3), for the determination of a continuous function on $\mathbb Z_p$ by its values on
$\mathbb N$. That $f$ takes values in $\mathbb Z_p$ is proved here. -/
public theorem mahler_interpolates_powers {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) (ha : ‖a - 1‖ < 1) :
    let f : C(ℤ_[p], ℤ_[p]) := mahlerSeries (fun k ↦ (a - 1) ^ k)
    (∀ x : ℤ_[p], f x = ∑' k, mahler k x * (a - 1) ^ k) ∧
    (∀ n : ℕ, f n = a ^ n) ∧ (∀ x y : ℤ_[p], f (x + y) = f x * f y) ∧
    ∀ g : C(ℤ_[p], ℤ_[p]), (∀ n : ℕ, g n = a ^ n) → g = f := by
  let f : C(ℤ_[p], ℤ_[p]) := mahlerSeries (fun k ↦ (a - 1) ^ k)
  have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha
  have hn (n : ℕ) : f n = a ^ n := by
    rw [show f n = _ from mahlerSeries_apply_nat (p := p) h (le_refl n)]
    rw [← sub_add_cancel a 1, add_pow]; simp [nsmul_eq_mul, mul_comm]
  refine ⟨fun x ↦ mahlerSeries_apply h x, hn, ?_, ?_⟩
  · apply denseRange_natCast.induction_on₂ (p := fun x y : ℤ_[p] ↦ f (x + y) = f x * f y)
    · exact isClosed_eq (f.continuous.comp (continuous_fst.add continuous_snd))
        ((f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd))
    · intro m n
      rw [← Nat.cast_add, hn, hn, hn, pow_add]
  · intro g hg
    exact ContinuousMap.coe_injective (denseRange_natCast.equalizer g.continuous f.continuous
      (funext fun n ↦ (hg n).trans (hn n).symm))

end PadicInt
