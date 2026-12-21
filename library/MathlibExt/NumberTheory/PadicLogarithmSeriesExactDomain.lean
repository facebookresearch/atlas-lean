/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Exact convergence domain of the p-adic logarithm series

## References
* Robert B. Ash, [*A Course in Algebraic Number Theory*, Chapter 9](https://web.archive.org/web/20210715201424id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter9.pdf),
  §9.4, problem 6, p. 9, and its [worked solution](https://web.archive.org/web/20210715201405id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 10.
-/

namespace MetaMathlibExt
open Filter Topology

private lemma inv_norm_nat (p n : ℕ) [hp : Fact p.Prime] : ‖(n : ℚ_[p])‖⁻¹ ≤ (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn), Padic.valuation_natCast,
    zpow_neg, inv_inv, zpow_natCast, Nat.multiplicity_eq_factorization hp.out]
  exact_mod_cast Nat.ordProj_le p hn

/-- **The p-adic logarithm series converges exactly on the open unit ball.**
Let $p$ be a prime and $x\in\mathbb Q_p$. The series for $\log(1+x)$ with terms
$(-1)^{n+1}x^n/n$ for $n\ge1$ converges if and only if $\lVert x\rVert_p<1$.
In particular, it diverges when $\lVert x\rVert_p=1$.

Source: R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 9](https://web.archive.org/web/20210715201424id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter9.pdf),
§9.4, problem 6, p. 9 and [worked solution](https://web.archive.org/web/20210715201405id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 10. -/
public theorem padic_logarithm_series_exact_domain (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    Summable (fun n : ℕ ↦ ((-1 : ℚ_[p]) ^ (n+1) / n) * x ^ n) ↔ ‖x‖ < 1 := by
  let f (n : ℕ) := ((-1 : ℚ_[p]) ^ (n+1) / n) * x ^ n
  have nf (n : ℕ) : ‖f n‖ = ‖(n : ℚ_[p])‖⁻¹ * ‖x‖ ^ n := by simp [f,norm_mul,norm_div,norm_pow]
  change Summable f ↔ _
  constructor
  · intro hs; by_contra! hx
    have ht := (tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_atTop_zero).eventually_lt_const
      (by norm_num : (0:ℝ) < 1)
    obtain ⟨n,hn⟩ := eventually_atTop.mp ht
    have hn' : ‖((n+1:ℕ) : ℚ_[p])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one (p := p) (n+1)
    have pos : 0 < ‖((n+1:ℕ) : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hle : 1 ≤ ‖f (n+1)‖ := by
      rw [nf]; exact one_le_mul_of_one_le_of_one_le (one_le_inv₀ pos |>.mpr hn') (one_le_pow₀ hx)
    exact (hn (n+1) (by omega)).not_ge hle
  · intro hx
    have major : Summable (fun n : ℕ ↦ (n : ℝ) * ‖x‖ ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖x‖) (by simpa using hx)
    apply major.of_norm_bounded; intro n; rw [nf]
    exact mul_le_mul_of_nonneg_right (inv_norm_nat p n) (pow_nonneg (norm_nonneg _) _)

end MetaMathlibExt
