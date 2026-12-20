/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A Dirichlet series with a closed half-plane of absolute convergence

## References
* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
  Chapter 16, §4, Example 4, p. 203.
-/

namespace MetaMathlibExt
open Filter Topology MeasureTheory

private lemma boundary : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹ / (Real.log n)^2) := by
  let f (x : ℝ) := x⁻¹ / (Real.log x)^2
  have anti : AntitoneOn f (Set.Ici (2:ℝ)) := by
    intro x hx y hy hxy
    have hx' : 1 < x := by change 2 ≤ x at hx; linarith
    have hy' : 1 < y := hx'.trans_le hxy
    have L := Real.log_le_log (by linarith : 0 < x) hxy
    dsimp [f]; have hx0 : 0 < x := by linarith
    have hlog := Real.log_pos hx'
    gcongr
  exact anti.summable_of_integrableOn_Ioi (N := 2)
    (integrableOn_inv_div_log_sq_Ioi (by norm_num)) (fun x hx ↦ by
      have h : (2:ℝ)<x := hx; dsimp [f]; positivity)

/-- **A logarithmically weighted Dirichlet series converges absolutely on a closed half-plane.**
For a complex number $s$, the series with terms $1/(n^s (\log n)^2)$, indexed by integers
$n\ge2$, converges absolutely if and only if $\operatorname{Re}(s)\ge1$. Here $\log$ is the
natural logarithm, and the initial index avoids the undefined coefficient at $n=1$.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
Chapter 16, §4, Example 4, p. 203, gives the closed absolute-convergence domain. -/
public theorem log_squared_dirichlet_closed_halfplane (s : ℂ) :
    Summable (fun k : ℕ ↦ ‖(1 : ℂ) / (((k+2 : ℕ) : ℂ)^s * (Real.log (k+2 : ℕ) : ℂ)^2)‖) ↔
      1 ≤ s.re := by
  let F (n : ℕ) := ‖(1 : ℂ) / ((n : ℂ)^s * (Real.log n : ℂ)^2)‖
  change Summable (fun k ↦ F (k+2)) ↔ _
  rw [summable_nat_add_iff 2]
  have nf {n : ℕ} (hn : 2 ≤ n) : F n = ((n:ℝ)^s.re * (Real.log n)^2)⁻¹ := by
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    simp only [F, one_div, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg h1), Complex.norm_natCast_cpow_of_pos (show 0<n by omega)]
  constructor
  · intro h; by_contra! hs
    have L := ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hs)).comp_tendsto
      tendsto_natCast_atTop_atTop).eventuallyLE
    have harm : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      apply h.of_norm_bounded_eventually; rw [Nat.cofinite_eq_atTop]
      filter_upwards [L,eventually_ge_atTop 2] with n l hn
      have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
      have le : (Real.log n)^2 ≤ (n:ℝ)^(1-s.re) := by
        simpa [Function.comp_def,Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg,
          Real.rpow_nonneg h0.le] using l
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h0.le), nf hn]
      apply inv_anti₀ (mul_pos (Real.rpow_pos_of_pos h0 _) (sq_pos_of_pos (Real.log_pos h1)))
      calc (n:ℝ)^s.re * (Real.log n)^2 ≤ (n:ℝ)^s.re * (n:ℝ)^(1-s.re) := by gcongr
           _ = n := by rw [← Real.rpow_add h0]; simp
    exact Real.not_summable_one_div_natCast (by simpa [one_div] using harm)
  · intro hs; apply boundary.of_norm_bounded_eventually; rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
    have hF : 0 ≤ F n := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hF, nf hn, mul_inv_rev, div_eq_inv_mul]
    have H : (n:ℝ) ≤ (n:ℝ)^s.re := by simpa using Real.rpow_le_rpow_of_exponent_le h1.le hs
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity : 0 < (n:ℝ)) H)
      (inv_nonneg.mpr (sq_nonneg (Real.log (n:ℝ))))

end MetaMathlibExt
