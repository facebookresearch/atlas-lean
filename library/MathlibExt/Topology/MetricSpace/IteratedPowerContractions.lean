/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.SharpLipschitzBounds
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sharp contraction factors for iterated power maps

Rescaling the unit-interval estimate gives the least Lipschitz constant after any number of
iterations. The constants can tend to zero even if the original power map is not a contraction.
-/

public section

open Set Function Filter Topology
open scoped NNReal

namespace Real

private theorem scaled_power_iff (r K : ℝ≥0) (hr : 0 < r) (j : ℕ) :
    LipschitzOnWith K (fun x : ℝ ↦ x ^ (j + 1)) (Icc 0 r) ↔
      ((j + 1 : ℕ) : ℝ≥0) * r ^ j ≤ K := by
  have hpos : 0 < (r : ℝ) := hr
  have hd (u v : ℝ) :
      dist (((r : ℝ) * u) ^ (j + 1)) (((r : ℝ) * v) ^ (j + 1)) ≤ K * dist ((r : ℝ) * u) (r * v) ↔
      dist (u ^ (j + 1)) (v ^ (j + 1)) ≤ ↑(K / r ^ j) * dist u v := by
    simp only [dist_eq, mul_pow, ← mul_sub, abs_mul, abs_pow, abs_of_pos hpos, NNReal.coe_div,
      NNReal.coe_pow, div_mul_eq_mul_div]
    rw [le_div_iff₀ (pow_pos hpos _), pow_succ']
    calc
      _ ↔ (r : ℝ) * (|u ^ (j + 1) - v ^ (j + 1)| * r ^ j) ≤ r * (K * |u - v|) := by ring_nf
      _ ↔ _ := mul_le_mul_iff_right₀ hpos
  have hmap (u : ℝ) (hu : u ∈ Icc 0 1) : (r : ℝ) * u ∈ Icc 0 (r : ℝ) :=
    ⟨mul_nonneg r.2 hu.1, mul_le_of_le_one_right r.2 hu.2⟩
  have hdiv (x : ℝ) (hx : x ∈ Icc 0 (r : ℝ)) : x / (r : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 r.2, (div_le_one hpos).mpr hx.2⟩
  rw [← le_div_iff₀ (pow_pos hr _), ← lipschitzOnWith_pow_Icc_zero_one_iff]
  constructor
  · intro h
    exact lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦
      (hd u v).mp (h.dist_le_mul _ (hmap u hu) _ (hmap v hv))
  · intro h
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have H := (hd (x / r) (y / r)).mpr (h.dist_le_mul _ (hdiv x hx) _ (hdiv y hy))
    simpa [mul_div_cancel₀ _ hpos.ne', mul_div_assoc'] using H

/-- **Least Lipschitz factor after iterating a power map on a positive-radius interval.**
For $r>0$, an integer $m\ge1$, and $n\ge0$, let $F(x)=x^m$. The $n$-fold iterate of $F$
restricted to $[0,r]$ is $K$-Lipschitz if and only if $K\ge m^n r^{m^n-1}$. This includes
$n=0$, when the map is the identity and the optimal factor is one.

Source: Finding the smallest factor of squaring on $[0,1/4]$ is posed in Jiří Lebl,
*Basic Analysis I*, v6.3, §7.6, Exercise 7.6.5(a), p. 300, https://www.jirka.org/ra/.
The general radius and exact factors for all iterates are derived here. -/
theorem lipschitzOnWith_iterate_pow_iff {r : ℝ≥0} (hr : 0 < r) {m : ℕ} (hm : 0 < m)
    (n : ℕ) (K : ℝ≥0) :
    LipschitzOnWith K (fun x : ℝ ↦ x ^ m)^[n] (Icc 0 r) ↔ (m ^ n : ℕ) * r ^ (m ^ n - 1) ≤ K := by
  rw [pow_iterate]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos hm n).ne'
  simpa [hj] using scaled_power_iff r K hr j

/-- **When the optimal Lipschitz factors of power iterates tend to zero.**
For $m\ge2$ and $r>0$, the sharp factors $m^n r^{m^n-1}$ of the successive iterates on $[0,r]$
tend to zero exactly when $r<1$.

Source: Derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.6, Exercise 7.6.5(a), p. 300,
https://www.jirka.org/ra/, asks about the single squaring step on $[0,1/4]$. -/
theorem tendsto_iterate_pow_factors_zero_iff {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 1 < m) :
    Tendsto (fun n : ℕ ↦ ((m ^ n : ℕ) : ℝ) * r ^ (m ^ n - 1)) atTop (𝓝 0) ↔ r < 1 := by
  constructor
  · intro h
    by_contra! hge
    have hone (n : ℕ) : (1 : ℝ) ≤ ((m ^ n : ℕ) : ℝ) * r ^ (m ^ n - 1) := by
      apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hge)
      exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ m) : 1 ≤ m ^ n)
    obtain ⟨n, hn⟩ := (h.eventually (eventually_lt_nhds zero_lt_one)).exists
    exact (hone n).not_gt hn
  · intro hsmall
    have hsum := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_pos hr] using hsmall)
    have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ k / r) atTop (𝓝 0) := by
      simpa using hsum.tendsto_atTop_zero.div_const r
    apply (hlim.comp (tendsto_pow_atTop_atTop_of_one_lt hm)).congr
    intro n
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos (by omega : 0 < m) n).ne'
    simp [hj, pow_succ, ← mul_assoc, hr.ne']

/-- **The optimal contraction factor and fixed point for squaring on the quarter interval.**
On $[0,1/4]$ the function $x\mapsto x^2$ takes values in the same interval. Its admissible
nonnegative Lipschitz constants are exactly $K\ge1/2$, and zero is its only fixed point.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §7.6, Exercise 7.6.5(a,b),
p. 300, https://www.jirka.org/ra/. The constant and the fixed point are determined here. -/
theorem quarter_interval_squaring :
    MapsTo (fun x : ℝ ↦ x ^ 2) (Icc 0 (1 / 4)) (Icc 0 (1 / 4)) ∧
    (∀ K : ℝ≥0, LipschitzOnWith K (fun x : ℝ ↦ x ^ 2) (Icc 0 (1 / 4)) ↔ 1 / 2 ≤ K) ∧
    fixedPoints (fun x : ℝ ↦ x ^ 2) ∩ Icc 0 (1 / 4) = {0} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact ⟨sq_nonneg _, by nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩
  · intro K
    have H := lipschitzOnWith_iterate_pow_iff (r := 1 / 4) (by norm_num) (m := 2) (by decide) 1 K
    norm_num at H
    exact H
  · ext x
    change ((x ^ 2 = x) ∧ x ∈ Icc 0 (1 / 4 : ℝ)) ↔ x = 0
    constructor
    · rintro ⟨he, hx⟩
      have h : x * (x - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · linarith [hx.2]
    · rintro rfl; norm_num

end Real
