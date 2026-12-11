/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Removing the initial power of a convergent power series

Dropping finitely many coefficients leaves the radius unchanged. After the first nonzero
coefficient has been brought to degree zero, the shifted series represents the factor on
the original ball, not just on a possibly smaller neighborhood of the center.
-/

public section

open Set
open scoped ENNReal

namespace FormalMultilinearSeries

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma fslope_radius (p : FormalMultilinearSeries 𝕜 𝕜 E) : p.fslope.radius = p.radius := by
  have hn (n : ℕ) : ‖p.fslope n‖ = ‖p.shift n‖ := by
    simp only [shift, ContinuousMultilinearMap.curryRight_norm, norm_apply_eq_norm_coef,
      coeff_fslope]
  rw [← p.radius_shift]
  exact le_antisymm (radius_le_of_le fun n ↦ (hn n).ge) (radius_le_of_le fun n ↦ (hn n).le)

/-- **Dropping finitely many coefficients preserves the radius.**
Let $p$ be a power series in one variable over a nontrivially normed field with
coefficients $c_n$ in a normed vector space. For any $k\ge0$, the series whose coefficient
of degree $n$ is $c_{n+k}$ has the same convergence radius as $p$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3,
§11.3, Exercise 11.3.7, p. 162, https://www.jirka.org/ra/. The exercise requires preservation of
radius one when factoring out a zero. The assertion for every shift and radius is derived here. -/
theorem radius_iterate_fslope (p : FormalMultilinearSeries 𝕜 𝕜 E) (k : ℕ) :
    (fslope^[k] p).radius = p.radius := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', fslope_radius, ih]

/-- **Factorization at the first nonzero coefficient on the full ball.**
Suppose $f$ is represented about $a$ by a one-variable series $p$ with Banach-space
coefficients on its open ball of convergence. If $f(a)=0$ but $f$ is not identically zero
on that ball, the first nonzero coefficient has some positive degree $k$. The series
starting at that coefficient has unchanged radius, represents a function $g$ on the whole
ball, and satisfies $g(a)\ne0$ and $f(x)=(x-a)^k g(x)$ there, with scalar multiplication
on the target.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3,
§11.3, Exercise 11.3.7, p. 162, https://www.jirka.org/ra/. The general center, radius, normed
field and complete normed target, and the explicit identification of the shifted series, are
derived here. -/
theorem exists_factor_onBall_at_order [CompleteSpace E] {p : FormalMultilinearSeries 𝕜 𝕜 E}
    {a : 𝕜} {f : 𝕜 → E} (hp : HasFPowerSeriesOnBall f p a p.radius) (hz : f a = 0)
    (hnz : ∃ x ∈ Metric.eball a p.radius, f x ≠ 0) :
    0 < p.order ∧ ∃ g : 𝕜 → E, HasFPowerSeriesOnBall g (fslope^[p.order] p) a p.radius ∧
      (fslope^[p.order] p).radius = p.radius ∧ g a ≠ 0 ∧
      ∀ x ∈ Metric.eball a p.radius, f x = (x - a) ^ p.order • g x := by
  have hpne : p ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx, hn⟩ := hnz
    have hxx : x - a ∈ Metric.eball 0 (0 : FormalMultilinearSeries 𝕜 𝕜 E).radius := by
      simpa only [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero] using hx
    exact hn (by simpa using (hp.hasSum hxx).tsum_eq.symm)
  have hc : p.coeff 0 = 0 := (hp.hasFPowerSeriesAt.coeff_zero 1).trans hz
  have horder : p.order ≠ 0 := fun he ↦ (p.order_eq_zero_iff hpne).mp he (coeff_eq_zero.mp hc)
  let q := fslope^[p.order] p
  let g (x : 𝕜) := q.sum (x - a)
  have hr : q.radius = p.radius := radius_iterate_fslope p _
  have hg : HasFPowerSeriesOnBall g q a p.radius := by
    simpa [g, hr] using (q.hasFPowerSeriesOnBall (hr ▸ hp.r_pos)).comp_sub a
  have hga : q.coeff 0 = g a := hg.hasFPowerSeriesAt.coeff_zero 1
  have hq : q.coeff 0 = p.coeff p.order := by simp [q, coeff_iterate_fslope]
  refine ⟨Nat.pos_of_ne_zero horder, g, hg, hr, fun h ↦ (p.apply_order_ne_zero hpne) ?_, ?_⟩
  · exact coeff_eq_zero.mp (hq.symm.trans (hga.trans h))
  · intro x hx
    have hxx : x - a ∈ Metric.eball 0 p.radius := by
      simpa only [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero] using hx
    have hs : HasSum (fun n ↦ (x - a) ^ n • p.coeff n) (f x) := by
      simpa [apply_eq_pow_smul_coeff] using hp.hasSum hxx
    obtain ⟨t, ht, hts⟩ := hs.exists_hasSum_smul_of_apply_eq_zero (n := p.order)
      (fun k hk ↦ coeff_eq_zero.mpr (p.apply_eq_zero_of_lt_order hk))
    have hgs : HasSum (fun n ↦ (x - a) ^ n • p.coeff (n + p.order)) (g x) := by
      simpa only [apply_eq_pow_smul_coeff, q, coeff_iterate_fslope, add_sub_cancel] using
        hg.hasSum hxx
    exact ht.symm.trans (congrArg _ (hts.unique hgs))

/-- **Removing a zero from a power series of radius one.**
Suppose $f$ is given by a scalar power series about zero of radius one and vanishes at
zero but not identically in the open unit ball. There are a positive integer $k$ and a
power series of radius one representing a function $g$ on that ball such that $g(0)\ne0$
and $f(z)=z^k g(z)$ for all $|z|<1$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3,
§11.3, Exercise 11.3.7, p. 162, https://www.jirka.org/ra/. The exercise uses the complex unit
disc. The formulation over a complete nontrivially normed field is derived here. -/
theorem exists_factor_on_unit_ball [CompleteSpace 𝕜] {p : FormalMultilinearSeries 𝕜 𝕜 𝕜}
    {f : 𝕜 → 𝕜} (hr : p.radius = 1) (hp : HasFPowerSeriesOnBall f p 0 1) (hz : f 0 = 0)
    (hn : ∃ x ∈ Metric.eball (0 : 𝕜) 1, f x ≠ 0) : ∃ k : ℕ, 0 < k ∧
      ∃ (q : FormalMultilinearSeries 𝕜 𝕜 𝕜) (g : 𝕜 → 𝕜), q.radius = 1 ∧
        HasFPowerSeriesOnBall g q 0 1 ∧ g 0 ≠ 0 ∧
        ∀ z ∈ Metric.eball (0 : 𝕜) 1, f z = z ^ k * g z := by
  obtain ⟨hk, g, hg, hrad, hg0, heq⟩ := exists_factor_onBall_at_order (p := p)
    (by simpa [hr] using hp) hz (by simpa [hr] using hn)
  exact ⟨p.order, hk, _, g, hrad.trans hr, hr ▸ hg, hg0, by simpa [hr, smul_eq_mul] using heq⟩

end FormalMultilinearSeries
