/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1048.lean` (google-deepmind/formal-conjectures, commit
1743add1b050bbae87257794a29f68ad2d7d6df8):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Analysis.ErdosProblem1048
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.Analysis.ErdosProblem1048.Components

/-!
# The components of the sublevel sets of `zⁿ - rⁿ` shrink

For `r > 1` every connected component of `{z : ‖zⁿ - rⁿ‖ ≤ 1}` is a rotated copy of the image of
the closed unit disc around `rⁿ` under the principal `n`-th root
(`MathlibExt.Analysis.ErdosProblem1048.Components.rootPiece_decomposition`). Every point `z` of
that image lies within `(1 / r) ^ (n - 1)` of `r`: `zⁿ - rⁿ = (z - r) Σ_{i < n} zⁱ r^(n - 1 - i)`,
every term of the sum has nonnegative real part because the argument of `z` is less than
`π / (2n)` in absolute value, and the term with `i = 0` is `r^(n - 1)`. Each component therefore
has diameter at most `2 (1 / r) ^ (n - 1)`, which tends to `0`.
-/

@[expose] public section

open Filter Polynomial

namespace MathlibExt.Analysis.ErdosProblem1048Wanted

/-- **Components of sublevel sets of zⁿ - rⁿ shrink.**
The statement that, for every real $r > 1$ and every $\varepsilon > 0$, for all sufficiently large
natural numbers $n$, every connected component of $\{ z \in \mathbb{C} : |z^n - r^n| \le 1 \}$ has
diameter less than $\varepsilon$. Diameters are taken in $[0, \infty]$.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, for $r > 1$ and $f(z) = z^n - r^n$,
the set $\{ z : |f(z)| \le 1 \}$ has $n$ connected components, all with diameter tending to $0$
as $n \to \infty$. -/
def smallDiameter : Prop :=
  ∀ (r : ℝ) (_hr : 1 < r) (ε : ℝ) (_hε : 0 < ε),
    ∀ᶠ n : ℕ in atTop, ∀ f : ℂ[X], f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n) →
      ∀ z ∈ levelSet f,
        Metric.ediam (connectedComponentIn (levelSet f) z) < ENNReal.ofReal ε

/- For `r > 1`, `n ≥ 1` and `‖w - rⁿ‖ ≤ 1`, the principal `n`-th root of `w` lies within
`(1 / r) ^ (n - 1)` of `r`. -/
private theorem norm_root_sub_le {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) {w : ℂ}
    (hw : ‖w - (r : ℂ) ^ n‖ ≤ 1) : ‖w ^ ((n : ℂ)⁻¹) - (r : ℂ)‖ ≤ r⁻¹ ^ (n - 1) := by
  have hn0 : n ≠ 0 := by omega
  have hr0 : 0 < r := by linarith
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  set z : ℂ := w ^ ((n : ℂ)⁻¹) with hz
  -- `w` lies in the right half-plane
  have hw_re : 0 < w.re := by
    have h1 : ‖(r : ℂ) ^ n - w‖ ≤ 1 := by rwa [norm_sub_rev]
    have h2 := Complex.re_le_norm ((r : ℂ) ^ n - w)
    have h3 : ((r : ℂ) ^ n).re = r ^ n := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.sub_re, h3] at h2
    linarith [one_lt_pow₀ hr hn0]
  have hw0 : w ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hw_re
    exact lt_irrefl _ hw_re
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw_re)
  -- every power `zⁱ` with `i < n` has nonnegative real part
  have hre : ∀ i < n, 0 ≤ (z ^ i).re := by
    intro i hi
    have hz_i : z ^ i = Complex.exp (Complex.log w * ((i : ℂ) * (n : ℂ)⁻¹)) := by
      rw [hz, ← Complex.cpow_nat_mul, Complex.cpow_def_of_ne_zero hw0]
    have him : (Complex.log w * ((i : ℂ) * (n : ℂ)⁻¹)).im = w.arg * ((i : ℝ) / n) := by
      have hc : (i : ℂ) * (n : ℂ)⁻¹ = (((i : ℝ) / n : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
      ring
    have hin : 0 ≤ (i : ℝ) / n ∧ (i : ℝ) / n ≤ 1 := ⟨by positivity, by
      rw [div_le_one hnpos]
      exact_mod_cast hi.le⟩
    have habs : |w.arg * ((i : ℝ) / n)| < Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg hin.1]
      calc |w.arg| * ((i : ℝ) / n) ≤ |w.arg| * 1 :=
            mul_le_mul_of_nonneg_left hin.2 (abs_nonneg _)
        _ < Real.pi / 2 := by rw [mul_one]; exact harg
    rw [hz_i, Complex.exp_re, him]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [neg_abs_le (w.arg * ((i : ℝ) / n))], (le_abs_self _).trans_lt habs⟩).le
  -- `zⁿ - rⁿ` factors through the geometric sum `s`
  set s : ℂ := ∑ i ∈ Finset.range n, z ^ i * (r : ℂ) ^ (n - 1 - i) with hs
  have hgeom : s * (z - r) = w - (r : ℂ) ^ n := by
    rw [hs, geom_sum₂_mul, hz, Complex.cpow_nat_inv_pow w hn0]
  have hs_re : r ^ (n - 1) ≤ s.re := by
    have hterm : ∀ i ∈ Finset.range n, 0 ≤ (z ^ i * (r : ℂ) ^ (n - 1 - i)).re := by
      intro i hi
      rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
      exact mul_nonneg (hre i (Finset.mem_range.1 hi)) (pow_nonneg hr0.le _)
    have h0 := Finset.single_le_sum hterm (Finset.mem_range.2 (by omega : 0 < n))
    rw [pow_zero, one_mul, Nat.sub_zero, ← Complex.ofReal_pow, Complex.ofReal_re,
      ← Complex.re_sum] at h0
    rwa [hs]
  have hprod : ‖s‖ * ‖z - r‖ ≤ 1 := by
    rw [← norm_mul, hgeom]
    exact hw
  have hpos : 0 < r ^ (n - 1) := pow_pos hr0 _
  rw [inv_pow, ← mul_one (r ^ (n - 1))⁻¹, le_inv_mul_iff₀ hpos]
  exact (mul_le_mul_of_nonneg_right (hs_re.trans (Complex.re_le_norm s))
    (norm_nonneg _)).trans hprod

/-- **Diameters of sublevel components of zⁿ - rⁿ tend to zero.**
For every real $r > 1$ and every $\varepsilon > 0$, for all sufficiently large natural numbers $n$,
every connected component of $\{ z \in \mathbb{C} : |z^n - r^n| \le 1 \}$ has diameter less than
$\varepsilon$. Diameters are taken in $[0, \infty]$.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, for $r > 1$ and $f(z) = z^n - r^n$,
the set $\{ z : |f(z)| \le 1 \}$ has $n$ connected components, all with diameter tending to $0$
as $n \to \infty$. -/
public theorem smallDiameter_holds : smallDiameter := by
  intro r hr ε hε
  have hr0 : 0 < r := by linarith
  have hlim : Tendsto (fun n : ℕ => 2 * r⁻¹ ^ (n - 1)) atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hr0.le)
      (inv_lt_one_of_one_lt₀ hr)).comp (tendsto_sub_atTop_nat 1)
    simpa using h.const_mul 2
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with n hsmall hn
    f hf z hz
  subst hf
  obtain ⟨hcover, -, hcomp, -⟩ :=
    MathlibExt.Analysis.ErdosProblem1048.Components.rootPiece_decomposition hr hn
  have hS : levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) =
      {z : ℂ | ‖z ^ n - (r : ℂ) ^ n‖ ≤ 1} := by
    ext z
    simp [levelSet]
  rw [hS] at hz ⊢
  obtain ⟨k, hk, hzk⟩ := hcover z hz
  rw [hcomp k hk z hzk]
  refine lt_of_le_of_lt (Metric.ediam_le ?_) ((ENNReal.ofReal_lt_ofReal_iff hε).2 hsmall)
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hω : ‖Complex.exp (2 * Real.pi * Complex.I / n)‖ = 1 :=
    (Complex.isPrimitiveRoot_exp n (by omega)).norm'_eq_one (by omega)
  have hw1 : ‖w - (r : ℂ) ^ n‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hw1' : ‖w' - (r : ℂ) ^ n‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw'
  dsimp only
  rw [dist_eq_norm, ← mul_sub, norm_mul, norm_pow, hω, one_pow, one_mul]
  calc ‖w ^ ((n : ℂ)⁻¹) - w' ^ ((n : ℂ)⁻¹)‖
      ≤ ‖w ^ ((n : ℂ)⁻¹) - (r : ℂ)‖ + ‖(r : ℂ) - w' ^ ((n : ℂ)⁻¹)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ r⁻¹ ^ (n - 1) + r⁻¹ ^ (n - 1) := by
        rw [norm_sub_rev (r : ℂ)]
        exact add_le_add (norm_root_sub_le hr hn hw1) (norm_root_sub_le hr hn hw1')
    _ = 2 * r⁻¹ ^ (n - 1) := by ring

end MathlibExt.Analysis.ErdosProblem1048Wanted
