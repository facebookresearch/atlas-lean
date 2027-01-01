/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centered averages control the distance from an endpoint chord

Let $f$ be continuous on $[a,b]$, with $a<b$. Suppose that at each interior point, for
arbitrarily small radii $r>0$, the absolute error between $f$ and its centered average
is at most $k r^2$ for a common $k$. This gives a sharp bound on the deviation from the
endpoint chord. No derivative of $f$ is assumed.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace MathlibExt.CenteredMeans

local notation "M" => (fun (f : ℝ → ℝ) (x r : ℝ) ↦ (∫ t in x - r..x + r, f t) / (2 * r))

/-- **Centering an interval average adds a known constant to a quadratic polynomial.**
For real coefficients $u,v,w$, the average of $u+vt+wt^2$ on the interval of radius $r>0$
about $x$ equals its value at $x$ plus $wr^2/3$.

Source: proved here by integration. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.1,
Exercise 6.1.11, p. 233, https://www.jirka.org/ra/, concerns convergence of centered averages. -/
theorem average_quadratic (u v w x : ℝ) {r : ℝ} (hr : 0 < r) :
    M (fun t ↦ u + v * t + w * t ^ 2) x r = u + v * x + w * x ^ 2 + w * r ^ 2 / 3 := by
  have ci {g : ℝ → ℝ} (hg : Continuous g) := hg.intervalIntegrable (μ := volume) (x - r) (x + r)
  simp only
  rw [intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_add (ci continuous_const) (ci (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  field_simp; ring

private theorem upper_bound {a b k m d : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ m * a + d) (hb : f b ≤ m * b + d)
    (hm : ∀ x ∈ Ioo a b, ∀ δ > 0, ∃ r ∈ Ioo 0 δ, f x - M f x r ≤ k * r ^ 2)
    {x : ℝ} (hx : x ∈ Icc a b) : f x ≤ m * x + d + 3 * k * (x - a) * (b - x) := by
  have ht (s : ℝ) (hs : k < s) : f x ≤ m * x + d + 3 * s * (x - a) * (b - x) := by
    let P (z : ℝ) := m * z + d + 3 * s * (z - a) * (b - z)
    let g (z : ℝ) := f z - P z
    have hg : ContinuousOn g (Icc a b) := hf.sub (by dsimp [P]; fun_prop)
    obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hg
    by_contra! hbad
    have hpos : 0 < g y := (sub_pos.mpr hbad).trans_le (hmax hx)
    have hya : a < y := hy.1.lt_of_ne fun e ↦ by
      subst y; apply ha.not_gt; simpa [g, P] using hpos
    have hyb : y < b := hy.2.lt_of_ne fun e ↦ by
      subst y; apply hb.not_gt; simpa [g, P] using hpos
    obtain ⟨r, ⟨hr, hsmall⟩, hlocal⟩ := hm y ⟨hya, hyb⟩ (min (y - a) (b - y))
      (lt_min (sub_pos.mpr hya) (sub_pos.mpr hyb))
    have hsub : Icc (y - r) (y + r) ⊆ Icc a b := by
      apply Icc_subset_Icc <;> linarith [min_le_left (y - a) (b - y), min_le_right (y - a) (b - y)]
    let u := g y + d - 3 * s * a * b
    let v := m + 3 * s * (a + b)
    let Q (z : ℝ) := u + v * z + (-3 * s) * z ^ 2
    have hQ (z : ℝ) : Q z = g y + P z := by dsimp [Q, u, v, P]; ring
    have hyr : y - r ≤ y + r := by linarith
    have hi := intervalIntegral.integral_mono_on hyr
      (ContinuousOn.intervalIntegrable_of_Icc hyr (hf.mono hsub))
      ((by dsimp [Q]; fun_prop : Continuous Q).intervalIntegrable (μ := volume) _ _)
      (fun z hz ↦ by rw [hQ]; exact sub_le_iff_le_add.mp (hmax (hsub hz)))
    have hM : M f y r ≤ M Q y r := div_le_div_of_nonneg_right hi (by positivity)
    have he : M Q y r = f y - s * r ^ 2 := by
      rw [show M Q y r = Q y + (-3 * s) * r ^ 2 / 3 from average_quadratic u v (-3 * s) y hr, hQ]
      dsimp [g]; ring
    rw [he] at hM
    nlinarith [mul_pos (sub_pos.mpr hs) (sq_pos_of_pos hr)]
  apply ge_of_tendsto (f := fun s ↦ m * x + d + 3 * s * (x - a) * (b - x)) (x := 𝓝[>] k)
    (by apply ContinuousWithinAt.tendsto; fun_prop)
  exact Filter.mem_of_superset (self_mem_nhdsWithin (s := Ioi k)) (fun s hs ↦ ht s hs)

/-- **Small centered-average errors bound the deviation from an endpoint chord.**
Let $f$ be continuous on $[a,b]$, $a<b$, and agree with $mx+d$ at both ends. Suppose each
interior $x$ admits arbitrarily small radii $r>0$ for which its centered-average error is at
most $kr^2$ in absolute value. Then $|f(x)-(mx+d)|\le 3k(x-a)(b-x)$ throughout $[a,b]$.

Source: proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.11, p. 233,
https://www.jirka.org/ra/, asks for uniform convergence of averages of a constant extension.
The estimate from local quadratic errors is a separate result. -/
theorem abs_sub_chord_le_of_average_error {a b k m d : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a = m * a + d) (hb : f b = m * b + d)
    (hm : ∀ x ∈ Ioo a b, ∀ δ > 0, ∃ r ∈ Ioo 0 δ, |f x - M f x r| ≤ k * r ^ 2)
    {x : ℝ} (hx : x ∈ Icc a b) : |f x - (m * x + d)| ≤ 3 * k * (x - a) * (b - x) := by
  have H := upper_bound hab hf ha.le hb.le (fun y hy δ hδ ↦ by
    obtain ⟨r, hr, h⟩ := hm y hy δ hδ
    exact ⟨r, hr, (abs_le.mp h).2⟩) hx
  have hn (y : ℝ) : -f y = (-m) * y + (-d) ↔ f y = m * y + d := by rw [neg_mul, ← neg_add, neg_inj]
  have G := upper_bound (f := fun y ↦ -f y) (k := k) hab hf.neg
    ((hn a).mpr ha).le ((hn b).mpr hb).le
    (fun y hy δ hδ ↦ by
      obtain ⟨r, hr, h⟩ := hm y hy δ hδ
      refine ⟨r, hr, ?_⟩
      have hneg : -(f y - M f y r) ≤ k * r ^ 2 := neg_le.mp (abs_le.mp h).1
      rw [neg_sub] at hneg
      simp only [intervalIntegral.integral_neg, neg_div, sub_neg_eq_add]
      simpa only [sub_eq_add_neg, add_comm] using hneg) hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **A vanishing quadratic error along arbitrarily small radii characterizes affine functions.**
Suppose $f$ is continuous on $[a,b]$, $a<b$, with endpoint values on the line $mx+d$. It agrees
with the line on the whole interval exactly when, at every interior point and for every
$\varepsilon>0$, there are arbitrarily small $r>0$ whose centered-average error is at most
$\varepsilon r^2$ in absolute value.

Source: proved here. Compare Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.11,
p. 233, https://www.jirka.org/ra/, which concerns convergence without a prescribed rate. -/
theorem eqOn_chord_iff_small_average_error {a b m d : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a = m * a + d) (hb : f b = m * b + d) :
    EqOn f (fun x ↦ m * x + d) (Icc a b) ↔
      ∀ x ∈ Ioo a b, ∀ ε > 0, ∀ δ > 0, ∃ r ∈ Ioo 0 δ, |f x - M f x r| ≤ ε * r ^ 2 := by
  constructor
  · intro he x hx ε hε δ hδ
    let r := min δ (min (x - a) (b - x)) / 2
    have hr : 0 < r := half_pos (lt_min hδ (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)))
    have hsmall : r < min δ (min (x - a) (b - x)) := by dsimp [r] at *; linarith
    refine ⟨r, ⟨hr, hsmall.trans_le (min_le_left ..)⟩, ?_⟩
    have hs : Icc (x - r) (x + r) ⊆ Icc a b := by
      apply Icc_subset_Icc <;> linarith [min_le_right δ (min (x - a) (b - x)),
        min_le_left (x - a) (b - x), min_le_right (x - a) (b - x)]
    have hav := average_quadratic d m 0 x hr
    simp only [zero_mul, add_zero, zero_div] at hav
    have eq : M f x r = M (fun t ↦ d + m * t) x r := by
      apply congrArg (fun z : ℝ ↦ z / (2 * r)); apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by linarith : x - r ≤ x + r)]
      intro z hz; simpa [add_comm] using he (hs hz)
    rw [eq.trans hav, he (Ioo_subset_Icc_self hx)]
    simp [add_comm, mul_nonneg hε.le (sq_nonneg r)]
  · intro H x hx
    have allε (ε : ℝ) (hε : 0 < ε) := abs_sub_chord_le_of_average_error hab hf ha hb
      (fun y hy ↦ H y hy ε hε) hx
    have hz : |f x - (m * x + d)| ≤ 3 * (0 : ℝ) * (x - a) * (b - x) := by
      apply ge_of_tendsto (f := fun ε ↦ 3 * ε * (x - a) * (b - x)) (x := 𝓝[>] (0 : ℝ))
        (by apply ContinuousWithinAt.tendsto; fun_prop)
      exact Filter.mem_of_superset (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) (fun ε hε ↦ allε ε hε)
    simpa only [mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] using hz

/-- **Three is the optimal chord-bound constant even on the unit interval.**
Among continuous real functions on $[0,1]$ vanishing at both endpoints, consider those for
which every interior point has arbitrarily small radii $r>0$ with absolute centered-average
error at most $r^2$. All such functions satisfy $|f(x)|\le Cx(1-x)$ on $[0,1]$ exactly when
$C\ge3$.

Source: proved here. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.11,
p. 233, https://www.jirka.org/ra/. The optimal constant is not part of the exercise. -/
theorem unit_interval_chord_bound_iff (C : ℝ) :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = 0 → f 1 = 0 →
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ δ > 0, ∃ r ∈ Ioo 0 δ, |f x - M f x r| ≤ r ^ 2) →
      ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C * x * (1 - x)) ↔ 3 ≤ C := by
  constructor
  · intro H
    let f (x : ℝ) := 0 + 3 * x + (-3) * x ^ 2
    have hM (x : ℝ) {r : ℝ} (hr : 0 < r) : f x - M f x r = r ^ 2 := by
      rw [show M f x r = f x + (-3) * r ^ 2 / 3 from average_quadratic 0 3 (-3) x hr]; ring
    have hi := H f (by dsimp [f]; fun_prop) (by norm_num [f]) (by norm_num [f])
      (fun x _ δ hδ ↦ ⟨δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, by
        rw [hM x (half_pos hδ), abs_of_nonneg (sq_nonneg _)]⟩) (1 / 2) (by constructor <;> norm_num)
    norm_num [f] at hi; linarith
  · intro hC f hf h₀ h₁ hM x hx
    have h := abs_sub_chord_le_of_average_error (m := 0) (d := 0) (k := 1) zero_lt_one hf
      (by simpa using h₀) (by simpa using h₁) (fun y hy δ hδ ↦ by simpa using hM y hy δ hδ) hx
    simp only [zero_mul, add_zero, sub_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx.1)
      (sub_nonneg.mpr hx.2))

end MathlibExt.CenteredMeans
