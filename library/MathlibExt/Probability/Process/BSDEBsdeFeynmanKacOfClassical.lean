/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BSDE
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Probability.ItoFormula
import MathlibExt.Probability.SDE.LipschitzIntegrands
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The nonlinear Feynman–Kac formula for BSDEs: the classical case

Let `X` solve a one-dimensional SDE with Lipschitz coefficients `b` and `σ`, and let `u` be a `C²`
function of time and space, with bounded space derivative and linear growth, that solves the
quasilinear parabolic equation `∂ₜu + b ∂ₓu + ½ σ² ∂ₓ²u + f(x, u, σ ∂ₓu) = 0` on `[0, T] × ℝ` with
`u(T, ·) = φ`, for a Lipschitz `f`. Then every solution `(Y, Z)` of the backward equation with
generator `f(X_t, y, z)` and terminal value `φ(X_T)` satisfies `Y_t = u(t, X_t)` almost surely for
each `t ∈ [0, T]`.

## Main results

* `MathlibExt.Probability.BSDEWanted.bsde_feynmanKac_of_classical`: the formula above.

## Implementation notes

The proof has two parts.

* Itô's formula for `u(t, X_t)`. Along uniform partitions of `[0, t]` the space-time second-order
  Taylor expansion of `u` is summed. The left-point sums against the stochastic integral converge
  in `L²` by the Itô isometry, and the compensated squares of the Brownian increments, weighted by
  clamped left-point values of `σ(X)`, converge to `0` in `L²` by orthogonality. A common
  subsequence converges almost surely, and the remaining limits are taken path by path.
* Uniqueness. By the equation for `u`, the pair `(u(t, X_t), ∂ₓu(t, X_t) σ(X_t))` solves the same
  backward equation. The difference of the two solutions satisfies a backward equation with zero
  terminal value and a drift bounded by a multiple of the difference, so by the Itô isometry and the
  Cauchy–Schwarz inequality its first component vanishes almost surely at each time on short
  intervals, and then for every `t ≤ T` by finitely many steps.

Source: S. Peng, *Backward stochastic differential equation, nonlinear expectation and their
applications*, Proceedings of the International Congress of Mathematicians 2010, Vol. I,
pp. 393–432, Hindustan Book Agency, 2010 (not read; unverified); E. Pardoux and S. Peng (1992)
(not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.BSDE
open Filter Topology Set
open scoped NNReal ENNReal

namespace MathlibExt.Probability.BSDEWanted

/-! ### Deterministic expansions along uniform partitions -/

private lemma grid_mem {t : ℝ} (ht : 0 ≤ t) {n k : ℕ} (hk : k ≤ n) :
    t * k / n ∈ Icc (0 : ℝ) t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using ht
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  exact ⟨by positivity, by rw [div_le_iff₀ hn']; gcongr⟩

private lemma grid_le {t : ℝ} (ht : 0 ≤ t) (n k : ℕ) : t * k / n ≤ t * (k + 1) / n := by
  gcongr
  linarith

private lemma cell_subset {t : ℝ} (ht : 0 ≤ t) {n k : ℕ} (hk : k < n) :
    Icc (t * k / n) (t * (k + 1) / n) ⊆ Icc (0 : ℝ) t := by
  have h1 := (grid_mem ht hk.le).1
  have h2 := (grid_mem ht (Nat.succ_le_of_lt hk)).2
  push_cast at h2
  exact Icc_subset_Icc h1 h2

private lemma eventually_cell_osc {φ : ℝ → ℝ} (hφ : Continuous φ) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ k < n, ∀ s ∈ Icc (t * k / n) (t * (k + 1) / n),
      |φ s - φ (t * k / n)| < ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hφ.continuousOn (s := Icc 0 t))) ε hε
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat t).eventually (gt_mem_nhds hδ)]
    with n hn k hk s hs
  have hle : s - t * k / n ≤ t / n := by
    have h := hs.2
    have : t * (k + 1) / n = t * k / n + t / n := by ring
    linarith
  refine hmod s (cell_subset ht hk hs) _ (cell_subset ht hk ⟨le_rfl, grid_le ht n k⟩) ?_
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
  exact hle.trans_lt hn

private lemma quadratic_taylor {f f' f'' : ℝ → ℝ} (h1 : ∀ z, HasDerivAt f (f' z) z)
    (h2 : ∀ z, HasDerivAt f' (f'' z) z) {a b ε : ℝ}
    (hε : ∀ z ∈ uIcc a b, |f'' z - f'' a| ≤ ε) :
    |f b - f a - f' a * (b - a) - f'' a / 2 * (b - a) ^ 2| ≤ ε * (b - a) ^ 2 := by
  have hstep : ∀ z ∈ uIcc a b, |f' z - f' a - f'' a * (z - a)| ≤ ε * |b - a| := by
    intro z hz
    have h := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z ↦ f' z - f'' a * z) (f' := fun z ↦ f'' z - f'' a) (C := ε)
      (fun y _ ↦ by
        simpa using ((h2 y).fun_sub ((hasDerivAt_id' y).const_mul (f'' a))).hasDerivWithinAt)
      (fun y hy ↦ hε y hy) left_mem_uIcc hz
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε a left_mem_uIcc)
    calc |f' z - f' a - f'' a * (z - a)|
        = ‖(f' z - f'' a * z) - (f' a - f'' a * a)‖ := by rw [Real.norm_eq_abs]; congr 1; ring
      _ ≤ ε * ‖z - a‖ := h
      _ ≤ ε * |b - a| := by
        gcongr
        exact abs_sub_left_of_mem_uIcc hz
  have h := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z ↦ f z - f' a * z - f'' a / 2 * (z - a) ^ 2)
    (f' := fun z ↦ f' z - f' a - f'' a * (z - a)) (C := ε * |b - a|)
    (fun y _ ↦ by
      have hd := (((h1 y).sub ((hasDerivAt_id y).const_mul (f' a))).sub
        ((((hasDerivAt_id y).sub_const a).pow 2).const_mul (f'' a / 2)))
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      simp
      ring)
    hstep left_mem_uIcc right_mem_uIcc
  calc |f b - f a - f' a * (b - a) - f'' a / 2 * (b - a) ^ 2|
      = ‖(f b - f' a * b - f'' a / 2 * (b - a) ^ 2) -
          (f a - f' a * a - f'' a / 2 * (a - a) ^ 2)‖ := by
        rw [Real.norm_eq_abs]; congr 1; ring
    _ ≤ ε * |b - a| * ‖b - a‖ := h
    _ = ε * (b - a) ^ 2 := by rw [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs]

/-- Space-time second-order expansion along a continuous path, uniform over the cells. -/
private lemma eventually_taylor {u ut ux uxx : ℝ → ℝ → ℝ}
    (hut : ∀ s y, HasDerivAt (fun r ↦ u r y) (ut s y) s)
    (hux : ∀ s y, HasDerivAt (u s) (ux s y) y)
    (huxx : ∀ s y, HasDerivAt (ux s) (uxx s y) y)
    (cut : Continuous fun p : ℝ × ℝ ↦ ut p.1 p.2) (cuxx : Continuous fun p : ℝ × ℝ ↦ uxx p.1 p.2)
    {t : ℝ} (ht : 0 ≤ t) {w : ℝ → ℝ} (hw : Continuous w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k < n,
      |u (t * (k + 1) / n) (w (t * (k + 1) / n)) - u (t * k / n) (w (t * k / n)) -
        ut (t * k / n) (w (t * k / n)) * (t / n) -
        ux (t * k / n) (w (t * k / n)) * (w (t * (k + 1) / n) - w (t * k / n)) -
        uxx (t * k / n) (w (t * k / n)) / 2 * (w (t * (k + 1) / n) - w (t * k / n)) ^ 2| ≤
      ε * (t / n) + ε * (w (t * (k + 1) / n) - w (t * k / n)) ^ 2 := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.continuousOn (s := Icc 0 t))
  have hK : IsCompact (Icc (0 : ℝ) t ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hmt⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous cut.continuousOn) ε hε
  obtain ⟨η, hη, hmx⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous cuxx.continuousOn) ε hε
  have hwK : ∀ s ∈ Icc (0 : ℝ) t, w s ∈ Icc (-R) R := fun s hs ↦ abs_le.mp (hR s hs)
  filter_upwards [eventually_cell_osc hw ht hδ, eventually_cell_osc hw ht hη,
    (tendsto_const_div_atTop_nhds_zero_nat t).eventually (gt_mem_nhds hδ)] with n hn1 hn2 hn3 k hk
  set p := t * k / n with hp
  set q := t * (k + 1) / n with hq
  have hpq : p ≤ q := grid_le ht n k
  have hqp : q - p = t / n := by rw [hp, hq]; ring
  have hsub := cell_subset ht hk
  have hpm : p ∈ Icc (0 : ℝ) t := hsub ⟨le_rfl, hpq⟩
  have hqm : q ∈ Icc (0 : ℝ) t := hsub ⟨hpq, le_rfl⟩
  have hspace := quadratic_taylor (hux p) (huxx p) (a := w p) (b := w q) (ε := ε) (fun z hz ↦ by
    have hzK : z ∈ Icc (-R) R := by
      have := uIcc_subset_Icc (hwK p hpm) (hwK q hqm) hz
      exact this
    refine (hmx (p, z) ⟨hpm, hzK⟩ (p, w p) ⟨hpm, hwK p hpm⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    refine ⟨hη, ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub_left_of_mem_uIcc hz).trans_lt (hn2 k hk q ⟨hpq, le_rfl⟩))
  have htime : |u q (w q) - u p (w q) - ut p (w p) * (t / n)| ≤ ε * (t / n) := by
    have h := (convex_Icc p q).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ u r (w q) - ut p (w p) * r) (f' := fun r ↦ ut r (w q) - ut p (w p)) (C := ε)
      (fun r _ ↦ by
        simpa using ((hut r (w q)).fun_sub
          ((hasDerivAt_id' r).const_mul (ut p (w p)))).hasDerivWithinAt)
      (fun r hr ↦ by
        refine (hmt (r, w q) ⟨hsub hr, hwK q hqm⟩ (p, w p) ⟨hpm, hwK p hpm⟩ ?_).le
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
          linarith [hr.2]
        · exact hn1 k hk q ⟨hpq, le_rfl⟩)
      (left_mem_Icc.2 hpq) (right_mem_Icc.2 hpq)
    calc |u q (w q) - u p (w q) - ut p (w p) * (t / n)|
        = ‖(u q (w q) - ut p (w p) * q) - (u p (w q) - ut p (w p) * p)‖ := by
          rw [Real.norm_eq_abs, ← hqp]; congr 1; ring
      _ ≤ ε * ‖q - p‖ := h
      _ = ε * (t / n) := by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), hqp]
  calc _ = |(u q (w q) - u p (w q) - ut p (w p) * (t / n)) +
        (u p (w q) - u p (w p) - ux p (w p) * (w q - w p) -
          uxx p (w p) / 2 * (w q - w p) ^ 2)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add htime hspace)

private lemma sum_cells {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.range n, ∫ s in (t * k / n)..(t * (k + 1) / n), b s = ∫ s in (0 : ℝ)..t, b s := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := b)
    (a := fun k : ℕ ↦ t * k / n) (n := n) (fun k _ ↦ hb.intervalIntegrable _ _)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa [hn'] using h

/-- Left-point Riemann–Stieltjes sums against `b s ds`. -/
private lemma tendsto_weighted_cells {φ b : ℝ → ℝ} (hφ : Continuous φ) (hb : Continuous b)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
      φ (t * k / n) * ∫ s in (t * k / n)..(t * (k + 1) / n), b s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, φ s * b s)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb.continuousOn (s := Icc 0 t))
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 ⟨le_rfl, ht⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (R * t + 1) := by positivity
  filter_upwards [eventually_cell_osc hφ ht hη, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hkey : ∀ k ∈ Finset.range n, |φ (t * k / n) * (∫ s in (t * k / n)..(t * (k + 1) / n), b s) -
      ∫ s in (t * k / n)..(t * (k + 1) / n), φ s * b s| ≤ ε / (R * t + 1) * R * (t / n) := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    have i1 : IntervalIntegrable (fun s ↦ φ (t * k / n) * b s) volume (t * k / n)
        (t * (k + 1) / n) := (continuous_const.mul hb).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s ↦ φ s * b s) volume (t * k / n) (t * (k + 1) / n) :=
      (hφ.mul hb).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t * k / n)
      (b := t * (k + 1) / n) (C := ε / (R * t + 1) * R)
      (f := fun s ↦ φ (t * k / n) * b s - φ s * b s) (fun s hs ↦ by
        rw [uIoc_of_le (grid_le ht n k)] at hs
        have hs' := Ioc_subset_Icc_self hs
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul (hn k hk s hs').le (hR s (cell_subset ht hk hs')) (norm_nonneg _) hη.le)
    refine h.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith [grid_le ht n k])]
    ring
  rw [Real.dist_eq, ← sum_cells (b := fun s ↦ φ s * b s) (hφ.mul hb) t hn0,
    ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range n, ε / (R * t + 1) * R * (t / n) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hkey)
    _ = ε * (R * t / (R * t + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
    _ < ε * 1 := by
        gcongr
        rw [div_lt_one (by positivity)]
        linarith
    _ = ε := mul_one ε

private lemma tendsto_cells_sq {b : ℝ → ℝ} (hb : Continuous b) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
      (∫ s in (t * k / n)..(t * (k + 1) / n), b s) ^ 2) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb.continuousOn (s := Icc 0 t))
  have hlim : Tendsto (fun n : ℕ ↦ (R * t) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    hlim
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  calc _ ≤ ∑ k ∈ Finset.range n, (R * (t / n)) ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk := Finset.mem_range.mp hk
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t * k / n)
          (b := t * (k + 1) / n) (C := R) (f := b) (fun s hs ↦ by
            rw [uIoc_of_le (grid_le ht n k)] at hs
            exact hR s (cell_subset ht hk (Ioc_subset_Icc_self hs)))
        rw [abs_of_nonneg (by linarith [grid_le ht n k]),
          show t * (k + 1) / n - t * k / n = t / n by ring] at h
        exact sq_le_sq' (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2
    _ = (R * t) ^ 2 / n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- Weighted quadratic sums of a path whose increments are `c d + ρ + ∫ b`. -/
private lemma tendsto_weighted_sq {t : ℝ} (ht : 0 ≤ t) {w h b g : ℝ → ℝ} (hh : Continuous h)
    (hb : Continuous b) (hg : Continuous g) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {c d ρ : ℕ → ℕ → ℝ}
    (hw : ∀ j, ∀ k < n j, w (t * (k + 1) / n j) - w (t * k / n j) =
      c j k * d j k + ρ j k + ∫ s in (t * k / n j)..(t * (k + 1) / n j), b s)
    (hc : ∀ᶠ j in atTop, ∀ k < n j, c j k = h (t * k / n j))
    (h1 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j), ρ j k ^ 2) atTop (𝓝 0))
    (h4 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j), c j k ^ 2 * (d j k ^ 2 - t / n j)) atTop
      (𝓝 0))
    (h5 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j),
      g (t * k / n j) * (c j k ^ 2 * (d j k ^ 2 - t / n j))) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j),
      g (t * k / n j) * (w (t * (k + 1) / n j) - w (t * k / n j)) ^ 2) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, g s * h s ^ 2)) := by
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 t))
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨le_rfl, ht⟩)
  -- the main quadratic sums
  have hmain : ∀ φ : ℝ → ℝ, Continuous φ → Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j),
      φ (t * k / n j) * (c j k ^ 2 * (d j k ^ 2 - t / n j))) atTop (𝓝 0) →
      Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j), φ (t * k / n j) * (c j k * d j k) ^ 2) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, φ s * h s ^ 2)) := by
    intro φ hφ hφ5
    have hR := ((tendsto_sum_riemann_uniform (hφ.mul (hh.pow 2)) ht).comp hn).add hφ5
    rw [add_zero] at hR
    refine hR.congr' ?_
    filter_upwards [hc] with j hj
    simp only [Function.comp_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [← hj k (Finset.mem_range.mp hk)]
    ring
  have hS := hmain (fun _ ↦ 1) continuous_const (by simpa using h4)
  simp only [one_mul] at hS
  -- the small part of the increments
  set r : ℕ → ℕ → ℝ := fun j k ↦ ρ j k + ∫ s in (t * k / n j)..(t * (k + 1) / n j), b s with hr
  have hr0 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j), r j k ^ 2) atTop (𝓝 0) := by
    have h := (h1.const_mul 2).add (((tendsto_cells_sq hb ht).comp hn).const_mul 2)
    rw [mul_zero, add_zero] at h
    refine squeeze_zero (fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (fun j ↦ ?_) h
    simp only [Function.comp_apply]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [hr]
    nlinarith [sq_nonneg (ρ j k - ∫ s in (t * k / n j)..(t * (k + 1) / n j), b s)]
  have herr : Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j),
      g (t * k / n j) * (r j k * (2 * (c j k * d j k) + r j k))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun j ↦ G * (2 * (√(∑ k ∈ Finset.range (n j), r j k ^ 2) *
        √(∑ k ∈ Finset.range (n j), (c j k * d j k) ^ 2)) +
          ∑ k ∈ Finset.range (n j), r j k ^ 2)) atTop (𝓝 0) := by
      have := (((hr0.sqrt.mul hS.sqrt).const_mul 2).add hr0).const_mul G
      simpa using this
    refine squeeze_zero_norm (fun j ↦ ?_) hlim
    calc ‖∑ k ∈ Finset.range (n j), g (t * k / n j) * (r j k * (2 * (c j k * d j k) + r j k))‖
        ≤ ∑ k ∈ Finset.range (n j), G * (2 * (|r j k| * |c j k * d j k|) + r j k ^ 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [norm_mul]
          refine mul_le_mul (hG _ (grid_mem ht (Finset.mem_range.mp hk).le)) ?_ (norm_nonneg _) hG0
          rw [Real.norm_eq_abs, mul_add]
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_two, ← sq, abs_sq]
          ring
      _ ≤ _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (n j)) (fun k ↦ |r j k|)
            (fun k ↦ |c j k * d j k|)
          simp only [sq_abs] at hCS
          gcongr
  have h := (hmain g hg h5).add herr
  rw [add_zero] at h
  refine h.congr fun j ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hw j k (Finset.mem_range.mp hk)]
  simp only [hr]
  ring

/-- The pathwise limit in Itô's formula. -/
private lemma path_ito {u ut ux uxx : ℝ → ℝ → ℝ}
    (hut : ∀ s y, HasDerivAt (fun r ↦ u r y) (ut s y) s)
    (hux : ∀ s y, HasDerivAt (u s) (ux s y) y)
    (huxx : ∀ s y, HasDerivAt (ux s) (uxx s y) y)
    (cut : Continuous fun p : ℝ × ℝ ↦ ut p.1 p.2) (cux : Continuous fun p : ℝ × ℝ ↦ ux p.1 p.2)
    (cuxx : Continuous fun p : ℝ × ℝ ↦ uxx p.1 p.2)
    {t : ℝ} (ht : 0 ≤ t) {w h b : ℝ → ℝ} (cw : Continuous w) (hh : Continuous h)
    (hb : Continuous b) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {c d ρ : ℕ → ℕ → ℝ} {J : ℝ}
    (hw : ∀ j, ∀ k < n j, w (t * (k + 1) / n j) - w (t * k / n j) =
      c j k * d j k + ρ j k + ∫ s in (t * k / n j)..(t * (k + 1) / n j), b s)
    (hc : ∀ᶠ j in atTop, ∀ k < n j, c j k = h (t * k / n j))
    (h1 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j), ρ j k ^ 2) atTop (𝓝 0))
    (h2 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j),
      ux (t * k / n j) (w (t * k / n j)) * ρ j k) atTop (𝓝 0))
    (h3 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j),
      ux (t * k / n j) (w (t * k / n j)) * (c j k * d j k)) atTop (𝓝 J))
    (h4 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j), c j k ^ 2 * (d j k ^ 2 - t / n j)) atTop
      (𝓝 0))
    (h5 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j),
      uxx (t * k / n j) (w (t * k / n j)) * (c j k ^ 2 * (d j k ^ 2 - t / n j))) atTop (𝓝 0)) :
    u t (w t) - u 0 (w 0) = J + ∫ s in (0 : ℝ)..t,
      (ut s (w s) + b s * ux s (w s) + h s ^ 2 / 2 * uxx s (w s)) := by
  have cgt : Continuous fun s ↦ ut s (w s) := cut.comp (continuous_id.prodMk cw)
  have cgx : Continuous fun s ↦ ux s (w s) := cux.comp (continuous_id.prodMk cw)
  have cgxx : Continuous fun s ↦ uxx s (w s) := cuxx.comp (continuous_id.prodMk cw)
  have hQ := tendsto_weighted_sq ht hh hb continuous_const hn hw hc h1 h4 (g := fun _ ↦ 1)
    (by simpa using h4)
  have hQxx := tendsto_weighted_sq ht hh hb cgxx hn hw hc h1 h4 h5
  have hS1 := (tendsto_sum_riemann_uniform cgt ht).comp hn
  have hS2 := (tendsto_weighted_cells cgx hb ht).comp hn
  -- the Taylor remainders vanish
  set rem : ℕ → ℕ → ℝ := fun j k ↦
    u (t * (k + 1) / n j) (w (t * (k + 1) / n j)) - u (t * k / n j) (w (t * k / n j)) -
        ut (t * k / n j) (w (t * k / n j)) * (t / n j) -
        ux (t * k / n j) (w (t * k / n j)) * (w (t * (k + 1) / n j) - w (t * k / n j)) -
        uxx (t * k / n j) (w (t * k / n j)) / 2 *
          (w (t * (k + 1) / n j) - w (t * k / n j)) ^ 2 with hrem
  have hrem0 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j), rem j k) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    simp only [one_mul] at hQ
    set q := ∫ s in (0 : ℝ)..t, h s ^ 2
    have hq0 : 0 ≤ q := intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    have hη : 0 < ε / (t + q + 2) := by positivity
    filter_upwards [hn.eventually (eventually_taylor hut hux huxx cut cuxx ht cw hη),
      hQ.eventually (gt_mem_nhds (lt_add_one q)), hn.eventually (eventually_gt_atTop 0)]
      with j hj hqj hj0
    have hj' : (0 : ℝ) < n j := by exact_mod_cast hj0
    rw [Real.dist_eq, sub_zero]
    calc _ ≤ ∑ k ∈ Finset.range (n j), (ε / (t + q + 2) * (t / n j) + ε / (t + q + 2) *
          (w (t * (k + 1) / n j) - w (t * k / n j)) ^ 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k hk ↦ hj k (Finset.mem_range.mp hk))
      _ = ε / (t + q + 2) * (t + ∑ k ∈ Finset.range (n j),
          (w (t * (k + 1) / n j) - w (t * k / n j)) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add,
            ← Finset.mul_sum]
          congr 1
          field_simp
      _ < ε / (t + q + 2) * (t + q + 2) := mul_lt_mul_of_pos_left (by linarith) hη
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have htot := ((((hS1.add h3).add h2).add hS2).add (hQxx.div_const 2)).add hrem0
  have hconst : Tendsto (fun _ : ℕ ↦ u t (w t) - u 0 (w 0)) atTop
      (𝓝 (u t (w t) - u 0 (w 0))) := tendsto_const_nhds
  have heq := tendsto_nhds_unique (hconst.congr' ?_) htot
  · rw [heq]
    have i1 : IntervalIntegrable (fun s ↦ ut s (w s)) volume 0 t := cgt.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s ↦ b s * ux s (w s)) volume 0 t :=
      (hb.mul cgx).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun s ↦ h s ^ 2 / 2 * uxx s (w s)) volume 0 t :=
      (((hh.pow 2).div_const 2).mul cgxx).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      ← intervalIntegral.integral_div]
    have e2 : (∫ s in (0 : ℝ)..t, ux s (w s) * b s) = ∫ s in (0 : ℝ)..t, b s * ux s (w s) := by
      congr 1; ext s; ring
    have e3 : (∫ s in (0 : ℝ)..t, uxx s (w s) * h s ^ 2 / 2) =
        ∫ s in (0 : ℝ)..t, h s ^ 2 / 2 * uxx s (w s) := by
      congr 1; ext s; ring
    rw [e2, e3]
    ring
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj0
    have hj' : (n j : ℝ) ≠ 0 := by exact_mod_cast hj0.ne'
    have htel := Finset.sum_range_sub (fun k : ℕ ↦ u (t * k / n j) (w (t * k / n j))) (n j)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_div,
      mul_div_cancel_right₀ t hj'] at htel
    rw [← htel]
    simp only [Function.comp_apply]
    rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [hrem]
    rw [hw j k (Finset.mem_range.mp hk)]
    ring

/-- The partial derivatives of a `C²` function of time and space. -/
private lemma partials {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ u p.1 p.2) :
    (∀ s y, HasDerivAt (fun r ↦ u r y) (deriv (fun r ↦ u r y) s) s) ∧
    (∀ s y, HasDerivAt (u s) (deriv (u s) y) y) ∧
    (∀ s y, HasDerivAt (deriv (u s)) (deriv (deriv (u s)) y) y) ∧
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun r ↦ u r p.2) p.1) ∧
    Continuous (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) := by
  have hdiff : Differentiable ℝ fun p : ℝ × ℝ ↦ u p.1 p.2 := hu.differentiable (by norm_num)
  have hslice : ∀ (v : ℝ × ℝ → ℝ), Differentiable ℝ v → ∀ s y,
      HasDerivAt (fun z ↦ v (s, z)) (fderiv ℝ v (s, y) (0, 1)) y := fun v hv s y ↦
    (hv (s, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y s).prodMk (hasDerivAt_id y))
  have htslice : ∀ (v : ℝ × ℝ → ℝ), Differentiable ℝ v → ∀ s y,
      HasDerivAt (fun r ↦ v (r, y)) (fderiv ℝ v (s, y) (1, 0)) s := fun v hv s y ↦
    (hv (s, y)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
  have htime : ∀ s y, HasDerivAt (fun r ↦ u r y)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) (s, y) (1, 0)) s := htslice _ hdiff
  have hx : ∀ s y, deriv (u s) y = fderiv ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) (s, y) (0, 1) :=
    fun s y ↦ (hslice _ hdiff s y).deriv
  have hD : ContDiff ℝ 1 (fderiv ℝ fun p : ℝ × ℝ ↦ u p.1 p.2) :=
    hu.fderiv_right (by norm_num)
  have hux : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ deriv (u p.1) p.2 := by
    have : (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) =
        fun p ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) p (0, 1) := by
      ext p
      exact hx p.1 p.2
    rw [this]
    exact hD.clm_apply contDiff_const
  have huxd := hux.differentiable (by norm_num)
  have hxx : ∀ s y, HasDerivAt (deriv (u s))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (s, y) (0, 1)) y := hslice _ huxd
  refine ⟨fun s y ↦ (htime s y).differentiableAt.hasDerivAt,
    fun s y ↦ (hslice _ hdiff s y).differentiableAt.hasDerivAt,
    fun s y ↦ (hxx s y).differentiableAt.hasDerivAt, ?_, hux.continuous, ?_⟩
  · have : (fun p : ℝ × ℝ ↦ deriv (fun r ↦ u r p.2) p.1) =
        fun p ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) p (1, 0) := by
      ext p
      exact (htime p.1 p.2).deriv
    rw [this]
    exact (hD.clm_apply contDiff_const).continuous
  · have : (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) =
        fun p ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) p (0, 1) := by
      ext p
      exact (hxx p.1 p.2).deriv
    rw [this]
    exact ((hux.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous

section Auxiliary

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

/-! ### The augmented filtration -/

private lemma augmented_adapted (hF : IsAugmentedBrownianFiltration P F B) : Adapted F B := by
  intro t
  rw [hF t]
  exact Measurable.of_comap_le ((le_iSup₂ (f := fun s (_ : s ≤ t) ↦
    MeasurableSpace.comap (B s) inferInstance) t le_rfl).trans le_sup_left)

private lemma augmented_indep (hB : IsPreBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P := by
  have hBm : ∀ r, Measurable (B r) := fun r ↦ (augmented_adapted hF r).mono (F.le r) le_rfl
  have hnat := hB.indep_natural hBm s t hst
  have hle : F s ≤ eventuallyMeasurableSpace
      (Filtration.natural B (fun r ↦ (hBm r).stronglyMeasurable) s) (ae P) := by
    rw [hF s]
    refine sup_le (le_trans ?_ le_eventuallyMeasurableSpace)
      (MeasurableSpace.generateFrom_le fun N hN ↦ ⟨∅, @MeasurableSet.empty Ω
        (Filtration.natural B (fun r ↦ (hBm r).stronglyMeasurable) s), ae_eq_empty.2 hN.2⟩)
    exact iSup₂_le fun r hr ↦ le_iSup₂_of_le (f := fun j (_ : j ≤ s) ↦
      MeasurableSpace.comap (B j) inferInstance) r hr le_rfl
  rw [Indep_iff] at hnat ⊢
  intro A C hA hC
  obtain ⟨C', hC', hCC'⟩ := hle C hC
  rw [measure_congr (ae_eq_set_inter (.refl _ A) hCC'), measure_congr hCC']
  exact hnat A C' hA hC'

/-! ### Orthogonal increments -/

private lemma integral_mul_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ) [IsFiniteMeasure P]
    {S f : Ω → ℝ} (hS : StronglyMeasurable[m] S) (hS2 : MemLp S 2 P) (hf : MemLp f 2 P)
    (h0 : P[f | m] =ᵐ[P] 0) : ∫ ω, S ω * f ω ∂P = 0 := by
  have hi : Integrable (S * f) P := hS2.integrable_mul hf
  have h := condExp_mul_of_stronglyMeasurable_left hS hi (hf.integrable one_le_two)
  have hz : P[S * f | m] =ᵐ[P] 0 := by
    filter_upwards [h, h0] with ω h1 h2
    simp [h1, h2]
  calc ∫ ω, S ω * f ω ∂P = ∫ ω, (P[S * f | m]) ω ∂P := (integral_condExp hm).symm
    _ = 0 := by rw [integral_congr_ae hz]; simp

private lemma integral_sum_sq [IsFiniteMeasure P] {G : ℕ → MeasurableSpace Ω}
    (hG : ∀ k, G k ≤ mΩ) (hGm : Monotone G) {f : ℕ → Ω → ℝ} (hf : ∀ k, MemLp (f k) 2 P)
    (hm : ∀ k, StronglyMeasurable[G (k + 1)] (f k)) (h0 : ∀ k, P[f k | G k] =ᵐ[P] 0) (m : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range m, f k ω) ^ 2 ∂P = ∑ k ∈ Finset.range m, ∫ ω, f k ω ^ 2 ∂P := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hSL : MemLp (fun ω ↦ ∑ k ∈ Finset.range m, f k ω) 2 P :=
      memLp_finsetSum _ fun k _ ↦ hf k
    have hSm : StronglyMeasurable[G m] (fun ω ↦ ∑ k ∈ Finset.range m, f k ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
        (hm k).mono (hGm (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    have hcross := integral_mul_eq_zero (hG m) hSm hSL (hf m) (h0 m)
    have hint : Integrable (fun ω ↦ (∑ k ∈ Finset.range m, f k ω) * f m ω) P :=
      hSL.integrable_mul (hf m)
    calc ∫ ω, (∑ k ∈ Finset.range (m + 1), f k ω) ^ 2 ∂P
        = ∫ ω, (((∑ k ∈ Finset.range m, f k ω) ^ 2 +
            2 * ((∑ k ∈ Finset.range m, f k ω) * f m ω)) + f m ω ^ 2) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          simp only [Finset.sum_range_succ]
          ring
      _ = _ := by
          have i1 : Integrable (fun ω ↦ (∑ k ∈ Finset.range m, f k ω) ^ 2 +
              2 * ((∑ k ∈ Finset.range m, f k ω) * f m ω)) P :=
            hSL.integrable_sq.add (hint.const_mul 2)
          rw [integral_add i1 (hf m).integrable_sq,
            integral_add hSL.integrable_sq (hint.const_mul 2), integral_const_mul, hcross, ih,
            Finset.sum_range_succ]
          ring

private lemma integral_transform_sq_le [IsFiniteMeasure P] {G : ℕ → MeasurableSpace Ω}
    (hG : ∀ k, G k ≤ mΩ) (hGm : Monotone G) {f a : ℕ → Ω → ℝ} (hf : ∀ k, MemLp (f k) 2 P)
    (hm : ∀ k, StronglyMeasurable[G (k + 1)] (f k)) (h0 : ∀ k, P[f k | G k] =ᵐ[P] 0) {C : ℝ}
    (ha : ∀ k, StronglyMeasurable[G k] (a k)) (haC : ∀ k ω, |a k ω| ≤ C) (m : ℕ) :
    MemLp (fun ω ↦ ∑ k ∈ Finset.range m, a k ω * f k ω) 2 P ∧
    ∫ ω, (∑ k ∈ Finset.range m, a k ω * f k ω) ^ 2 ∂P ≤
      C ^ 2 * ∑ k ∈ Finset.range m, ∫ ω, f k ω ^ 2 ∂P := by
  have hL : ∀ k, MemLp (fun ω ↦ a k ω * f k ω) 2 P := fun k ↦ by
    refine (hf k).of_le_mul (c := C)
      (((ha k).mono (hG k)).aestronglyMeasurable.mul (hf k).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (haC k ω) (norm_nonneg _)
  refine ⟨memLp_finsetSum _ fun k _ ↦ hL k, ?_⟩
  rw [integral_sum_sq hG hGm hL
    (fun k ↦ ((ha k).mono (hGm (Nat.le_succ k))).mul (hm k)) (fun k ↦ ?_) m, Finset.mul_sum]
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono (hL k).integrable_sq ((hf k).integrable_sq.const_mul _) fun ω ↦ ?_
    simp only
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (haC k ω) 2
  · have h := condExp_mul_of_stronglyMeasurable_left (ha k)
      ((hL k).integrable one_le_two) ((hf k).integrable one_le_two)
    filter_upwards [h, h0 k] with ω h1 h2
    exact h1.trans (by simp [h2])

/-! ### The grid -/

private lemma grid_mono (t : ℝ≥0) (n : ℕ) : Monotone fun k : ℕ ↦ t * k / n := by
  intro i j hij
  simp only
  gcongr

private lemma grid_last (t : ℝ≥0) {n : ℕ} (hn : 0 < n) : t * n / n = t := by
  have : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private lemma mem_cell {f : ℕ → ℝ≥0} {u : ℝ≥0} (n : ℕ) (hu : u ∈ Ioc (f 0) (f n)) :
    ∃ k < n, u ∈ Ioc (f k) (f (k + 1)) := by
  induction n with
  | zero => exact absurd hu (by simp)
  | succ n ih =>
    rcases le_or_gt u (f n) with h | h
    · obtain ⟨k, hk, hk'⟩ := ih ⟨hu.1, h⟩
      exact ⟨k, hk.trans (Nat.lt_succ_self n), hk'⟩
    · exact ⟨n, Nat.lt_succ_self n, h, hu.2⟩

/-- The compensated squared Brownian increment `(B v - B r)^2 - (v - r)` over a cell. -/
private lemma sq_increment_stats (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) {r v : ℝ≥0} (hrv : r ≤ v) :
    MemLp (fun ω ↦ (B v ω - B r ω) ^ 2 - ((v : ℝ) - r)) 2 P ∧
    P[fun ω ↦ (B v ω - B r ω) ^ 2 - ((v : ℝ) - r) | F r] =ᵐ[P] 0 ∧
    ∫ ω, ((B v ω - B r ω) ^ 2 - ((v : ℝ) - r)) ^ 2 ∂P ≤ 8 * ((v : ℝ) - r) ^ 2 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hBm : ∀ u, Measurable (B u) := fun u ↦ (hBF u).mono (F.le u) le_rfl
  have hlaw := hB.hasLaw_sub v r
  have hd : ((nndist v r : ℝ≥0) : ℝ) = (v : ℝ) - r := by
    rw [coe_nndist, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hrv))]
  have hdm : Measurable fun ω ↦ B v ω - B r ω := (hBm v).sub (hBm r)
  have h4g : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 (nndist v r)) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := nndist v r) 4).integrable_norm_pow
      (by norm_num)
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [id, Real.norm_eq_abs]
    exact (by decide : Even 4).pow_abs x
  have hmap : P.map (fun ω ↦ B v ω - B r ω) = gaussianReal 0 (nndist v r) := hlaw.map_eq
  have h4 : Integrable (fun ω ↦ (B v ω - B r ω) ^ 4) P := by
    rw [← hmap] at h4g
    exact h4g.comp_measurable hdm
  have h4v : ∫ ω, (B v ω - B r ω) ^ 4 ∂P = 3 * ((v : ℝ) - r) ^ 2 := by
    rw [← hd, ← integral_pow_four_gaussianReal, ← hmap,
      integral_map hdm.aemeasurable (by fun_prop)]
  have hbound : ∀ ω, ((B v ω - B r ω) ^ 2 - ((v : ℝ) - r)) ^ 2 ≤
      2 * (B v ω - B r ω) ^ 4 + 2 * ((v : ℝ) - r) ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg ((B v ω - B r ω) ^ 2 + ((v : ℝ) - r))]
  have hDm : Measurable fun ω ↦ (B v ω - B r ω) ^ 2 - ((v : ℝ) - r) :=
    (hdm.pow_const 2).sub_const _
  have hbi : Integrable (fun ω ↦ 2 * (B v ω - B r ω) ^ 4 + 2 * ((v : ℝ) - r) ^ 2) P :=
    (h4.const_mul 2).add (integrable_const _)
  have hsqi : Integrable (fun ω ↦ ((B v ω - B r ω) ^ 2 - ((v : ℝ) - r)) ^ 2) P :=
    hbi.mono' (hDm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound ω)
  have hL := (memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).2 hsqi
  refine ⟨hL, ?_, ?_⟩
  · have hc : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ B v ω - B r ω) inferInstance]
        fun ω ↦ (B v ω - B r ω) ^ 2 - ((v : ℝ) - r) :=
      (((comap_measurable _).pow_const 2).sub_const _).stronglyMeasurable
    have h := condExp_indep_eq hdm.comap_le (F.le r) hc (hInd r v hrv)
    have hmean : ∫ ω, ((B v ω - B r ω) ^ 2 - ((v : ℝ) - r)) ∂P = 0 := by
      have h2 : Integrable (fun ω ↦ (B v ω - B r ω) ^ 2) P := by
        have := (hL.integrable one_le_two).add (integrable_const ((v : ℝ) - r))
        refine this.congr (Eventually.of_forall fun ω ↦ ?_)
        simp
      rw [integral_sub h2 (integrable_const _), hB.integral_sub_sq hrv]
      simp
    refine h.trans (Eventually.of_forall fun ω ↦ ?_)
    simpa using hmean
  · calc _ ≤ ∫ ω, (2 * (B v ω - B r ω) ^ 4 + 2 * ((v : ℝ) - r) ^ 2) ∂P :=
          integral_mono hsqi hbi hbound
      _ = 8 * ((v : ℝ) - r) ^ 2 := by
          rw [integral_add (h4.const_mul 2) (integrable_const _), integral_const_mul, h4v]
          simp
          ring

private lemma grid_step (t : ℝ≥0) (n k : ℕ) :
    ((t * (k + 1) / n : ℝ≥0) : ℝ) - (t * k / n : ℝ≥0) = t / n := by
  push_cast
  ring

/-- Weighted compensated quadratic variation along the grid. -/
private lemma weighted_qv_le (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (t : ℝ≥0) {n : ℕ} (hn : 0 < n) {a : ℕ → Ω → ℝ}
    (ha : ∀ k : ℕ, Measurable[F (t * k / n)] (a k)) {C : ℝ} (haC : ∀ k ω, |a k ω| ≤ C) :
    MemLp (fun ω ↦ ∑ k ∈ Finset.range n,
      a k ω * ((B (t * (k + 1) / n) ω - B (t * k / n) ω) ^ 2 - t / n)) 2 P ∧
    ∫ ω, (∑ k ∈ Finset.range n,
      a k ω * ((B (t * (k + 1) / n) ω - B (t * k / n) ω) ^ 2 - t / n)) ^ 2 ∂P ≤
      8 * C ^ 2 * t ^ 2 / n := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hle : ∀ k : ℕ, t * k / n ≤ t * (k + 1) / n := fun k ↦ by
    simpa using grid_mono t n (Nat.le_succ k)
  have hst := fun k : ℕ ↦ sq_increment_stats hB hBF hInd (hle k)
  simp only [grid_step] at hst
  obtain ⟨hL, hI⟩ := integral_transform_sq_le (P := P) (G := fun k : ℕ ↦ F (t * k / n))
    (fun k ↦ F.le _) (fun i j hij ↦ F.mono (grid_mono t n hij))
    (f := fun (k : ℕ) ω ↦ (B (t * (k + 1) / n) ω - B (t * k / n) ω) ^ 2 - (t : ℝ) / n)
    (fun k ↦ (hst k).1) (fun k ↦ by
      have h1 : Measurable[F (t * (k + 1 : ℕ) / n)] (B (t * (k + 1) / n)) := by
        simpa using hBF (t * (k + 1 : ℕ) / n)
      have h0 : Measurable[F (t * (k + 1 : ℕ) / n)] (B (t * k / n)) :=
        (hBF _).mono (F.mono (grid_mono t n (Nat.le_succ k))) le_rfl
      exact (((h1.sub h0).pow_const 2).sub_const _).stronglyMeasurable)
    (fun k ↦ (hst k).2.1) (fun k ↦ (ha k).stronglyMeasurable) haC n
  refine ⟨hL, hI.trans ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc _ ≤ C ^ 2 * ∑ k ∈ Finset.range n, 8 * ((t : ℝ) / n) ^ 2 := by
        gcongr with k _
        exact (hst k).2.2
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- The step integrand with value `a k` on the `k`-th cell of the uniform partition. -/
private noncomputable def gridIntegrand (F : Filtration ℝ≥0 mΩ) (t : ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) (ha : ∀ k : ℕ, Measurable[F (t * k / n)] (a k)) (C : ℝ)
    (haC : ∀ k ω, |a k ω| ≤ C) : ElementaryIntegrand F where
  n := n
  time i := t * (i : ℕ) / n
  monotone_time _ _ hij := grid_mono t n hij
  coeff i := a i
  measurable_coeff i := ha i
  bound := C
  abs_coeff_le i := haC i

private lemma gridIntegrand_itoIntegral (t : ℝ≥0) (n : ℕ) {a : ℕ → Ω → ℝ}
    (ha : ∀ k : ℕ, Measurable[F (t * k / n)] (a k)) {C : ℝ} (haC : ∀ k ω, |a k ω| ≤ C)
    (X : ℝ≥0 → Ω → ℝ) {m : ℕ} (hm : m ≤ n) (ω : Ω) :
    (gridIntegrand F t n a ha C haC).itoIntegral X (t * m / n) ω =
      ∑ k ∈ Finset.range m, a k ω * (X (t * (k + 1) / n) ω - X (t * k / n) ω) := by
  have hmono := grid_mono t n
  have h1 : (gridIntegrand F t n a ha C haC).itoIntegral X (t * m / n) ω =
      ∑ k ∈ Finset.range n, a k ω * (X (min (t * (k + 1 : ℕ) / n) (t * m / n)) ω -
        X (min (t * k / n) (t * m / n)) ω) :=
    Fin.sum_univ_eq_sum_range (fun k ↦ a k ω * (X (min (t * (k + 1 : ℕ) / n) (t * m / n)) ω -
        X (min (t * k / n) (t * m / n)) ω)) n
  rw [h1, ← Finset.sum_subset (Finset.range_mono hm)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk := Finset.mem_range.mp hk
    have e1 : min (t * (k + 1 : ℕ) / n) (t * m / n) = t * (k + 1 : ℕ) / n :=
      min_eq_left (hmono (Nat.succ_le_of_lt hk))
    have e2 : min (t * k / n) (t * m / n) = t * k / n := min_eq_left (hmono hk.le)
    rw [e1, e2]
    push_cast
    rfl
  · intro k _ hk
    have hk : m ≤ k := by simpa using hk
    have e1 : min (t * (k + 1 : ℕ) / n) (t * m / n) = t * m / n :=
      min_eq_right (hmono (hk.trans (Nat.le_succ k)))
    have e2 : min (t * k / n) (t * m / n) = t * m / n := min_eq_right (hmono hk)
    rw [e1, e2, sub_self, mul_zero]

private lemma gridIntegrand_toProcess (t : ℝ≥0) {n : ℕ} {a : ℕ → Ω → ℝ}
    (ha : ∀ k : ℕ, Measurable[F (t * k / n)] (a k)) {C : ℝ} (haC : ∀ k ω, |a k ω| ≤ C)
    {k : ℕ} (hk : k < n) {u : ℝ≥0} (hu : u ∈ Ioc (t * k / n) (t * (k + 1 : ℕ) / n)) (ω : Ω) :
    (gridIntegrand F t n a ha C haC).toProcess u ω = a k ω :=
  (gridIntegrand F t n a ha C haC).toProcess_eq_of_mem (i := ⟨k, hk⟩) hu ω

/-! ### Isometry against an elementary integral, and almost sure convergence -/

private lemma lintegral_sub_elementary (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hH : IsItoApproximable P F H t)
    (E : ElementaryIntegrand F) :
    ∫⁻ ω, ‖itoIntegral P F B H t ω - E.itoIntegral B t ω‖ₑ ^ 2 ∂P =
      integrandDist P E.toProcess H t := by
  rw [integrandDist_eq_dist_sq_itoIntegralL2 hB hBF hInd (isItoApproximable_toProcess P E t) hH,
    dist_comm, ENNReal.ofReal_pow dist_nonneg, ← edist_dist, Lp.edist_def]
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (p := 2) two_ne_zero
    (f := (itoIntegralL2 P F B H t : Ω → ℝ) - (itoIntegralL2 P F B E.toProcess t : Ω → ℝ))
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at h
  rw [h]
  refine lintegral_congr_ae ?_
  filter_upwards [itoIntegral_ae_eq P F B H t, itoIntegral_ae_eq P F B E.toProcess t,
    itoIntegral_toProcess_ae_eq hB hBF hInd E t] with ω h1 h2 h3
  rw [h1, ← h3, h2]
  rfl

private lemma lintegral_sq_eq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma ae_tendsto_zero {g : ℕ → Ω → ℝ} (hg0 : ∀ j ω, 0 ≤ g j ω)
    (hgi : ∀ j, Integrable (g j) P) {A : ℝ} (hA : ∀ j, ∫ ω, g j ω ∂P ≤ A * (1 / 2) ^ j) :
    ∀ᵐ ω ∂P, Tendsto (fun j ↦ g j ω) atTop (𝓝 0) := by
  have hm : ∀ j, AEMeasurable (fun ω ↦ ENNReal.ofReal (g j ω)) P := fun j ↦
    (hgi j).aemeasurable.ennreal_ofReal
  have hsum : ∫⁻ ω, ∑' j, ENNReal.ofReal (g j ω) ∂P ≠ ∞ := by
    rw [lintegral_tsum hm]
    have hs : Summable fun j : ℕ ↦ A * (1 / 2 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun j ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi j) (Eventually.of_forall (hg0 j))]
    exact ENNReal.ofReal_le_ofReal (hA j)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hsum] with ω hω
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
  refine h.congr fun j ↦ ?_
  simp [ENNReal.toReal_ofReal (hg0 j ω)]

private lemma ae_tendsto_zero_of_sq {g : ℕ → Ω → ℝ} (hgi : ∀ j, MemLp (g j) 2 P) {A : ℝ}
    (hA : ∀ j, ∫ ω, g j ω ^ 2 ∂P ≤ A * (1 / 2) ^ j) :
    ∀ᵐ ω ∂P, Tendsto (fun j ↦ g j ω) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_zero (fun j ω ↦ sq_nonneg (g j ω)) (fun j ↦ (hgi j).integrable_sq)
    hA] with ω hω
  have h := hω.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h

/-! ### Itô's formula for a process with continuous integrands -/

private def clamp (M x : ℝ) : ℝ := max (-M) (min x M)

private lemma continuous_clamp (M : ℝ) : Continuous (clamp M) := by
  unfold clamp
  fun_prop

private lemma abs_clamp_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clamp M x| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma clamp_eq {M x : ℝ} (hx : |x| ≤ M) : clamp M x = x := by
  rw [clamp, min_eq_left (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]

private lemma abs_clamp_sub_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clamp M x - x| ≤ |x| := by
  rcases le_or_gt |x| M with h | h
  · rw [clamp_eq h, sub_self, abs_zero]
    exact abs_nonneg _
  · rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : clamp M x = M := by
        rw [clamp, min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [this, abs_le]
      constructor <;> linarith
    · have : clamp M x = -M := by
        rw [clamp, min_eq_left (by linarith), max_eq_left (by linarith)]
      rw [this, abs_le]
      constructor <;> linarith

private lemma progressive_of_continuous {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) : IsProgressive F X :=
  (hX.stronglyAdapted.isStronglyProgressive_of_continuous hXc).isProgressive

/-- Dominated convergence for the squared distance of integrands. -/
private lemma tendsto_integrandDist_of_bound {Xn : ℕ → ℝ≥0 → Ω → ℝ} {Y K : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} (hX : ∀ n, Measurable fun p : ℝ × Ω ↦ Xn n p.1.toNNReal p.2)
    (hY : Measurable fun p : ℝ × Ω ↦ Y p.1.toNNReal p.2)
    (hK : Measurable fun p : ℝ × Ω ↦ K p.1.toNNReal p.2)
    (hK2 : ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖K u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hbd : ∀ n ω, ∀ u ∈ Ioc (0 : ℝ) t,
      |Xn n u.toNNReal ω - Y u.toNNReal ω| ≤ |K u.toNNReal ω|)
    (hlim : ∀ ω, ∀ u ∈ Ioc (0 : ℝ) t,
      Tendsto (fun n ↦ Xn n u.toNNReal ω) atTop (𝓝 (Y u.toNNReal ω))) :
    Tendsto (fun n ↦ integrandDist P (Xn n) Y t) atTop (𝓝 0) := by
  have hbd' : ∀ n ω, ∀ u ∈ Ioc (0 : ℝ) t,
      ‖Xn n u.toNNReal ω - Y u.toNNReal ω‖ₑ ^ 2 ≤ ‖K u.toNNReal ω‖ₑ ^ 2 := fun n ω u hu ↦ by
    refine pow_le_pow_left' ?_ 2
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hbd n ω u hu)
  have hKm : Measurable fun ω ↦ ∫⁻ u in Ioc (0 : ℝ) t, ‖K u.toNNReal ω‖ₑ ^ 2 :=
    (hK.eNorm.pow_const 2).lintegral_prod_left'
  have h := tendsto_lintegral_of_dominated_convergence (μ := P)
    (F := fun n ω ↦ ∫⁻ u in Ioc (0 : ℝ) t, ‖Xn n u.toNNReal ω - Y u.toNNReal ω‖ₑ ^ 2)
    (f := fun _ ↦ 0) (fun ω ↦ ∫⁻ u in Ioc (0 : ℝ) t, ‖K u.toNNReal ω‖ₑ ^ 2)
    (fun n ↦ (((hX n).sub hY).eNorm.pow_const 2).lintegral_prod_left')
    (fun n ↦ Eventually.of_forall fun ω ↦ setLIntegral_mono' measurableSet_Ioc (hbd' n ω)) hK2 ?_
  · simpa [integrandDist] using h
  · filter_upwards [ae_lt_top hKm hK2] with ω hω
    have hsec : ∀ {Q : ℝ≥0 → Ω → ℝ}, (Measurable fun p : ℝ × Ω ↦ Q p.1.toNNReal p.2) →
        Measurable fun u : ℝ ↦ Q u.toNNReal ω := fun hQ ↦ hQ.comp measurable_prodMk_right
    have hin := tendsto_lintegral_of_dominated_convergence
      (μ := volume.restrict (Ioc (0 : ℝ) t))
      (F := fun n (u : ℝ) ↦ ‖Xn n u.toNNReal ω - Y u.toNNReal ω‖ₑ ^ 2)
      (f := fun _ ↦ 0) (fun u : ℝ ↦ ‖K u.toNNReal ω‖ₑ ^ 2)
      (fun n ↦ ((hsec (hX n)).sub (hsec hY)).eNorm.pow_const 2)
      (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hbd' n ω u hu) hω.ne ?_
    · simpa using hin
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h1 := ((hlim ω u hu).sub_const (Y u.toNNReal ω)).eNorm
      rw [sub_self, eNorm_zero] at h1
      simpa using ENNReal.Tendsto.pow (n := 2) h1

private lemma weight_meas {G H : ℝ≥0 → Ω → ℝ} (hG : Adapted F G) (hH : Adapted F H) (M : ℝ)
    (t : ℝ≥0) (n k : ℕ) :
    Measurable[F (t * k / n)] fun ω ↦ G (t * k / n) ω * clamp M (H (t * k / n) ω) :=
  (hG _).mul ((continuous_clamp M).measurable.comp (hH _))

private lemma weight_le {G H : ℝ≥0 → Ω → ℝ} {C : ℝ} (hGC : ∀ s ω, |G s ω| ≤ C) (M : ℕ)
    (t : ℝ≥0) (n k : ℕ) (ω : Ω) :
    |G (t * k / n) ω * clamp M (H (t * k / n) ω)| ≤ C * M := by
  rw [abs_mul]
  exact mul_le_mul (hGC _ _) (abs_clamp_le (Nat.cast_nonneg M) _) (abs_nonneg _)
    ((abs_nonneg _).trans (hGC 0 ω))

/-- The left-point integrand with weight `G` and clamped values of `H`. -/
private noncomputable def leftGrid {G H : ℝ≥0 → Ω → ℝ} (hG : Adapted F G) (hH : Adapted F H)
    {C : ℝ} (hGC : ∀ s ω, |G s ω| ≤ C) (t : ℝ≥0) (M n : ℕ) : ElementaryIntegrand F :=
  gridIntegrand F t n (fun k ω ↦ G (t * k / n) ω * clamp M (H (t * k / n) ω))
    (weight_meas hG hH M t n) (C * M) (weight_le hGC M t n)

private lemma leftGrid_tendsto [IsFiniteMeasure P] {G H : ℝ≥0 → Ω → ℝ} (hG : Adapted F G)
    (hH : Adapted F H) (hGc : ∀ ω, Continuous fun t ↦ G t ω) (hHc : ∀ ω, Continuous fun t ↦ H t ω)
    {C : ℝ} (hGC : ∀ s ω, |G s ω| ≤ C) (t : ℝ≥0) (M : ℕ) :
    Tendsto (fun n ↦ integrandDist P (leftGrid hG hH hGC t M n).toProcess
      (fun s ω ↦ G s ω * clamp M (H s ω)) t) atTop (𝓝 0) := by
  have hφc : ∀ ω, Continuous fun s ↦ G s ω * clamp M (H s ω) := fun ω ↦
    (hGc ω).mul ((continuous_clamp M).comp (hHc ω))
  have hφa : Adapted F fun s ω ↦ G s ω * clamp M (H s ω) := fun s ↦
    (hG s).mul ((continuous_clamp M).measurable.comp (hH s))
  have hcell : ∀ n : ℕ, ∀ u ∈ Ioc (0 : ℝ) t, 0 < n → ∃ k < n,
      u.toNNReal ∈ Ioc (t * k / n) (t * (k + 1 : ℕ) / n) := fun n u hu hn ↦ by
    refine mem_cell (f := fun k : ℕ ↦ t * k / n) n ?_
    simp only [Nat.cast_zero, mul_zero, zero_div]
    rw [grid_last t hn]
    exact ⟨Real.toNNReal_pos.2 hu.1, Real.toNNReal_le_iff_le_coe.2 hu.2⟩
  have hC0 : ∀ ω : Ω, 0 ≤ C := fun ω ↦ (abs_nonneg _).trans (hGC 0 ω)
  have hbound : ∀ s ω, |G s ω * clamp M (H s ω)| ≤ C * M := fun s ω ↦ by
    rw [abs_mul]
    exact mul_le_mul (hGC _ _) (abs_clamp_le (Nat.cast_nonneg M) _) (abs_nonneg _) (hC0 ω)
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_integrandDist_of_bound
    (K := fun _ _ ↦ 2 * (C * M)) (fun n ↦ ElementaryIntegrand.measurable_toProcess _)
    (IsProgressive.measurable_toNNReal (progressive_of_continuous hφa hφc)) measurable_const
    ?_ ?_ ?_)
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (by simp))
      (measure_ne_top _ _)
  · intro n ω u hu
    obtain ⟨k, hk, hu'⟩ := hcell (n + 1) u hu n.succ_pos
    rw [leftGrid, gridIntegrand_toProcess t _ _ hk hu']
    refine le_trans ?_ (le_abs_self _)
    refine (abs_sub _ _).trans ?_
    rw [two_mul]
    exact add_le_add (hbound _ _) (hbound _ _)
  · intro ω u hu
    have hc : Continuous fun s : ℝ ↦ G s.toNNReal ω * clamp M (H s.toNNReal ω) :=
      (hφc ω).comp continuous_real_toNNReal
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (eventually_cell_osc hc t.coe_nonneg hε)] with n hn
    obtain ⟨k, hk, hu'⟩ := hcell (n + 1) u hu n.succ_pos
    rw [leftGrid, gridIntegrand_toProcess t _ _ hk hu', dist_comm, Real.dist_eq]
    have h := hn k hk u ⟨by
      have := hu'.1
      have h2 : ((t * k / (n + 1 : ℕ) : ℝ≥0) : ℝ) ≤ u :=
        (Real.lt_toNNReal_iff_coe_lt.1 this).le
      simpa using h2, by
      have := Real.toNNReal_le_iff_le_coe.1 hu'.2
      simpa using this⟩
    have e : ((t : ℝ) * k / (n + 1 : ℕ)).toNNReal = t * k / (n + 1 : ℕ) := by
      rw [show (t : ℝ) * k / (n + 1 : ℕ) = ((t * k / (n + 1 : ℕ) : ℝ≥0) : ℝ) by push_cast; rfl,
        Real.toNNReal_coe]
    simp only [e] at h
    exact h

/-- Clamped left-point integrands approximate `G H` in the integrand distance. -/
private lemma leftGrid_approx [IsFiniteMeasure P] {G H : ℝ≥0 → Ω → ℝ} (hG : Adapted F G)
    (hH : Adapted F H) (hGc : ∀ ω, Continuous fun t ↦ G t ω) (hHc : ∀ ω, Continuous fun t ↦ H t ω)
    {C : ℝ} (hGC : ∀ s ω, |G s ω| ≤ C) {t : ℝ≥0}
    (hH2 : ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      integrandDist P (leftGrid hG hH hGC t M n).toProcess (fun s ω ↦ G s ω * H s ω) t ≤ ε := by
  have hGHm := IsProgressive.measurable_toNNReal (F := F)
    (progressive_of_continuous (X := fun s ω ↦ G s ω * H s ω) (fun s ↦ (hG s).mul (hH s))
      fun ω ↦ (hGc ω).mul (hHc ω))
  have hφm : ∀ M : ℕ, Measurable fun p : ℝ × Ω ↦
      G p.1.toNNReal p.2 * clamp M (H p.1.toNNReal p.2) := fun M ↦
    IsProgressive.measurable_toNNReal (F := F)
      (progressive_of_continuous (X := fun s ω ↦ G s ω * clamp M (H s ω))
        (fun s ↦ (hG s).mul ((continuous_clamp M).measurable.comp (hH s)))
        fun ω ↦ (hGc ω).mul ((continuous_clamp M).comp (hHc ω)))
  have hHm := IsProgressive.measurable_toNNReal (progressive_of_continuous hH hHc)
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
  have htr : Tendsto (fun M : ℕ ↦ integrandDist P (fun s ω ↦ G s ω * clamp M (H s ω))
      (fun s ω ↦ G s ω * H s ω) t) atTop (𝓝 0) := by
    refine tendsto_integrandDist_of_bound (K := fun s ω ↦ C * H s ω) hφm hGHm
      (hHm.const_mul C) ?_ ?_ ?_
    · have : ∀ ω, ∫⁻ u in Ioc (0 : ℝ) t, ‖C * H u.toNNReal ω‖ₑ ^ 2 =
          ‖C‖ₑ ^ 2 * ∫⁻ u in Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2 := fun ω ↦ by
        rw [← lintegral_const_mul' _ _ (by simp)]
        simp [mul_pow, eNorm_mul]
      simp_rw [this]
      rw [lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.mul_ne_top (by simp) hH2
    · intro M ω u _
      rw [← mul_sub, abs_mul, abs_mul]
      have hC := hGC u.toNNReal ω
      exact mul_le_mul (hC.trans (le_abs_self C)) (abs_clamp_sub_le (Nat.cast_nonneg M) _)
        (abs_nonneg _) (abs_nonneg _)
    · intro ω u _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|H u.toNNReal ω|⌉₊] with M hM
      rw [clamp_eq ((Nat.le_ceil _).trans (by exact_mod_cast hM))]
  filter_upwards [htr.eventually (gt_mem_nhds hε4)] with M hM
  filter_upwards [(leftGrid_tendsto (P := P) hG hH hGc hHc hGC t M).eventually
    (gt_mem_nhds hε4)] with n hn
  have hcomm : integrandDist P (fun s ω ↦ G s ω * H s ω)
      (fun s ω ↦ G s ω * clamp M (H s ω)) t < ε / 4 := by
    have : integrandDist P (fun s ω ↦ G s ω * H s ω) (fun s ω ↦ G s ω * clamp M (H s ω)) t =
        integrandDist P (fun s ω ↦ G s ω * clamp M (H s ω)) (fun s ω ↦ G s ω * H s ω) t := by
      simp_rw [integrandDist, eNorm_sub_rev]
    rwa [this]
  calc _ ≤ 2 * integrandDist P (leftGrid hG hH hGC t M n).toProcess
          (fun s ω ↦ G s ω * clamp M (H s ω)) t +
        2 * integrandDist P (fun s ω ↦ G s ω * H s ω) (fun s ω ↦ G s ω * clamp M (H s ω)) t :=
        integrandDist_le (ElementaryIntegrand.measurable_toProcess _) hGHm (hφm M) t
    _ ≤ 2 * (ε / 4) + 2 * (ε / 4) := by gcongr
    _ = ε := by
        rw [← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

private lemma grid_toNNReal (t : ℝ≥0) (n k : ℕ) :
    ((t : ℝ) * k / n).toNNReal = t * k / n := by
  rw [show (t : ℝ) * k / n = ((t * k / n : ℝ≥0) : ℝ) by push_cast; rfl, Real.toNNReal_coe]

private lemma martingale_increment [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    {s t : ℝ≥0} (hst : s ≤ t) : P[fun ω ↦ M t ω - M s ω | F s] =ᵐ[P] 0 := by
  have h1 := condExp_sub (hM.integrable t) (hM.integrable s) (F s)
  have h2 := hM.condExp_ae_eq hst
  have h3 := condExp_of_stronglyMeasurable (F.le s) (hM.1 s) (hM.integrable s)
  refine h1.trans ?_
  filter_upwards [h2] with ω h2
  simp [h2, h3]

private lemma itoIntegral_zero_time (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H) : itoIntegral P F B H 0 =ᵐ[P] 0 := by
  have h := lintegral_itoIntegral_sq_of_isProgressive hB hBF hInd hH 0 (by simp)
  simp only [NNReal.coe_zero, Ioc_self, Measure.restrict_empty, lintegral_zero_measure,
    lintegral_const, zero_mul] at h
  rw [lintegral_eq_zero_iff'
    ((memLp_itoIntegral P F B H 0).aestronglyMeasurable.eNorm.pow_const 2)] at h
  filter_upwards [h] with ω hω
  simpa using hω

/-- **Itô's formula** for `u(t, X_t)` when `X = x + ∫ H dB + ∫ β ds`, `H` and `β` have continuous
paths, `H` is square integrable, and `u` is `C²` with bounded space derivative. -/
private theorem ito_process (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) {H β X : ℝ≥0 → Ω → ℝ} (hHF : Adapted F H) (hHc : ∀ ω, Continuous fun t ↦ H t ω)
    (hH2 : ∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hβc : ∀ ω, Continuous fun t ↦ β t ω) (hXF : Adapted F X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) {x : ℝ}
    (hX : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = x + itoIntegral P F B H t ω +
      ∫ s in (0 : ℝ)..t, β s.toNNReal ω)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ u p.1 p.2) {C : ℝ}
    (hux : ∀ t y, |deriv (u t) y| ≤ C) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, u t (X t ω) - u 0 (X 0 ω) =
      itoIntegral P F B (fun s ω ↦ deriv (u s) (X s ω) * H s ω) t ω +
        ∫ s in (0 : ℝ)..t, (deriv (fun r ↦ u r (X s.toNNReal ω)) s +
          β s.toNNReal ω * deriv (u s) (X s.toNNReal ω) +
          H s.toNNReal ω ^ 2 / 2 * deriv (deriv (u s)) (X s.toNNReal ω)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨dt, dx, dxx, cut, cux, cuxx⟩ := partials hu
  -- the weights
  set G : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv (u s) (X s ω) with hG
  have hGF : Adapted F G := fun s ↦
    (cux.comp (continuous_const.prodMk continuous_id)).measurable.comp (hXF s)
  have hGc : ∀ ω, Continuous fun s ↦ G s ω := fun ω ↦
    cux.comp (NNReal.continuous_coe.prodMk (hXc ω))
  have hGC : ∀ s ω, |G s ω| ≤ C := fun s ω ↦ hux _ _
  have hone : Adapted F fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ) := fun _ ↦ measurable_const
  have honeC : ∀ (_ : ℝ≥0) (_ : Ω), |(1 : ℝ)| ≤ 1 := fun _ _ ↦ abs_one.le
  have hXXF : ∀ s : ℝ≥0, Measurable[F s] fun ω ↦ deriv (deriv (u s)) (X s ω) := fun s ↦
    (cuxx.comp (continuous_const.prodMk continuous_id)).measurable.comp (hXF s)
  have hHp := progressive_of_continuous hHF hHc
  have hGHp : IsProgressive F fun s ω ↦ G s ω * H s ω :=
    progressive_of_continuous (fun s ↦ (hGF s).mul (hHF s)) fun ω ↦ (hGc ω).mul (hHc ω)
  have hGH2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ‖G s.toNNReal ω * H s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := 2)
      (eNorm_ne_top (x := C))) (hH2 t)) ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    refine lintegral_mono fun ω ↦ ?_
    simp only
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    refine lintegral_mono fun s ↦ ?_
    simp only
    rw [eNorm_mul, mul_pow]
    gcongr
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hGC _ ω).trans (le_abs_self C))
  -- the levels and the meshes
  have hchoice : ∀ j : ℕ, ∃ M n : ℕ, j ≤ M ∧ j < n ∧
      integrandDist P (leftGrid hone hHF honeC t M n).toProcess (fun s ω ↦ 1 * H s ω) t ≤
        ENNReal.ofReal ((1 / 2) ^ j) ∧
      integrandDist P (leftGrid hGF hHF hGC t M n).toProcess (fun s ω ↦ G s ω * H s ω) t ≤
        ENNReal.ofReal ((1 / 2) ^ j) ∧
      8 * ((M : ℝ) ^ 2) ^ 2 * (t : ℝ) ^ 2 / n ≤ (1 / 2) ^ j ∧
      8 * ((M : ℝ) * (M : ℝ) ^ 2) ^ 2 * (t : ℝ) ^ 2 / n ≤ (1 / 2) ^ j := by
    intro j
    have hpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
    obtain ⟨M, hM1, hM2, hM⟩ := ((leftGrid_approx (P := P) hone hHF (fun _ ↦ continuous_const) hHc
      honeC (hH2 t) (ENNReal.ofReal_pos.2 hpos)).and ((leftGrid_approx (P := P) hGF hHF hGc hHc hGC
        (hH2 t) (ENNReal.ofReal_pos.2 hpos)).and (eventually_ge_atTop j))).exists
    obtain ⟨n, hn1, hn2, hn3, hn4, hn⟩ := (hM1.and (hM2.and
      (((tendsto_const_div_atTop_nhds_zero_nat _).eventually (ge_mem_nhds hpos)).and
      (((tendsto_const_div_atTop_nhds_zero_nat _).eventually (ge_mem_nhds hpos)).and
        (eventually_gt_atTop j))))).exists
    exact ⟨M, n, hM, hn, hn1, hn2, hn3, hn4⟩
  choose M n hMj hnj hE1 hE2 hq1 hq2 using hchoice
  have hn0 : ∀ j, 0 < n j := fun j ↦ (Nat.zero_le j).trans_lt (hnj j)
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono (fun j ↦ (hnj j).le) tendsto_id
  -- grid monotonicity
  have hmono : ∀ j, Monotone fun k : ℕ ↦ t * k / n j := fun j ↦ grid_mono t (n j)
  -- the martingale carrying the approximation error
  set N : ℕ → ℝ≥0 → Ω → ℝ := fun j ↦
    itoIntegral P F B H - (leftGrid hone hHF honeC t (M j) (n j)).itoIntegral B with hN
  have hNm : ∀ j, Martingale (N j) F P := fun j ↦
    (martingale_itoIntegral_of_isProgressive hB hBF hInd hHp hH2).sub
      (ElementaryIntegrand.martingale_itoIntegral _ hB hBF hInd)
  have hNL : ∀ j s, MemLp (N j s) 2 P := fun j s ↦
    (memLp_itoIntegral P F B H s).sub (ElementaryIntegrand.memLp_itoIntegral _ hB s)
  set ρ : ℕ → ℕ → Ω → ℝ := fun j k ω ↦ N j (t * (k + 1 : ℕ) / n j) ω - N j (t * k / n j) ω with hρ
  have hρL : ∀ j k, MemLp (ρ j k) 2 P := fun j k ↦ (hNL j _).sub (hNL j _)
  have hρm : ∀ j k : ℕ, StronglyMeasurable[F (t * (k + 1 : ℕ) / n j)] (ρ j k) := fun j (k : ℕ) ↦
    ((hNm j).1 _).sub (((hNm j).1 _).mono (F.mono (hmono j k.le_succ)))
  have hρ0 : ∀ j k : ℕ, P[ρ j k | F (t * k / n j)] =ᵐ[P] 0 := fun j k ↦
    martingale_increment (hNm j) (hmono j (Nat.le_succ k))
  have hsumρ : ∀ j, ∑ k ∈ Finset.range (n j), ∫ ω, ρ j k ω ^ 2 ∂P ≤ (1 / 2) ^ j := by
    intro j
    rw [← integral_sum_sq (G := fun k : ℕ ↦ F (t * k / n j)) (fun k ↦ F.le _)
      (fun _ _ h ↦ F.mono (hmono j h)) (hρL j) (hρm j) (hρ0 j)]
    have hz := itoIntegral_zero_time hB hBF hInd hHp
    have hae : (fun ω ↦ (∑ k ∈ Finset.range (n j), ρ j k ω) ^ 2) =ᵐ[P] fun ω ↦ N j t ω ^ 2 := by
      filter_upwards [hz] with ω hω
      have h := Finset.sum_range_sub (fun k : ℕ ↦ N j (t * k / n j) ω) (n j)
      simp only [hρ]
      rw [h, grid_last t (hn0 j)]
      have : N j (t * (0 : ℕ) / n j) ω = 0 := by
        simp [hN, hω]
      rw [this, sub_zero]
    rw [integral_congr_ae hae, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ← lintegral_sq_eq (hNL j t)]
    have h := lintegral_sub_elementary hB hBF hInd
      (isItoApproximable_of_isProgressive hHp t (hH2 t))
      (leftGrid hone hHF honeC t (M j) (n j))
    refine (le_of_eq h).trans ?_
    simpa only [one_mul] using hE1 j
  -- the five almost sure limits
  have R1 : ∀ᵐ ω ∂P, Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j), ρ j k ω ^ 2) atTop (𝓝 0) := by
    refine ae_tendsto_zero (A := 1) (fun j ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun j ↦ integrable_finsetSum _ fun k _ ↦ (hρL j k).integrable_sq) fun j ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hρL j k).integrable_sq, one_mul]
    exact hsumρ j
  have R2 : ∀ᵐ ω ∂P, Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j), G (t * k / n j) ω * ρ j k ω)
      atTop (𝓝 0) := by
    have h := fun j ↦ integral_transform_sq_le (P := P) (G := fun k : ℕ ↦ F (t * k / n j))
      (fun k ↦ F.le _) (fun _ _ h ↦ F.mono (hmono j h)) (hρL j) (hρm j) (hρ0 j)
      (a := fun k ↦ G (t * k / n j)) (fun k ↦ (hGF _).stronglyMeasurable) (fun k ω ↦ hGC _ ω) (n j)
    refine ae_tendsto_zero_of_sq (A := C ^ 2) (fun j ↦ (h j).1) fun j ↦ (h j).2.trans ?_
    gcongr
    exact hsumρ j
  have R3 : ∀ᵐ ω ∂P, Tendsto (fun j ↦ itoIntegral P F B (fun s ω ↦ G s ω * H s ω) t ω -
      (leftGrid hGF hHF hGC t (M j) (n j)).itoIntegral B t ω) atTop (𝓝 0) := by
    have hL : ∀ j, MemLp (fun ω ↦ itoIntegral P F B (fun s ω ↦ G s ω * H s ω) t ω -
        (leftGrid hGF hHF hGC t (M j) (n j)).itoIntegral B t ω) 2 P := fun j ↦
      (memLp_itoIntegral P F B _ t).sub (ElementaryIntegrand.memLp_itoIntegral _ hB t)
    refine ae_tendsto_zero_of_sq (A := 1) hL fun j ↦ ?_
    rw [one_mul, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ← lintegral_sq_eq (hL j),
      lintegral_sub_elementary hB hBF hInd (isItoApproximable_of_isProgressive hGHp t hGH2)]
    exact hE2 j
  have hcm : ∀ j k : ℕ, Measurable[F (t * k / n j)]
      fun ω ↦ clamp (M j) (H (t * k / n j) ω) ^ 2 := fun j k ↦
    ((continuous_clamp _).measurable.comp (hHF _)).pow_const 2
  have hcb : ∀ (j k : ℕ) ω, |clamp (M j) (H (t * k / n j) ω) ^ 2| ≤ (M j : ℝ) ^ 2 := fun j k ω ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_le (Nat.cast_nonneg _) _) 2
  have R4 : ∀ᵐ ω ∂P, Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j),
      clamp (M j) (H (t * k / n j) ω) ^ 2 *
        ((B (t * (k + 1) / n j) ω - B (t * k / n j) ω) ^ 2 - t / n j)) atTop (𝓝 0) := by
    have h := fun j ↦ weighted_qv_le hB hBF hInd t (hn0 j) (hcm j) (hcb j)
    refine ae_tendsto_zero_of_sq (A := 1) (fun j ↦ (h j).1) fun j ↦ (h j).2.trans ?_
    rw [one_mul]
    exact hq1 j
  have R5 : ∀ᵐ ω ∂P, Tendsto (fun j ↦ ∑ k ∈ Finset.range (n j),
      (clamp (M j) (deriv (deriv (u (t * k / n j : ℝ≥0))) (X (t * k / n j) ω)) *
        clamp (M j) (H (t * k / n j) ω) ^ 2) *
        ((B (t * (k + 1) / n j) ω - B (t * k / n j) ω) ^ 2 - t / n j)) atTop (𝓝 0) := by
    have h := fun j ↦ weighted_qv_le hB hBF hInd t (hn0 j)
      (a := fun k ω ↦ clamp (M j) (deriv (deriv (u (t * k / n j : ℝ≥0))) (X (t * k / n j) ω)) *
        clamp (M j) (H (t * k / n j) ω) ^ 2) (C := (M j : ℝ) * (M j : ℝ) ^ 2)
      (fun k ↦ ((continuous_clamp _).measurable.comp (hXXF _)).mul (hcm j k)) fun k ω ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_clamp_le (Nat.cast_nonneg _) _) (hcb j k ω) (abs_nonneg _)
          (Nat.cast_nonneg _)
    refine ae_tendsto_zero_of_sq (A := 1) (fun j ↦ (h j).1) fun j ↦ (h j).2.trans ?_
    rw [one_mul]
    exact hq2 j
  have hXall : ∀ᵐ ω ∂P, ∀ j k : ℕ, X (t * k / n j) ω = x + itoIntegral P F B H (t * k / n j) ω +
      ∫ s in (0 : ℝ)..(t * k / n j : ℝ≥0), β s.toNNReal ω :=
    ae_all_iff.2 fun j ↦ ae_all_iff.2 fun k ↦ hX _
  filter_upwards [R1, R2, R3, R4, R5, hXall] with ω r1 r2 r3 r4 r5 hXω
  -- the pathwise statement
  have cw : Continuous fun s : ℝ ↦ X s.toNNReal ω := (hXc ω).comp continuous_real_toNNReal
  have ch : Continuous fun s : ℝ ↦ H s.toNNReal ω := (hHc ω).comp continuous_real_toNNReal
  have cb : Continuous fun s : ℝ ↦ β s.toNNReal ω := (hβc ω).comp continuous_real_toNNReal
  have hk1 : ∀ j k : ℕ, ((t : ℝ) * (k + 1) / n j).toNNReal = t * (k + 1 : ℕ) / n j := fun j k ↦ by
    rw [← grid_toNNReal]
    push_cast
    rfl
  have hcast : ∀ j k : ℕ, ((t * k / n j : ℝ≥0) : ℝ) = (t : ℝ) * k / n j := fun j k ↦ by
    push_cast
    rfl
  have hlarge : ∀ φ : ℝ → ℝ, Continuous φ → ∀ᶠ j in atTop, ∀ k < n j,
      clamp (M j) (φ (t * k / n j)) = φ (t * k / n j) := by
    intro φ hφ
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ.continuousOn (s := Icc 0 (t : ℝ)))
    filter_upwards [eventually_ge_atTop ⌈R⌉₊] with j hj k hk
    refine clamp_eq ((hR _ (grid_mem t.coe_nonneg hk.le)).trans ((Nat.le_ceil R).trans ?_))
    exact_mod_cast hj.trans (hMj j)
  have hfin := path_ito dt dx dxx cut cux cuxx t.coe_nonneg cw ch cb hn
    (c := fun j k ↦ clamp (M j) (H (t * k / n j) ω))
    (d := fun j k ↦ B (t * (k + 1) / n j) ω - B (t * k / n j) ω) (ρ := fun j k ↦ ρ j k ω)
    (J := itoIntegral P F B (fun s ω ↦ G s ω * H s ω) t ω) ?_ ?_ r1 ?_ ?_ r4 ?_
  · simpa only [Real.toNNReal_coe, Real.toNNReal_zero] using hfin
  · intro j k hk
    rw [hk1, grid_toNNReal, hXω j (k + 1), hXω j k]
    have hs1 := gridIntegrand_itoIntegral t (n j) (weight_meas hone hHF (M j) t (n j))
      (weight_le honeC (M j) t (n j)) B (Nat.succ_le_of_lt hk) ω
    have hs0 := gridIntegrand_itoIntegral t (n j) (weight_meas hone hHF (M j) t (n j))
      (weight_le honeC (M j) t (n j)) B hk.le ω
    rw [Finset.sum_range_succ, ← hs0] at hs1
    have hint := intervalIntegral.integral_interval_sub_left (μ := volume)
      (cb.intervalIntegrable 0 (t * (k + 1) / n j)) (cb.intervalIntegrable 0 (t * k / n j))
    rw [← hint, hcast j k, hcast j (k + 1)]
    simp only [hρ, hN, leftGrid, Pi.sub_apply]
    rw [hs1]
    push_cast
    ring
  · filter_upwards [hlarge _ ch] with j hj k hk
    have := hj k hk
    rw [grid_toNNReal] at this ⊢
    exact this
  · refine r2.congr fun j ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hG]
    rw [grid_toNNReal, hcast]
  · have h := (tendsto_const_nhds (x := itoIntegral P F B (fun s ω ↦ G s ω * H s ω) t ω)).sub r3
    simp only [sub_zero, sub_sub_cancel] at h
    refine h.congr fun j ↦ ?_
    have hs := gridIntegrand_itoIntegral t (n j) (weight_meas hGF hHF (M j) t (n j))
      (weight_le hGC (M j) t (n j)) B le_rfl ω
    rw [grid_last t (hn0 j)] at hs
    rw [leftGrid, hs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hG]
    rw [grid_toNNReal, hcast, mul_assoc]
  · refine r5.congr' ?_
    filter_upwards [hlarge _ (cuxx.comp (continuous_id.prodMk cw))] with j hj
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := hj k (Finset.mem_range.mp hk)
    simp only [Function.comp_apply, id, grid_toNNReal] at this
    rw [grid_toNNReal, hcast, this, mul_assoc]

/-! ### Uniqueness for the linearised backward equation -/

private lemma lintegral_sq_add [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) (hfg : ∫ ω, f ω * g ω ∂P = 0) :
    ∫⁻ ω, ‖f ω + g ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P := by
  have hi : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
  rw [lintegral_sq_eq hf, lintegral_sq_eq hg, lintegral_sq_eq (f := fun ω ↦ f ω + g ω) (hf.add hg),
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)]
  congr 1
  calc ∫ ω, (f ω + g ω) ^ 2 ∂P = ∫ ω, ((f ω ^ 2 + g ω ^ 2) + 2 * (f ω * g ω)) ∂P := by
        congr 1; ext ω; ring
    _ = _ := by
        have i1 : Integrable (fun ω ↦ f ω ^ 2 + g ω ^ 2) P := hf.integrable_sq.add hg.integrable_sq
        rw [integral_add i1 (hi.const_mul 2), integral_add hf.integrable_sq hg.integrable_sq,
          integral_const_mul, hfg]
        ring

/-- Cauchy–Schwarz for a drift bounded by `L (|D| + |W|)`. -/
private lemma sq_integral_le {δ d w : ℝ → ℝ} {L : ℝ} (hd : Measurable d)
    (hw : Measurable w) {r s : ℝ} (hrs : r ≤ s)
    (hδ : ∀ v ∈ Ioc r s, |δ v| ≤ L * (|d v| + |w v|)) :
    ‖∫ v in r..s, δ v‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * L ^ 2 * (s - r)) *
      ((∫⁻ v in Ioc r s, ‖d v‖ₑ ^ 2) + ∫⁻ v in Ioc r s, ‖w v‖ₑ ^ 2) := by
  set q : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (L * (|d v| + |w v|)) with hq
  have hqm : Measurable q := by
    have : Measurable fun v ↦ L * (|d v| + |w v|) :=
      (hd.abs.add hw.abs).const_mul L
    exact this.ennreal_ofReal
  have h1 : ‖∫ v in r..s, δ v‖ₑ ≤ ∫⁻ v in Ioc r s, q v := by
    rw [intervalIntegral.integral_of_le hrs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      (setLIntegral_mono' measurableSet_Ioc fun v hv ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hδ v hv)
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc r s))
    Real.HolderConjugate.two_two hqm.aemeasurable (g := fun _ ↦ 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioc, one_mul, one_pow, ENNReal.rpow_two] at hCS
  have hsq : ∀ z : ℝ≥0∞, (z ^ (1 / 2 : ℝ)) ^ 2 = z := fun z ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hq2 : ∀ v, q v ^ 2 ≤ ENNReal.ofReal (2 * L ^ 2) * (‖d v‖ₑ ^ 2 + ‖w v‖ₑ ^ 2) := by
    intro v
    have e : ∀ z : ℝ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (z ^ 2) := fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [e, e, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    rcases le_total 0 (L * (|d v| + |w v|)) with h | h
    · rw [hq, ← ENNReal.ofReal_pow h]
      refine ENNReal.ofReal_le_ofReal ?_
      have := sq_nonneg (|d v| - |w v|)
      have h2 : (|d v| + |w v|) ^ 2 ≤ 2 * (d v ^ 2 + w v ^ 2) := by
        nlinarith [sq_abs (d v), sq_abs (w v)]
      calc (L * (|d v| + |w v|)) ^ 2 = L ^ 2 * (|d v| + |w v|) ^ 2 := by ring
        _ ≤ L ^ 2 * (2 * (d v ^ 2 + w v ^ 2)) := by gcongr
        _ = _ := by ring
    · simp [hq, ENNReal.ofReal_of_nonpos h]
  calc ‖∫ v in r..s, δ v‖ₑ ^ 2 ≤ (∫⁻ v in Ioc r s, q v) ^ 2 := by gcongr
    _ ≤ ((∫⁻ v in Ioc r s, q v ^ 2) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (s - r) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (∫⁻ v in Ioc r s, q v ^ 2) * ENNReal.ofReal (s - r) := by rw [mul_pow, hsq, hsq]
    _ ≤ (ENNReal.ofReal (2 * L ^ 2) *
          ((∫⁻ v in Ioc r s, ‖d v‖ₑ ^ 2) + ∫⁻ v in Ioc r s, ‖w v‖ₑ ^ 2)) *
            ENNReal.ofReal (s - r) := by
        gcongr
        rw [← lintegral_add_left (hd.eNorm.pow_const 2),
          ← lintegral_const_mul _ (f := fun v ↦ ‖d v‖ₑ ^ 2 + ‖w v‖ₑ ^ 2)
            ((hd.eNorm.pow_const 2).add (hw.eNorm.pow_const 2))]
        exact lintegral_mono hq2
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * L ^ 2)]
        ring

private lemma isometry_increment (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) {W : ℝ≥0 → Ω → ℝ} (hW : IsProgressive F W)
    (hW2 : ∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖W u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) {r s : ℝ≥0}
    (hrs : r ≤ s) :
    ∫⁻ ω, ‖itoIntegral P F B W s ω - itoIntegral P F B W r ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, (∫⁻ u in Ioc (r : ℝ) s, ‖W u.toNNReal ω‖ₑ ^ 2) ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hM := martingale_itoIntegral_of_isProgressive hB hBF hInd hW hW2
  have hL := fun t ↦ memLp_itoIntegral P F B W t
  have horth := integral_mul_eq_zero (F.le r) (hM.1 r) (hL r) ((hL s).sub (hL r))
    (martingale_increment hM hrs)
  have hpy := lintegral_sq_add (hL r) ((hL s).sub (hL r)) horth
  have hWm := IsProgressive.measurable_toNNReal hW
  have hsplit : ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) s, ‖W u.toNNReal ω‖ₑ ^ 2) ∂P =
      ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) r, ‖W u.toNNReal ω‖ₑ ^ 2) ∂P +
        ∫⁻ ω, (∫⁻ u in Ioc (r : ℝ) s, ‖W u.toNNReal ω‖ₑ ^ 2) ∂P := by
    rw [← lintegral_add_left (hWm.eNorm.pow_const 2).lintegral_prod_left']
    refine lintegral_congr fun ω ↦ ?_
    rw [← Ioc_union_Ioc_eq_Ioc r.coe_nonneg (NNReal.coe_le_coe.2 hrs),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have hs := lintegral_itoIntegral_sq_of_isProgressive hB hBF hInd hW s (hW2 s)
  have hr := lintegral_itoIntegral_sq_of_isProgressive hB hBF hInd hW r (hW2 r)
  simp only [Pi.sub_apply, add_sub_cancel] at hpy
  rw [hs, hr, hsplit] at hpy
  exact (ENNReal.add_right_inj (hW2 r)).1 hpy.symm

/-- One short step of the uniqueness argument. -/
private lemma backward_step (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) {D W : ℝ≥0 → Ω → ℝ} (hD : IsProgressive F D) (hW : IsProgressive F W) {T : ℝ≥0}
    (hD2 : ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) T, ‖D u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hW2 : ∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖W u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    {δ : ℝ → Ω → ℝ} {L : ℝ}
    (hδ : ∀ ω, ∀ s ∈ Ioc (0 : ℝ) T, |δ s ω| ≤ L * (|D s.toNNReal ω| + |W s.toNNReal ω|))
    {t S : ℝ≥0} (htS : t ≤ S) (hST : S ≤ T) (h1 : (S : ℝ) - t ≤ 1)
    (h2 : 2 * L ^ 2 * ((S : ℝ) - t) ≤ 1 / 2)
    (heq : ∀ r, t ≤ r → r ≤ S → ∀ᵐ ω ∂P, D r ω = (∫ s in (r : ℝ)..S, δ s ω) -
      (itoIntegral P F B W S ω - itoIntegral P F B W r ω)) : D t =ᵐ[P] 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hM := martingale_itoIntegral_of_isProgressive hB hBF hInd hW hW2
  have hL := fun t ↦ memLp_itoIntegral P F B W t
  have hDm := IsProgressive.measurable_toNNReal hD
  have hWm := IsProgressive.measurable_toNNReal hW
  set e : ℝ≥0∞ := ∫⁻ ω, (∫⁻ u in Ioc (t : ℝ) S, ‖D u.toNNReal ω‖ₑ ^ 2) ∂P with he
  have hsub : ∀ {r : ℝ≥0}, t ≤ r → Ioc (r : ℝ) S ⊆ Ioc (t : ℝ) S := fun h ↦
    Ioc_subset_Ioc_left (NNReal.coe_le_coe.2 h)
  have hsubT : Ioc (t : ℝ) S ⊆ Ioc (0 : ℝ) T :=
    Ioc_subset_Ioc t.coe_nonneg (NNReal.coe_le_coe.2 hST)
  have hefin : e ≠ ∞ := ne_top_of_le_ne_top hD2
    (lintegral_mono fun ω ↦ lintegral_mono_set hsubT)
  -- the pointwise-in-time estimate
  have hkey : ∀ r, t ≤ r → r ≤ S → ∫⁻ ω, ‖D r ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (1 / 2) * e := by
    intro r htr hrS
    set w : ℝ≥0∞ := ∫⁻ ω, (∫⁻ u in Ioc (r : ℝ) S, ‖W u.toNNReal ω‖ₑ ^ 2) ∂P with hw
    have hwfin : w ≠ ∞ := ne_top_of_le_ne_top (hW2 S) (lintegral_mono fun ω ↦
      lintegral_mono_set (Ioc_subset_Ioc_left r.coe_nonneg))
    set I : Ω → ℝ := fun ω ↦ itoIntegral P F B W S ω - itoIntegral P F B W r ω with hI
    have hIL : MemLp I 2 P := (hL S).sub (hL r)
    have hDrm : Measurable[F r] (D r) := hD.adapted r
    have hbound : ∫⁻ ω, ‖D r ω + I ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (1 / 2) * (e + w) := by
      calc ∫⁻ ω, ‖D r ω + I ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖∫ s in (r : ℝ)..S, δ s ω‖ₑ ^ 2 ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [heq r htr hrS] with ω hω
            rw [hω]
            simp only [hI, sub_add_cancel]
        _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * L ^ 2 * ((S : ℝ) - r)) *
              ((∫⁻ v in Ioc (r : ℝ) S, ‖D v.toNNReal ω‖ₑ ^ 2) +
                ∫⁻ v in Ioc (r : ℝ) S, ‖W v.toNNReal ω‖ₑ ^ 2) ∂P := by
            refine lintegral_mono fun ω ↦ sq_integral_le (d := fun v ↦ D v.toNNReal ω)
              (w := fun v ↦ W v.toNNReal ω) (hDm.comp measurable_prodMk_right)
              (hWm.comp measurable_prodMk_right) (NNReal.coe_le_coe.2 hrS) fun v hv ↦
                hδ ω v (hsubT (hsub htr hv))
        _ ≤ ENNReal.ofReal (1 / 2) * (e + w) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left (hDm.eNorm.pow_const 2).lintegral_prod_left']
            gcongr
            · refine le_trans ?_ h2
              have : (t : ℝ) ≤ r := NNReal.coe_le_coe.2 htr
              gcongr
            · exact lintegral_mono fun ω ↦ lintegral_mono_set (hsub htr)
    have hsumL : MemLp (fun ω ↦ D r ω + I ω) 2 P := by
      have hm : AEStronglyMeasurable (fun ω ↦ D r ω + I ω) P :=
        ((hDrm.mono (F.le r) le_rfl).aestronglyMeasurable).add hIL.aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
      refine lt_of_eq_of_lt (lintegral_congr fun ω ↦ ?_) (hbound.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hefin.lt_top,
          hwfin.lt_top⟩)))
      exact eNorm_pow _ _
    have hDL : MemLp (D r) 2 P := by
      have := hsumL.sub hIL
      refine this.ae_eq (Eventually.of_forall fun ω ↦ ?_)
      simp
    have horth := integral_mul_eq_zero (F.le r) hDrm.stronglyMeasurable hDL hIL
      (martingale_increment hM hrS)
    rw [lintegral_sq_add hDL hIL horth, isometry_increment hB hBF hInd hW hW2 hrS] at hbound
    refine ENNReal.le_of_add_le_add_right hwfin (hbound.trans ?_)
    rw [mul_add]
    gcongr
    calc ENNReal.ofReal (1 / 2) * w ≤ 1 * w := by
          gcongr
          exact ENNReal.ofReal_le_one.2 (by norm_num)
      _ = w := one_mul w
  -- integrate in time
  have hle : e ≤ ENNReal.ofReal (1 / 2) * e := by
    calc e = ∫⁻ u in Ioc (t : ℝ) S, (∫⁻ ω, ‖D u.toNNReal ω‖ₑ ^ 2 ∂P) := by
          rw [he]
          exact lintegral_lintegral_swap
            ((hDm.comp measurable_swap).eNorm.pow_const 2).aemeasurable
      _ ≤ ∫⁻ _ in Ioc (t : ℝ) S, ENNReal.ofReal (1 / 2) * e :=
          setLIntegral_mono' measurableSet_Ioc fun u hu ↦
            hkey _ (NNReal.le_toNNReal_of_coe_le hu.1.le) (Real.toNNReal_le_iff_le_coe.2 hu.2)
      _ = ENNReal.ofReal (1 / 2) * e * ENNReal.ofReal ((S : ℝ) - t) := by
          simp [Real.volume_Ioc]
      _ ≤ ENNReal.ofReal (1 / 2) * e * 1 := by
          gcongr
          exact ENNReal.ofReal_le_one.2 h1
      _ = _ := mul_one _
  have he0 : e = 0 := by
    by_contra hne
    have : ENNReal.ofReal (1 / 2) * e < 1 * e := by
      refine ENNReal.mul_lt_mul_left hne hefin ?_
      exact ENNReal.ofReal_lt_one.2 (by norm_num)
    rw [one_mul] at this
    exact absurd hle (not_le.2 this)
  have h0 := hkey t le_rfl htS
  rw [he0, mul_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff'
    (((hD.adapted t).mono (F.le t) le_rfl).eNorm.pow_const 2).aemeasurable] at h0
  filter_upwards [h0] with ω hω
  simpa using hω

/-- A linearised backward equation with zero terminal value has first component almost surely zero
at each time `t ≤ T`. -/
private lemma backward_unique (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) {D W : ℝ≥0 → Ω → ℝ} (hD : IsProgressive F D) (hW : IsProgressive F W) {T : ℝ≥0}
    (hD2 : ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) T, ‖D u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hW2 : ∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖W u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    {δ : ℝ → Ω → ℝ} {L : ℝ}
    (hδ : ∀ ω, ∀ s ∈ Ioc (0 : ℝ) T, |δ s ω| ≤ L * (|D s.toNNReal ω| + |W s.toNNReal ω|))
    (hδi : ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ δ s ω) volume 0 T)
    (heq : ∀ t ≤ T, ∀ᵐ ω ∂P, D t ω = (∫ s in (t : ℝ)..T, δ s ω) -
      (itoIntegral P F B W T ω - itoIntegral P F B W t ω)) :
    ∀ t ≤ T, D t =ᵐ[P] 0 := by
  set h : ℝ≥0 := (4 * L ^ 2 + 1).toNNReal⁻¹ with hh
  have hpos : (0 : ℝ) < 4 * L ^ 2 + 1 := by positivity
  have hc : (h : ℝ) = (4 * L ^ 2 + 1)⁻¹ := by
    rw [hh, NNReal.coe_inv, Real.coe_toNNReal _ hpos.le]
  have hh0 : 0 < h := by
    rw [← NNReal.coe_pos, hc]
    positivity
  have hh1 : (h : ℝ) ≤ 1 := by
    rw [hc]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg L])
  have hh2 : 2 * L ^ 2 * (h : ℝ) ≤ 1 / 2 := by
    rw [hc, ← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  have hstep : ∀ m : ℕ, ∀ t ≤ T, T ≤ t + m * h → D t =ᵐ[P] 0 := by
    intro m
    induction m with
    | zero =>
      intro t ht hT
      obtain rfl : t = T := le_antisymm ht (by simpa using hT)
      filter_upwards [heq t le_rfl] with ω hω
      simpa using hω
    | succ m ih =>
      intro t ht hT
      set S : ℝ≥0 := min T (t + h) with hS
      have htS : t ≤ S := le_min ht le_self_add
      have hST : S ≤ T := min_le_left _ _
      have hS0 := ih S hST (by
        rcases min_cases T (t + h) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [hS, h1]
          exact le_self_add
        · rw [hS, h1]
          calc T ≤ t + (m + 1 : ℕ) * h := hT
            _ = t + h + m * h := by push_cast; ring)
      have hSt : (S : ℝ) - t ≤ h := by
        have : S ≤ t + h := min_le_right _ _
        have := NNReal.coe_le_coe.2 this
        push_cast at this
        linarith
      refine backward_step hB hBF hInd hD hW hD2 hW2 hδ htS hST (hSt.trans hh1) (le_trans (by
        gcongr) hh2) fun r htr hrS ↦ ?_
      filter_upwards [heq r (hrS.trans hST), heq S hST, hS0, hδi] with ω h1 h2 h3 h4
      have hsub : ∀ {a b : ℝ≥0}, a ≤ T → b ≤ T →
          IntervalIntegrable (fun s ↦ δ s ω) volume a b := fun ha hb ↦ by
        refine h4.mono_set ?_
        rw [uIcc_of_le T.coe_nonneg]
        exact uIcc_subset_Icc ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 ha⟩
          ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hb⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hsub (hrS.trans hST) hST) (hsub hST le_rfl)
      rw [h3] at h2
      simp only [Pi.zero_apply] at h2
      rw [h1, ← hadd]
      linarith
  intro t ht
  obtain ⟨m, hm⟩ := exists_nat_ge (T / h)
  refine hstep m t ht ?_
  rw [div_le_iff₀ hh0] at hm
  exact hm.trans le_add_self

/-! ### Energies, restriction and linearity -/

private lemma energy_le_of_abs_le [IsFiniteMeasure P] {X V : ℝ≥0 → Ω → ℝ}
    (hX : IsProgressive F X) {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (t : ℝ≥0)
    (hX2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ‖X s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hV : ∀ s ω, |V s ω| ≤ |g (X s ω)|) :
    ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ‖V s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
  have h := integrandDist_comp_zero_ne_top (P := P) hX hg t
    (by simpa only [integrandDist, sub_zero] using hX2)
  simp only [integrandDist, sub_zero] at h
  refine ne_top_of_le_ne_top h (lintegral_mono fun ω ↦ lintegral_mono fun s ↦
    pow_le_pow_left' ?_ 2)
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hV _ _)

private lemma energy_sub_ne_top {H K : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H)
    (hK : IsProgressive F K) (t : ℝ≥0)
    (hH2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ‖H s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hK2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ‖K s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) :
    ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ‖(H - K) s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
  have h := integrandDist_le (P := P) (IsProgressive.measurable_toNNReal hH)
    (IsProgressive.measurable_toNNReal hK) (Z := fun _ _ ↦ 0) measurable_const t
  simp only [integrandDist, sub_zero] at h
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hH2,
    ENNReal.mul_ne_top (by norm_num) hK2⟩) h

private lemma energy_mono {H : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hH2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ‖H s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) :
    ∫⁻ ω, (∫⁻ r in Ioc (0 : ℝ) s, ‖H r.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ :=
  ne_top_of_le_ne_top hH2 (lintegral_mono fun _ ↦
    lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 hst)))

private lemma progressive_restrictIoc {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H) (T : ℝ≥0) :
    IsProgressive F (restrictIoc H T) := fun i ↦
  (hH i).indicator (s := (fun p : Iic i × Ω ↦ (p.1 : ℝ≥0)) ⁻¹' Ioc 0 T)
    (measurableSet_Ioc.preimage (measurable_subtype_coe.comp measurable_fst))

private lemma toNNReal_mem {s : ℝ} {T : ℝ≥0} (hs : s ∈ Ioc (0 : ℝ) T) :
    s.toNNReal ∈ Ioc 0 T :=
  ⟨Real.toNNReal_pos.2 hs.1, Real.toNNReal_le_iff_le_coe.2 hs.2⟩

private lemma energy_restrictIoc {H : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hH2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T, ‖H s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) (t : ℝ≥0) :
    ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ‖restrictIoc H T s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
  refine ne_top_of_le_ne_top hH2 (lintegral_mono fun ω ↦ ?_)
  simp only
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun s ↦ ?_
  by_cases hs : s ∈ Ioc (0 : ℝ) t
  · rw [indicator_of_mem hs]
    by_cases hsT : s ∈ Ioc (0 : ℝ) T
    · rw [indicator_of_mem hsT, restrictIoc, indicator_of_mem (toNNReal_mem hsT)]
    · have : s.toNNReal ∉ Ioc 0 T := fun h ↦ hsT ⟨hs.1, Real.toNNReal_le_iff_le_coe.1 h.2⟩
      rw [restrictIoc, indicator_of_notMem this]
      simp
  · rw [indicator_of_notMem hs]
    exact zero_le

private lemma itoIntegral_restrict_sub (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) {H K : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H) (hK : IsProgressive F K) {t T : ℝ≥0}
    (htT : t ≤ T) (hH2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ‖H s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hK2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ‖K s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) :
    itoIntegral P F B (restrictIoc (H - K) T) t =ᵐ[P]
      fun ω ↦ itoIntegral P F B H t ω - itoIntegral P F B K t ω := by
  have hloc : itoIntegralL2 P F B (restrictIoc (H - K) T) t = itoIntegralL2 P F B (H - K) t :=
    itoIntegralL2_congr hB hBF hInd fun s hs ω ↦
      indicator_of_mem (Ioc_subset_Ioc_right htT hs) _
  have hnp : IsProgressive F ((-1 : ℝ) • K) := fun i ↦ (hK i).const_mul (-1)
  have hn2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ‖((-1 : ℝ) • K) s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
    simpa using hK2
  have hadd := itoIntegral_add_of_isPreBrownianReal hB hBF hInd hH hnp t hH2 hn2
  have hsmul := itoIntegral_smul_of_isPreBrownianReal hB hBF hInd hK (-1) t hK2
  have hfun : H - K = H + (-1 : ℝ) • K := by
    ext s ω
    simp [sub_eq_add_neg]
  filter_upwards [itoIntegral_ae_eq P F B (restrictIoc (H - K) T) t,
    itoIntegral_ae_eq P F B (H - K) t, hadd, hsmul] with ω h1 h2 h3 h4
  rw [h1, hloc, ← h2, hfun, h3, h4]
  ring

/-- Two solutions of a backward equation have almost surely equal first components at each `t ≤ T`,
when the drift of the second one is continuous in time and equals minus the generator along that
solution. -/
private lemma solution_unique (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) {X Y Z U V : ℝ≥0 → Ω → ℝ} (hY : IsProgressive F Y) (hZ : IsProgressive F Z)
    (hU : IsProgressive F U) (hV : IsProgressive F V) {T : ℝ≥0}
    (hY2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T, ‖Y s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hZ2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T, ‖Z s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hU2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T, ‖U s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hV2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T, ‖V s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    {f : ℝ → ℝ → ℝ → ℝ} {L : ℝ}
    (hf : ∀ x x' y y' z z', |f x y z - f x' y' z'| ≤ L * (|x - x'| + |y - y'| + |z - z'|))
    (hgi : ∀ᵐ ω ∂P, IntervalIntegrable
      (fun s : ℝ ↦ f (X s.toNNReal ω) (Y s.toNNReal ω) (Z s.toNNReal ω)) volume 0 T)
    {q : ℝ → Ω → ℝ} (hqc : ∀ ω, Continuous fun s ↦ q s ω)
    (hqf : ∀ ω, ∀ s ∈ Icc (0 : ℝ) T,
      f (X s.toNNReal ω) (U s.toNNReal ω) (V s.toNNReal ω) = -q s ω)
    (hYeq : ∀ t ≤ T, ∀ᵐ ω ∂P, Y t ω = U T ω +
      (∫ s in (t : ℝ)..T, f (X s.toNNReal ω) (Y s.toNNReal ω) (Z s.toNNReal ω)) -
        (itoIntegral P F B Z T ω - itoIntegral P F B Z t ω))
    (hUeq : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, U t ω - U 0 ω =
      itoIntegral P F B V t ω + ∫ s in (0 : ℝ)..t, q s ω) :
    ∀ t ≤ T, ∀ᵐ ω ∂P, Y t ω = U t ω := by
  have hδq : ∀ ω, ∀ s ∈ Icc (0 : ℝ) T,
      f (X s.toNNReal ω) (Y s.toNNReal ω) (Z s.toNNReal ω) + q s ω =
        f (X s.toNNReal ω) (Y s.toNNReal ω) (Z s.toNNReal ω) -
          f (X s.toNNReal ω) (U s.toNNReal ω) (V s.toNNReal ω) := fun ω s hs ↦ by
    rw [hqf ω s hs, sub_neg_eq_add]
  have hzero := backward_unique hB hBF hInd (D := Y - U) (W := restrictIoc (Z - V) T) (hY.sub hU)
    (progressive_restrictIoc (hZ.sub hV) T) (energy_sub_ne_top hY hU T hY2 hU2)
    (energy_restrictIoc (energy_sub_ne_top hZ hV T hZ2 hV2))
    (δ := fun s ω ↦ f (X s.toNNReal ω) (Y s.toNNReal ω) (Z s.toNNReal ω) -
      f (X s.toNNReal ω) (U s.toNNReal ω) (V s.toNNReal ω)) (L := L) ?_ ?_ ?_
  · intro t ht
    filter_upwards [hzero t ht] with ω hω
    simpa [sub_eq_zero] using hω
  · intro ω s hs
    refine (hf _ _ _ _ _ _).trans (le_of_eq ?_)
    rw [restrictIoc, indicator_of_mem (toNNReal_mem hs), sub_self, abs_zero, zero_add]
    rfl
  · filter_upwards [hgi] with ω hω
    refine (hω.add ((hqc ω).intervalIntegrable 0 T)).congr fun s hs ↦ ?_
    rw [uIoc_of_le T.coe_nonneg] at hs
    exact hδq ω s (Ioc_subset_Icc_self hs)
  · intro t ht
    filter_upwards [hYeq t ht, hUeq T, hUeq t, hgi,
      itoIntegral_restrict_sub hB hBF hInd hZ hV le_rfl hZ2 hV2,
      itoIntegral_restrict_sub hB hBF hInd hZ hV ht (energy_mono ht hZ2) (energy_mono ht hV2)]
      with ω h1 h2 h3 h4 h5 h6
    have ht' : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
    have hsub : uIcc (t : ℝ) T ⊆ uIcc (0 : ℝ) T := by
      rw [uIcc_of_le ht', uIcc_of_le T.coe_nonneg]
      exact Icc_subset_Icc_left t.coe_nonneg
    have hint : (∫ s in (t : ℝ)..T, (f (X s.toNNReal ω) (Y s.toNNReal ω) (Z s.toNNReal ω) -
        f (X s.toNNReal ω) (U s.toNNReal ω) (V s.toNNReal ω))) =
        (∫ s in (t : ℝ)..T, f (X s.toNNReal ω) (Y s.toNNReal ω) (Z s.toNNReal ω)) +
          ∫ s in (t : ℝ)..T, q s ω := by
      rw [← intervalIntegral.integral_add (h4.mono_set hsub) ((hqc ω).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun s hs ↦ (hδq ω s ?_).symm
      rw [uIcc_of_le ht'] at hs
      exact ⟨t.coe_nonneg.trans hs.1, hs.2⟩
    have hdiff := intervalIntegral.integral_interval_sub_left (μ := volume)
      ((hqc ω).intervalIntegrable 0 T) ((hqc ω).intervalIntegrable 0 t)
    rw [h5, h6, hint, ← hdiff, Pi.sub_apply, Pi.sub_apply, h1]
    linarith

/-- The pair `(u(s, X_s), ∂ₓu(s, X_s) σ(X_s))` is progressive and square integrable. -/
private lemma candidate_mem [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXF : Adapted F X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) {T : ℝ≥0}
    (hX2 : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T, ‖X s.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) {u ux : ℝ → ℝ → ℝ} (cu : Continuous fun p : ℝ × ℝ ↦ u p.1 p.2)
    (cux : Continuous fun p : ℝ × ℝ ↦ ux p.1 p.2) {Cx Cg : ℝ} (hCx : ∀ t y, |ux t y| ≤ Cx)
    (hCg : ∀ t y, |u t y| ≤ Cg * (1 + |y|)) :
    (IsProgressive F fun s ω ↦ u s (X s ω)) ∧
    (IsProgressive F fun s ω ↦ ux s (X s ω) * σ (X s ω)) ∧
    ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T, ‖u (s.toNNReal : ℝ) (X s.toNNReal ω)‖ₑ ^ 2) ∂P ≠ ∞ ∧
    ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T,
      ‖ux (s.toNNReal : ℝ) (X s.toNNReal ω) * σ (X s.toNNReal ω)‖ₑ ^ 2) ∂P ≠ ∞ := by
  have hXp := progressive_of_continuous hXF hXc
  refine ⟨progressive_of_continuous
    (fun s ↦ (cu.comp (continuous_const.prodMk continuous_id)).measurable.comp (hXF s))
    fun ω ↦ cu.comp (NNReal.continuous_coe.prodMk (hXc ω)), progressive_of_continuous
    (fun s ↦ ((cux.comp (continuous_const.prodMk continuous_id)).measurable.comp (hXF s)).mul
      (hσ.continuous.measurable.comp (hXF s))) fun ω ↦
        (cux.comp (NNReal.continuous_coe.prodMk (hXc ω))).mul (hσ.continuous.comp (hXc ω)), ?_, ?_⟩
  · refine energy_le_of_abs_le (V := fun s ω ↦ u s (X s ω)) (g := fun y ↦ Cg * (1 + |y|))
      (K := ‖Cg‖₊) hXp (LipschitzWith.of_dist_le_mul fun y y' ↦ ?_) T hX2
      fun s ω ↦ (hCg _ _).trans (le_abs_self _)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, add_sub_add_left_eq_sub, coe_nnNorm,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y y') (abs_nonneg _)
  · refine energy_le_of_abs_le (V := fun s ω ↦ ux s (X s ω) * σ (X s ω)) (g := fun y ↦ Cx * σ y)
      (K := ‖Cx‖₊ * K) hXp (LipschitzWith.of_dist_le_mul fun y y' ↦ ?_) T hX2 fun s ω ↦ ?_
    · rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hσ.dist_le_mul y y') (abs_nonneg _)
    · rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hCx _ _).trans (le_abs_self _)) (abs_nonneg _)

end Auxiliary

/-! ### The theorem -/

set_option linter.unusedVariables false in
/-- **Nonlinear Feynman–Kac formula, classical case** (Peng 1991; Pardoux–Peng 1992). Let
`b, σ, φ : ℝ → ℝ` be Lipschitz, `f(x, y, z)` Lipschitz on `ℝ³`, and let `X` solve the SDE
`X_t = x + ∫_0^t σ(X_s) dB_s + ∫_0^t b(X_s) ds` (in the solution class of
`MathlibExt.Probability.LipschitzSDEWanted.sde_lipschitz_existsUnique`). Suppose that
`u(t, x)` is `C²` with bounded `∂ₓu` and linear growth, and solves the quasilinear parabolic PDE
`∂ₜu + b ∂ₓu + ½ σ² ∂ₓ²u + f(x, u, σ ∂ₓu) = 0` on `[0, T] × ℝ` with `u(T, ·) = φ`. Then every
solution `(Y, Z)` of the Markovian BSDE with generator `f(X_t, y, z)` and terminal value
`φ(X_T)` satisfies `Y_t = u(t, X_t)` almost surely for each `t ∈ [0, T]`; in particular
`Y_0 = u(0, x)`. S. Peng, Proc. ICM 2010, Vol. I, Theorem 1.3 (stated there for the viscosity
solution) and the paragraph after it, which records Peng's (1991) proof when the PDE (1.11) has a
classical solution. -/
public theorem bsde_feynmanKac_of_classical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBcont : ∀ ω, Continuous fun t ↦ B t ω)
    (hF : IsAugmentedBrownianFiltration P F B) {b σ φ : ℝ → ℝ} {K : ℝ≥0}
    (hb : LipschitzWith K b) (hσ : LipschitzWith K σ) (hφ : LipschitzWith K φ)
    {f : ℝ → ℝ → ℝ → ℝ} {μ : ℝ}
    (hf : ∀ x x' y y' z z', |f x y z - f x' y' z'| ≤ μ * (|x - x'| + |y - y'| + |z - z'|))
    {T : ℝ≥0} {x : ℝ} {X : ℝ≥0 → Ω → ℝ} (hXF : Adapted F X)
    (hXcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hX2 : ∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖X u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hX : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = x + itoIntegral P F B (fun u ω ↦ σ (X u ω)) t ω +
      ∫ u in (0 : ℝ)..t, b (X u.toNNReal ω))
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ u p.1 p.2)
    (hux : ∃ C : ℝ, ∀ t y, |deriv (u t) y| ≤ C) (hgrowth : ∃ C : ℝ, ∀ t y, |u t y| ≤ C * (1 + |y|))
    (hpde : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y, deriv (fun s ↦ u s y) t + b y * deriv (u t) y +
      σ y ^ 2 / 2 * deriv (deriv (u t)) y + f y (u t y) (σ y * deriv (u t) y) = 0)
    (hterm : ∀ y, u T y = φ y) {Y Z : ℝ≥0 → Ω → ℝ}
    (hYZ : IsBSDESolution P F B T (fun t ω y z ↦ f (X t ω) y z) (fun ω ↦ φ (X T ω)) Y Z) :
    ∀ t ≤ T, ∀ᵐ ω ∂P, Y t ω = u t (X t ω)
    := by
  have hPB := hB.toIsPreBrownianReal
  have hBF := augmented_adapted hF
  have hInd := augmented_indep hPB hF
  obtain ⟨Cx, hCx⟩ := hux
  obtain ⟨Cg, hCg⟩ := hgrowth
  obtain ⟨hYp, hZp, hY2, hZ2, hgi, hYeq⟩ := hYZ
  obtain ⟨-, -, -, cut, cux, cuxx⟩ := partials hu
  obtain ⟨hUp, hVp, hU2, hV2⟩ := candidate_mem hXF hXcont (hX2 T) hσ hu.continuous cux hCx hCg
  -- Itô's formula for `u(t, X_t)`
  have hito := ito_process hPB hBF hInd (H := fun s ω ↦ σ (X s ω)) (β := fun s ω ↦ b (X s ω))
    (fun s ↦ hσ.continuous.measurable.comp (hXF s)) (fun ω ↦ hσ.continuous.comp (hXcont ω))
    (fun t ↦ energy_le_of_abs_le (progressive_of_continuous hXF hXcont) hσ t (hX2 t)
      fun _ _ ↦ le_rfl)
    (fun ω ↦ hb.continuous.comp (hXcont ω)) hXF hXcont hX hu hCx
  refine solution_unique hPB hBF hInd (X := X) hYp hZp hUp hVp hY2 hZ2 hU2 hV2 hf hgi
    (q := fun s ω ↦ deriv (fun r ↦ u r (X s.toNNReal ω)) s +
      b (X s.toNNReal ω) * deriv (u s) (X s.toNNReal ω) +
        σ (X s.toNNReal ω) ^ 2 / 2 * deriv (deriv (u s)) (X s.toNNReal ω)) ?_ ?_ ?_ ?_
  · intro ω
    have hw : Continuous fun s : ℝ ↦ X s.toNNReal ω := (hXcont ω).comp continuous_real_toNNReal
    have hp : Continuous fun s : ℝ ↦ (s, X s.toNNReal ω) := continuous_id.prodMk hw
    exact ((cut.comp hp).add ((hb.continuous.comp hw).mul (cux.comp hp))).add
      ((((hσ.continuous.comp hw).pow 2).div_const 2).mul (cuxx.comp hp))
  · intro ω s hs
    have h := hpde s hs (X s.toNNReal ω)
    simp only [Real.coe_toNNReal s hs.1]
    rw [mul_comm (deriv (u s) (X s.toNNReal ω)) (σ (X s.toNNReal ω))]
    linarith
  · intro t ht
    filter_upwards [hYeq t ht] with ω hω
    rw [hterm]
    exact hω
  · intro t
    filter_upwards [hito t] with ω hω
    rw [NNReal.coe_zero]
    exact hω

end MathlibExt.Probability.BSDEWanted
