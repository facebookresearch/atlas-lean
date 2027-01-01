/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Second-order Taylor sums along a path in an interval

For `f` with derivatives `f1`, `f2` on `[c, d]`, `f2` continuous there, a continuous path `w`
with values in `[c, d]` on `[0, t]`, and uniform partitions along which the quadratic sums stay
bounded, `f (w t) - f (w 0)` minus the second-order Taylor sums tends to `0`
(`tendsto_taylor_sum_sub_of_mem`). For continuous functions `φ` and `ψ`, the left-point sums
`∑_k φ(t_k) ∫_{t_k}^{t_{k+1}} ψ` converge to `∫_0^t φ ψ` (`tendsto_sum_mul_integral`).

The two proofs, with the lemmas on partitions they use, closely follow those of
`tendsto_taylor_sum_sub` and `tendsto_sum_riemann_uniform` in `MathlibExt.Probability.ItoFormula`,
which treat an `f` that is twice continuously differentiable on `ℝ`, and the case `ψ = 1`.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

theorem partition_mem {t : ℝ} (ht : 0 ≤ t) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    t * k / n ∈ Set.Icc (0 : ℝ) t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  constructor
  · positivity
  · exact (div_le_iff₀ hn').2 (mul_le_mul_of_nonneg_left hk' ht)

theorem partition_step {t : ℝ} {n k : ℕ} : t * (k + 1) / n - t * k / n = t / n := by ring

private theorem compact_modulus_on {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Set.Icc a b))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |x - y| < δ → |g x - g y| < ε := by
  simpa only [Real.dist_eq] using
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε hε

private theorem eventually_partition_close {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, 0 < ns j ∧ ∀ k < ns j, |g (t * (k + 1) / ns j) - g (t * k / ns j)| < ε := by
  obtain ⟨δ, hδ, hmod⟩ := compact_modulus_on hg.continuousOn hε (a := 0) (b := t)
  have hmesh := (tendsto_const_div_atTop_nhds_zero_nat t).comp hns
  filter_upwards [hns.eventually (eventually_gt_atTop 0),
    hmesh.eventually (gt_mem_nhds hδ)] with j hn hj
  refine ⟨hn, fun k hk => ?_⟩
  have hnext : t * ((k : ℝ) + 1) / ns j ∈ Set.Icc (0 : ℝ) t := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using
      partition_mem ht hn (Nat.succ_le_of_lt hk)
  apply hmod _ hnext _ (partition_mem ht hn hk.le)
  rw [partition_step, abs_of_nonneg (by positivity)]
  exact hj

/-- The second-order Taylor error on a segment in `[c, d]` along which the second derivative
differs from its value at `x` by at most `η`. -/
private theorem taylor_error_bound_of_mem {f f1 f2 : ℝ → ℝ} {c d : ℝ}
    (hf : ∀ x ∈ Set.Icc c d, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x ∈ Set.Icc c d, HasDerivAt f1 (f2 x) x) {x y η : ℝ} (hx : x ∈ Set.Icc c d)
    (hy : y ∈ Set.Icc c d) (hη : 0 ≤ η)
    (hD : ∀ z ∈ Set.uIcc x y, |f2 z - f2 x| ≤ η) :
    |f y - f x - (f1 x * (y - x) + (1 / 2) * f2 x * (y - x) ^ 2)| ≤ η * (y - x) ^ 2 := by
  have hseg : Set.uIcc x y ⊆ Set.Icc c d := Set.uIcc_subset_Icc hx hy
  set g : ℝ → ℝ := fun z ↦ f z - f x - (f1 x * (z - x) + (1 / 2) * f2 x * (z - x) ^ 2)
  set g1 : ℝ → ℝ := fun z ↦ f1 z - f1 x - f2 x * (z - x)
  have hg : ∀ z ∈ Set.uIcc x y, HasDerivWithinAt g (g1 z) (Set.uIcc x y) z := by
    intro z hz
    have h1 := hf z (hseg hz)
    have h2 : HasDerivAt (fun z : ℝ ↦ f1 x * (z - x) + (1 / 2) * f2 x * (z - x) ^ 2)
        (f1 x + f2 x * (z - x)) z := by
      have hs : HasDerivAt (fun z : ℝ ↦ z - x) 1 z := (hasDerivAt_id z).sub_const x
      have := (hs.const_mul (f1 x)).add ((hs.pow 2).const_mul ((1 / 2) * f2 x))
      convert this using 1
      simp only [mul_one, Nat.cast_ofNat]
      ring
    have h3 := (h1.sub_const (f x)).sub h2
    convert h3.hasDerivWithinAt using 1
    simp only [g1]
    ring
  have hg1 : ∀ z ∈ Set.uIcc x y, HasDerivWithinAt g1 (f2 z - f2 x) (Set.uIcc x y) z := by
    intro z hz
    have h1 := hf1 z (hseg hz)
    have hs : HasDerivAt (fun z : ℝ ↦ f2 x * (z - x)) (f2 x * 1) z :=
      ((hasDerivAt_id z).sub_const x).const_mul (f2 x)
    have h3 := (h1.sub_const (f1 x)).sub hs
    convert h3.hasDerivWithinAt using 1
    ring
  have hconv : Convex ℝ (Set.uIcc x y) := convex_uIcc x y
  have hxmem : x ∈ Set.uIcc x y := Set.left_mem_uIcc
  have hymem : y ∈ Set.uIcc x y := Set.right_mem_uIcc
  -- first derivative bound
  have hb1 : ∀ z ∈ Set.uIcc x y, ‖g1 z‖ ≤ η * |y - x| := by
    intro z hz
    have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hg1
      (fun w hw ↦ by simpa only [Real.norm_eq_abs] using hD w hw) hxmem hz
    have hg1x : g1 x = 0 := by simp [g1]
    rw [hg1x, sub_zero] at h
    calc ‖g1 z‖ ≤ η * ‖z - x‖ := h
      _ ≤ η * |y - x| := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hz) hη
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb1 hxmem hymem
  have hgx : g x = 0 := by simp [g]
  rw [hgx, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc |g y| ≤ η * |y - x| * |y - x| := h
    _ = η * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **Second-order Taylor sums along a path in an interval.** Let `f` have derivatives `f1` and
`f2` on `[c, d]`, with `f2` continuous there, and let the continuous path `w` stay in `[c, d]` on
`[0, t]`, `t ≥ 0`. Along uniform partitions with `ns j → ∞` cells and bounded quadratic sums of `w`,
`f (w t) - f (w 0)` minus the second-order Taylor sums tends to `0`. -/
theorem tendsto_taylor_sum_sub_of_mem {f f1 f2 : ℝ → ℝ} {c d : ℝ}
    (hf : ∀ x ∈ Set.Icc c d, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x ∈ Set.Icc c d, HasDerivAt f1 (f2 x) x) (hf2 : ContinuousOn f2 (Set.Icc c d))
    {w : ℝ → ℝ} (hw : Continuous w) {t : ℝ} (ht : 0 ≤ t)
    (hwc : ∀ s ∈ Set.Icc (0 : ℝ) t, w s ∈ Set.Icc c d) {ns : ℕ → ℕ}
    (hns : Tendsto ns atTop atTop) {M : ℝ}
    (hM : ∀ j, ∑ k ∈ Finset.range (ns j), (w (t * (k + 1) / ns j) - w (t * k / ns j)) ^ 2 ≤ M) :
    Tendsto (fun j ↦ f (w t) - f (w 0) - ∑ k ∈ Finset.range (ns j),
      (f1 (w (t * k / ns j)) * (w (t * (k + 1) / ns j) - w (t * k / ns j)) +
        (1 / 2) * f2 (w (t * k / ns j)) *
          (w (t * (k + 1) / ns j) - w (t * k / ns j)) ^ 2)) atTop (𝓝 0) := by
  classical
  have hM0 : 0 ≤ M := (Finset.sum_nonneg (s := Finset.range (ns 0)) fun k _ => sq_nonneg
    (w (t * (k + 1) / ns 0) - w (t * k / ns 0))).trans (hM 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (M + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hmod⟩ := compact_modulus_on hf2 hη
  filter_upwards [eventually_partition_close hw ht hns hδ] with j hj
  obtain ⟨hn, hclose⟩ := hj
  have hn0 : (ns j : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let a : ℕ → ℝ := fun k => w (t * k / ns j)
  let q : ℕ → ℝ := fun k => f1 (a k) * (a (k + 1) - a k) +
    (1 / 2) * f2 (a k) * (a (k + 1) - a k) ^ 2
  have hcell : ∀ k ∈ Finset.range (ns j),
      |f (a (k + 1)) - f (a k) - q k| ≤ η * (a (k + 1) - a k) ^ 2 := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hx : a k ∈ Set.Icc c d := hwc _ (partition_mem ht hn hk'.le)
    have hy : a (k + 1) ∈ Set.Icc c d := by
      have := hwc _ (partition_mem ht hn (Nat.succ_le_of_lt hk'))
      simpa only [a, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using this
    apply taylor_error_bound_of_mem hf hf1 hx hy hη.le
    intro z hz
    have hzk : |z - a k| < δ :=
      (Set.abs_sub_left_of_mem_uIcc hz).trans_lt (by
        simpa only [a, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using hclose k hk')
    exact (hmod z (Set.uIcc_subset_Icc hx hy hz) (a k) hx hzk).le
  have htel : (∑ k ∈ Finset.range (ns j), (f (a (k + 1)) - f (a k))) = f (w t) - f (w 0) := by
    rw [Finset.sum_range_sub (fun k => f (a k))]
    simp [a, mul_div_cancel_right₀ t hn0]
  have hsum : |f (w t) - f (w 0) - ∑ k ∈ Finset.range (ns j), q k| ≤ η * M := by
    rw [← htel, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ Finset.range (ns j), |f (a (k + 1)) - f (a k) - q k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (ns j), η * (a (k + 1) - a k) ^ 2 := Finset.sum_le_sum hcell
      _ = η * ∑ k ∈ Finset.range (ns j), (a (k + 1) - a k) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ η * M := mul_le_mul_of_nonneg_left (by
        simpa only [a, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using hM j) hη.le
  have hηε : η * M < ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by linarith : 0 < M + 1)).2 (by nlinarith)
  simpa only [Real.dist_eq, sub_zero, q, a, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using
    hsum.trans_lt hηε

/-- **Left-point sums.** For continuous functions `φ` and `ψ` and `t ≥ 0`,
`∑_{k < n} φ(t k / n) ∫_{t k / n}^{t (k + 1) / n} ψ → ∫_0^t φ ψ`. -/
theorem tendsto_sum_mul_integral {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
      φ (t * k / n) * ∫ u in (t * k / n)..(t * (k + 1) / n), ψ u) atTop
      (𝓝 (∫ u in (0 : ℝ)..t, φ u * ψ u)) := by
  classical
  obtain ⟨Rψ, hRψ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hψ.continuousOn
  have hR0 : 0 ≤ Rψ := (norm_nonneg _).trans (hRψ 0 ⟨le_rfl, ht⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / ((Rψ + 1) * (t + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hmod⟩ := compact_modulus_on hφ.continuousOn hη (a := 0) (b := t)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat t).eventually (gt_mem_nhds hδ)] with n hn hmesh
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let a : ℕ → ℝ := fun k => t * k / n
  have hlen : ∀ k, a (k + 1) - a k = t / n := by
    intro k
    dsimp [a]
    push_cast
    ring
  have hcell : ∀ k ∈ Finset.range n,
      |φ (a k) * (∫ u in a k..a (k + 1), ψ u) - ∫ u in a k..a (k + 1), φ u * ψ u| ≤
        η * Rψ * (t / n) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have ha : a k ∈ Set.Icc (0 : ℝ) t := partition_mem ht hn hk'.le
    have hb : a (k + 1) ∈ Set.Icc (0 : ℝ) t := by
      have := partition_mem ht hn (Nat.succ_le_of_lt hk')
      simpa only [a, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using this
    have hab : a k ≤ a (k + 1) := by
      have := hlen k
      have : 0 ≤ t / n := by positivity
      linarith
    have heq : (∫ u in a k..a (k + 1), (φ (a k) - φ u) * ψ u) =
        φ (a k) * (∫ u in a k..a (k + 1), ψ u) - ∫ u in a k..a (k + 1), φ u * ψ u := by
      have hi1 : IntervalIntegrable (fun u ↦ φ (a k) * ψ u) MeasureTheory.volume (a k)
          (a (k + 1)) := (hψ.intervalIntegrable _ _).const_mul _
      have hi2 : IntervalIntegrable (fun u ↦ φ u * ψ u) MeasureTheory.volume (a k)
          (a (k + 1)) := (hφ.mul hψ).intervalIntegrable _ _
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    rw [← heq, ← Real.norm_eq_abs]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a k) (b := a (k + 1)) (C := η * Rψ) (f := fun u => (φ (a k) - φ u) * ψ u) ?_
    · simpa only [hlen, abs_of_nonneg (by positivity : 0 ≤ t / (n : ℝ))] using hbound
    intro u hu
    have hu' := Set.uIoc_subset_uIcc hu
    have humem := Set.uIcc_subset_Icc ha hb hu'
    have hudist : |a k - u| < δ := by
      rw [abs_sub_comm]
      refine (Set.abs_sub_left_of_mem_uIcc hu').trans_lt ?_
      rw [hlen, abs_of_nonneg (by positivity)]
      exact hmesh
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hmod _ ha u humem hudist).le (hRψ u humem) (norm_nonneg _) hη.le
  have hint : (∑ k ∈ Finset.range n, ∫ u in a k..a (k + 1), φ u * ψ u) =
      ∫ u in (0 : ℝ)..t, φ u * ψ u := by
    have hii : ∀ k < n, IntervalIntegrable (fun u ↦ φ u * ψ u) MeasureTheory.volume (a k)
        (a (k + 1)) := fun k _ ↦ (hφ.mul hψ).intervalIntegrable _ _
    rw [intervalIntegral.sum_integral_adjacent_intervals hii]
    simp [a, hn0]
  have hsum : |(∑ k ∈ Finset.range n, φ (a k) * ∫ u in a k..a (k + 1), ψ u) -
      ∫ u in (0 : ℝ)..t, φ u * ψ u| ≤ η * Rψ * t := by
    rw [← hint, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ Finset.range n,
          |φ (a k) * (∫ u in a k..a (k + 1), ψ u) - ∫ u in a k..a (k + 1), φ u * ψ u| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, η * Rψ * (t / n) := Finset.sum_le_sum hcell
      _ = η * Rψ * t := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
  have hηε : η * Rψ * t < ε := by
    have h1 : η * Rψ * t ≤ η * ((Rψ + 1) * (t + 1)) := by
      have : Rψ * t ≤ (Rψ + 1) * (t + 1) := by nlinarith
      nlinarith
    have h2 : η * ((Rψ + 1) * (t + 1)) = ε := by
      dsimp [η]
      field_simp
    have h3 : η * Rψ * t < η * ((Rψ + 1) * (t + 1)) := by
      have : Rψ * t < (Rψ + 1) * (t + 1) := by nlinarith
      nlinarith
    linarith
  simpa only [Real.dist_eq, a, Nat.cast_add, Nat.cast_one] using hsum.trans_lt hηε

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
