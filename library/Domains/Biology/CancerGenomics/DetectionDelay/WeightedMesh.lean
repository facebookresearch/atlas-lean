/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.Dyadic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted sums up to moving endpoints

For nonnegative cell weights, use their cumulative sums as an auxiliary grid. When
this grid tracks elapsed time uniformly, one can integrate a fixed continuous function
on each auxiliary interval instead of evaluating it at the original left endpoint.
The error is controlled by uniform continuity and the total weight. This applies to
both squared increments and ordinary time increments on any path with the stated
quadratic variation.
-/

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {T : ℝ≥0} {a b s : ℝ} {j k : ℕ}

/-- The first grid index at or after `s`, using the terminal index when `s > T`. -/
def cut (T : ℝ≥0) (j : ℕ) (s : ℝ) :=
  Nat.find (show ∃ k, s ≤ mesh T j k ∨ k = 2 ^ j from ⟨_, Or.inr rfl⟩)

/-- A cut never exceeds the terminal grid index. -/
theorem cut_le (T : ℝ≥0) (j : ℕ) (s : ℝ) : cut T j s ≤ 2 ^ j :=
  Nat.find_min' _ (Or.inr rfl)

/-- For `s ≤ T`, a point on the mesh precedes the cut exactly when its time is less
than `s`. This includes grid points at the horizon. -/
theorem lt_cut_iff (T : ℝ≥0) (j k : ℕ) (hs : s ≤ T) : k < cut T j s ↔ mesh T j k < s := by
  have h : s ≤ mesh T j (cut T j s) ∨ cut T j s = 2 ^ j :=
    Nat.find_spec (show ∃ k, s ≤ mesh T j k ∨ k = 2 ^ j from ⟨_, Or.inr rfl⟩)
  constructor
  · intro hk
    exact lt_of_not_ge fun he => (Nat.find_min _ hk) (Or.inl he)
  · intro hk
    by_contra! he
    have h' := mesh_mono T j he
    rcases h with h|h
    · exact hk.not_ge (h.trans h')
    · rw [h, mesh_end] at h'
      exact hk.not_ge (hs.trans h')

/-- The cut is monotone in the threshold up to the horizon. -/
theorem cut_mono (T : ℝ≥0) (j : ℕ) (hab : a ≤ b) (hb : b ≤ T) : cut T j a ≤ cut T j b := by
  by_contra! h
  have h' := (lt_cut_iff T j _ (hab.trans hb)).mp h
  exact (lt_irrefl _) ((lt_cut_iff T j _ hb).mpr (h'.trans_le hab))

/-- The cut rounds a time in `[0,T]` up by at most one grid spacing. -/
theorem cut_spec (T : ℝ≥0) (j : ℕ) (hs : s ∈ Icc (0 : ℝ) T) :
    s ≤ mesh T j (cut T j s) ∧ mesh T j (cut T j s) ≤ s + spacing T j := by
  have hlo : s ≤ mesh T j (cut T j s) :=
    le_of_not_gt fun h => (lt_irrefl _) ((lt_cut_iff T j _ hs.2).mpr h)
  refine ⟨hlo, ?_⟩
  cases he : cut T j s with
  | zero => rw [mesh_zero]; exact add_nonneg hs.1 (by unfold spacing; positivity)
  | succ k =>
    have hk := (lt_cut_iff T j k hs.2).mp (by rw [he]; omega)
    rw [mesh_succ]
    exact add_le_add_left hk.le _

/-- The grid time at a cut converges to the threshold in `[0,T]`. -/
theorem cut_tendsto (T : ℝ≥0) (hs : s ∈ Icc (0 : ℝ) T) :
    Tendsto (fun j => mesh T j (cut T j s)) atTop (𝓝 s) := by
  have h := (spacing_tendsto T).const_add s
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => (cut_spec T j hs).1) (fun j => (cut_spec T j hs).2)

/-- The half-open interval of cell indices between the cuts at `a` and `b`. -/
def cells (T : ℝ≥0) (j : ℕ) (a b : ℝ) := Finset.Ico (cut T j a) (cut T j b)

/-- Membership in the index interval for thresholds `a ≤ b ≤ T`. -/
theorem mem_cells (hab : a ≤ b) (hb : b ≤ T) :
    k ∈ cells T j a b ↔ a ≤ mesh T j k ∧ mesh T j k < b := by
  rw [cells, Finset.mem_Ico, ← not_lt, lt_cut_iff T j k (hab.trans hb), not_lt,
    lt_cut_iff T j k hb]

/-- Each cell of a cut interval ends no later than the horizon. -/
theorem cell_le (hk : k ∈ cells T j a b) : k + 1 ≤ 2 ^ j :=
  (Finset.mem_Ico.mp hk).2.trans_le (cut_le T j b)

/-- The sum of a function over `[a,b)` grid cells is the sum over the whole mesh
with an indicator of the left endpoint event, when `a ≤ b ≤ T`. -/
theorem cells_sum (hab : a ≤ b) (hb : b ≤ T) (j : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ cells T j a b, f k = ∑ k ∈ Finset.range (2 ^ j),
      if a ≤ mesh T j k ∧ mesh T j k < b then f k else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  rw [Finset.mem_filter, Finset.mem_range, ← mem_cells hab hb]
  exact ⟨fun h => ⟨cell_le h, h⟩, And.right⟩

/-- For `a ≤ b ≤ T`, `Finset.sum_Ico_sub` telescopes the differences over the cut cells. -/
theorem cells_telescope (hab : a ≤ b) (hb : b ≤ T) (j : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ cells T j a b, (f (k + 1) - f k) = f (cut T j b) - f (cut T j a) :=
  Finset.sum_Ico_sub f (cut_mono T j hab hb)

/-- A nondecreasing family of auxiliary grids uniformly close to the dyadic mesh. -/
structure TracksMesh (T : ℝ≥0) (q : ℕ → ℕ → ℝ) : Prop where
  mono : ∀ j, Monotone (q j)
  near : ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ 2 ^ j, |q j k - mesh T j k| < ε

variable {q : ℕ → ℕ → ℝ}

private theorem cut_limit (hq : TracksMesh T q) (hs : s ∈ Icc (0 : ℝ) T) :
    Tendsto (fun j => q j (cut T j s)) atTop (𝓝 s) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hq.near _ (half_pos he), Metric.tendsto_nhds.mp (cut_tendsto T hs) _
    (half_pos he)] with j hj hj'
  have h := hj _ (cut_le T j s)
  rw [Real.dist_eq] at hj' ⊢
  linarith [abs_sub_le (q j (cut T j s)) (mesh T j (cut T j s)) s]

private theorem integral_limit (hq : TracksMesh T q) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun j => ∫ s in q j (cut T j a)..q j (cut T j b), f s) atTop
      (𝓝 (∫ s in a..b, f s)) := by
  have hh : Continuous (fun x => ∫ s in (0 : ℝ)..x, f s) :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable ..) _
  have h₁ := (hh.tendsto b).comp (cut_limit hq ⟨ha.trans hab, hb⟩)
  have h₂ := (hh.tendsto a).comp (cut_limit hq ⟨ha, hab.trans hb⟩)
  simpa only [Function.comp_def,
    intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable ..)
      (hf.intervalIntegrable ..)] using h₁.sub h₂

private theorem quadrature_error (hq : TracksMesh T q) (hab : a ≤ b) (hb : b ≤ T)
    {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop,
      |(∑ k ∈ cells T j a b, f (mesh T j k) * (q j (k + 1) - q j k)) -
        ∫ s in q j (cut T j a)..q j (cut T j b), f s| ≤
          ε * (q j (cut T j b) - q j (cut T j a)) := by
  obtain ⟨δ, hd, hd'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (-1 : ℝ)) (b := (T : ℝ) + 1)).uniformContinuousOn_of_continuous
      hf.continuousOn) ε he
  let r := min 1 (δ / 3)
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left ..
  have hrδ : r ≤ δ / 3 := min_le_right ..
  filter_upwards [hq.near r hr, (spacing_tendsto T).eventually_lt_const hr] with j hj hj'
  have hcut := cut_mono T j hab hb
  have heq : (∑ k ∈ cells T j a b, ∫ s in q j k..q j (k + 1), f s) =
      ∫ s in q j (cut T j a)..q j (cut T j b), f s :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hcut fun _ _ => hf.intervalIntegrable ..
  rw [← heq, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [← cells_telescope hab hb j (q j), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hstep := hq.mono j (Nat.le_succ k)
  have h₁ := cell_le hk
  have h₂ := Nat.le_of_succ_le h₁
  have h₃ := abs_lt.mp (hj k h₂)
  have h₄ := abs_lt.mp (hj (k + 1) h₁)
  have h₅ := mesh_mem T h₂
  have h₆ := mesh_mem T h₁
  rw [mesh_succ] at h₄
  have eh (s) (hs : s ∈ Set.uIoc (q j k) (q j (k + 1))) : ‖f (mesh T j k) - f s‖ ≤ ε := by
    rw [uIoc_of_le hstep] at hs
    have h1 : mesh T j k ∈ Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [h₅.1], by linarith [h₅.2]⟩
    have h2 : s ∈ Icc (-1 : ℝ) (T + 1) := by
      constructor
      · linarith [h₅.1, hs.1]
      · have h7 := abs_lt.mp (hj (k + 1) h₁)
        linarith [h₆.2, hs.2]
    have h3 : dist (mesh T j k) s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    rw [← dist_eq_norm]
    exact (hd' _ h1 _ h2 h3).le
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const eh
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable ..),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm _ (f (mesh T j k)),
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hstep)] at hi
  exact hi

/-- For a continuous weight and `0 ≤ a ≤ b ≤ T`, the weighted increments of any
nondecreasing grid tracking elapsed time converge to the interval integral of the weight.
The cells are selected by their original left endpoints. -/
theorem TracksMesh.weighted (hq : TracksMesh T q) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun j => ∑ k ∈ cells T j a b, f (mesh T j k) * (q j (k + 1) - q j k))
      atTop (𝓝 (∫ s in a..b, f s)) := by
  have hlen := (cut_limit hq ⟨ha.trans hab, hb⟩).sub (cut_limit hq ⟨ha, hab.trans hb⟩)
  have hi := integral_limit hq ha hab hb hf
  rw [Metric.tendsto_nhds]
  intro ε he
  let r := ε / 2 / ((T : ℝ) + 1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r * (T + 1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [quadrature_error hq hab hb hf hr,
    hlen.eventually_lt_const (by linarith : b - a < T + 1),
    Metric.tendsto_nhds.mp hi _ (half_pos he)] with j hj hlen' hi'
  have h := hj.trans_lt (mul_lt_mul_of_pos_left hlen' hr)
  rw [hr'] at h
  rw [Real.dist_eq] at hi' ⊢
  exact (abs_sub_le _ (∫ s in q j (cut T j a)..q j (cut T j b), f s) _).trans_lt
    (by linarith only [h, hi'])

/-- For `0 ≤ a ≤ b ≤ T`, the ordinary left sums of a continuous weight over the
selected grid cells converge to its interval integral. -/
theorem cells_riemann (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun j => ∑ k ∈ cells T j a b, f (mesh T j k) * spacing T j)
      atTop (𝓝 (∫ s in a..b, f s)) := by
  have h : TracksMesh T (mesh T) :=
    ⟨mesh_mono T, fun ε he => Eventually.of_forall fun _ _ _ => by simpa⟩
  simpa only [mesh_succ, add_sub_cancel_left] using h.weighted ha hab hb hf

/-- On any path with uniform dyadic quadratic variation, the squared increments
weighted by any continuous function on the real line converge in sum over the cells
of `[a,b)` to the integral on `[a,b]`, for every `0 ≤ a ≤ b ≤ T`. -/
theorem HasDyadicVariation.weighted {w : ℝ → ℝ} (hw : HasDyadicVariation T w)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun j => ∑ k ∈ cells T j a b, f (mesh T j k) * jump T w j k ^ 2)
      atTop (𝓝 (∫ s in a..b, f s)) := by
  have h : TracksMesh T (squares T w) := by
    refine ⟨?_, hw⟩
    intro j k l hkl
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkl) (fun _ _ _ => sq_nonneg _)
  have he (j k : ℕ) : squares T w j (k + 1) - squares T w j k = jump T w j k ^ 2 := by
    simp [squares, Finset.sum_range_succ]
  simpa only [he] using h.weighted ha hab hb hf

end

end Domains.Biology.CancerGenomics.DetectionDelay
