/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Martingale
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A comparison argument for an infinite moment system

Use the weight `n + 1` in the moment index. For a uniformly bounded family of continuous
functions on a compact time interval, the supremum of the absolute values divided by these
weights is attained if positive. For a solution with zero initial data, the strict row
inequality precludes a positive maximum after exponential damping. It allows signed
coefficients, including coefficients of quadratic growth.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

/-- Coefficients of an infinite tridiagonal system with a positive strict upper bound `c` on
the weighted row sums. Use weights `n + 1` and take absolute values of both neighbor
coefficients, even at zero where the predecessor index is zero. -/
structure MomentSystem where
  down : ℕ → ℝ
  up : ℕ → ℝ
  kill : ℕ → ℝ
  c : ℝ
  positive : 0 < c
  row : ∀ n : ℕ,
    |down n| * (((n - 1 : ℕ) : ℝ) + 1) + |up n| * (((n + 1 : ℕ) : ℝ) + 1) <
      (down n + up n + kill n + c) * ((n : ℝ) + 1)

namespace MomentSystem

/-- Action of the tridiagonal system on a real sequence of moments. -/
def apply (H : MomentSystem) (n : ℕ) (f : ℕ → ℝ) :=
  H.down n * (f (n - 1) - f n) + H.up n * (f (n + 1) - f n) - H.kill n * f n

variable {s T : ℝ} {g : ℕ → ℝ → ℝ} {B : ℝ}

private lemma attained (hs : s ≤ T) (hc : ∀ n, Continuous (g n))
    (hb : ∀ n t, t ∈ Set.Icc s T → |g n t| ≤ B)
    {m : ℕ} (hm : g m T ≠ 0) :
    ∃ (n : ℕ) (t : ℝ) (L : ℝ), t ∈ Set.Icc s T ∧ 0 < L ∧
      |g n t| = L * (n + 1) ∧ ∀ j u, u ∈ Set.Icc s T → |g j u| ≤ L * (j + 1) := by
  let f (i : ℕ) (t : ℝ) := |g i t| / (i + 1)
  have hf (i) : Continuous (f i) := (hc i).abs.div_const _
  have hp : 0 < f m T := div_pos (abs_pos.mpr hm) (by positivity)
  have hl : Tendsto (fun n : ℕ => B / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨N, hn⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds hp))
  choose t ht ht' using fun i => isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hs) (hf i).continuousOn
  obtain ⟨n, _, hmax⟩ := (Finset.range (N + m + 1)).exists_max_image (fun i => f i (t i))
    (by simp)
  have hu : f m T ≤ f n (t n) :=
    (ht' m (Set.right_mem_Icc.mpr hs)).trans (hmax m (Finset.mem_range.mpr (by omega)))
  refine ⟨n, t n, f n (t n), ht n, hp.trans_le hu, (div_mul_cancel₀ _ (by positivity)).symm,
    fun j u h => ?_⟩
  rw [← div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)]
  by_cases hj : j < N
  · exact (ht' j h).trans (hmax j (Finset.mem_range.mpr (by omega)))
  exact (div_le_div_of_nonneg_right (hb j u h) (by positivity)).trans
    ((le_of_lt (hn j (le_of_not_gt hj))).trans hu)

private lemma no_maximum (H : MomentSystem)
    (h0 : ∀ n, g n s = 0)
    (hd : ∀ n t, s < t → HasDerivAt (g n) (H.apply n (fun j => g j t) - H.c * g n t) t)
    {n : ℕ} {t L : ℝ} (ht : t ∈ Set.Icc s T) (hL : 0 < L) (he : |g n t| = L * (n + 1))
    (hh : ∀ j u, u ∈ Set.Icc s T → |g j u| ≤ L * (j + 1)) : False := by
  have hst : s < t := ht.1.lt_of_ne fun hs => by
    rw [← hs, h0, abs_zero] at he
    exact (by positivity : 0 < L * ((n : ℝ) + 1)).ne he
  obtain ⟨a, ha, heq⟩ : ∃ a : ℝ, |a| = 1 ∧ a * g n t = |g n t| := by
    rcases le_total 0 (g n t) with h | h
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos h]⟩
  have hb (j : ℕ) (u : ℝ) (hu : u ∈ Set.Icc s T) (b : ℝ) :
      b * (a * g j u) ≤ |b| * (L * (j + 1)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, ha, one_mul]
    exact mul_le_mul_of_nonneg_left (hh j u hu) (abs_nonneg _)
  have hder : 0 ≤ a * (H.apply n (fun j => g j t) - H.c * g n t) := by
    refine ge_of_tendsto (((hd n t hst).const_mul a).tendsto_slope.mono_left
      (nhdsLT_le_nhdsNE t)) ?_
    filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds hst).filter_mono nhdsWithin_le_nhds]
      with u hu hv
    have hut : u < t := hu
    have hm : a * g n u ≤ a * g n t := by
      simpa only [one_mul, abs_one, heq, he] using hb n u ⟨hv.le, hut.le.trans ht.2⟩ 1
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hm) (sub_nonpos.mpr hut.le)
  unfold apply at hder
  have hrow := mul_lt_mul_of_pos_left (H.row n) hL
  have hh' := congrArg (fun z => (H.down n + H.up n + H.kill n + H.c) * z) (heq.trans he)
  linarith only [hrow, hh', hder, hb (n - 1) t ht (H.down n), hb (n + 1) t ht (H.up n)]

/-- A bounded family of continuous real functions solving this system after a
nonnegative time `s`, with zero values at `s`, vanishes on `[s,∞)`. It suffices to have
a common bound in the moment index and time on that half-line. -/
theorem zero (H : MomentSystem) (hs : 0 ≤ s) (hc : ∀ n, Continuous (g n))
    (hb : ∀ n t, s ≤ t → |g n t| ≤ B) (h0 : ∀ n, g n s = 0)
    (hd : ∀ n t, s < t → HasDerivAt (g n) (H.apply n (fun j => g j t)) t)
    (m : ℕ) (ht : s ≤ T) : g m T = 0 := by
  by_contra hn
  let f (n : ℕ) (t : ℝ) := Real.exp (-H.c * t) * g n t
  have hf (n) : Continuous (f n) := (by unfold f; fun_prop)
  have hf' (n t) (hu : t ∈ Set.Icc s T) : |f n t| ≤ B := by
    unfold f
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.positive.le) (hs.trans hu.1)))).trans
        (hb _ _ hu.1)
  obtain ⟨n, t, L, htt, hl, he, hh⟩ := attained ht hf hf' (m := m)
    (mul_ne_zero (Real.exp_pos _).ne' hn)
  refine no_maximum H (fun j => by simp [f, h0]) ?_ htt hl he hh
  intro j u hu
  have h := (((hasDerivAt_id' u).const_mul (-H.c)).exp).mul (hd j u hu)
  convert h using 1
  unfold f apply
  ring

end MomentSystem

end

end MathlibExt.Probability.LogisticBranching
