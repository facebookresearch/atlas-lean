/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey.BoxLimit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! # Dyadic estimates from pure spatial derivatives

The difference costs `h^k` for the field and `h^(k-1)` for a component of its gradient,
before the common `L²` scaling. For the gradient the extra differentiation falls on the
kernel, not on the weak derivatives of the field.
-/

namespace MathlibExt.Analysis.BoxKernel

open MeasureTheory Set Filter Topology Finset
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)

noncomputable section

variable {n k : ℕ} {Ω : Set (E n)} {a b : Fin n → ℝ} {x : E n} {h r : ℝ}
  {K u v : E n → ℝ} {H g : Fin n → E n → ℝ}

/-- The sum of the `n` extended `L²(Ω)` norms converted to real numbers by
`ENNReal.toReal`, counting an infinite norm as zero. -/
@[expose] public def mass (Ω : Set (E n)) (g : Fin n → E n → ℝ) : ℝ :=
  ∑ i, (eLpNorm (g i) 2 (volume.restrict Ω)).toReal

/-- The sum of the `L²(Ω)` norms converted by `ENNReal.toReal` is nonnegative. -/
public lemma mass_nonneg (Ω : Set (E n)) (g : Fin n → E n → ℝ) : 0 ≤ mass Ω g := by
  exact sum_nonneg fun _ _ => ENNReal.toReal_nonneg

private lemma delta_test (hK : BoxTest a b K) :
    BoxTest (fun i => min (a i) (a i / 2)) (fun i => max (b i) (b i / 2)) (delta K) := by
  let D (x : E n) := (2 : ℝ) ^ n * K ((2 : ℝ) • x)
  have hd : ContDiff ℝ ∞ D := contDiff_const.mul
    (hK.1.comp (show ContDiff ℝ ∞ (fun v : E n => (2 : ℝ) • v) by fun_prop))
  have hc : HasCompactSupport D := (hK.2.1.comp_smul (two_ne_zero : (2 : ℝ) ≠ 0)).mul_left
  refine ⟨hK.1.sub hd, hK.2.1.sub hc, fun x hx i => ?_⟩
  rcases tsupport_sub K D hx with hu | hu
  · exact Icc_subset_Icc (min_le_left ..) (le_max_left ..) (hK.2.2 x hu i)
  have hv : (2 : ℝ) • x ∈ tsupport K :=
    tsupport_comp_subset_preimage K (f := fun y => (2 : ℝ) • y) (by fun_prop)
      (tsupport_mul_subset_right (f := fun _ => (2 : ℝ) ^ n)
        (g := fun y => K ((2 : ℝ) • y)) hu)
  have h := hK.2.2 _ hv i
  change a i ≤ 2 * x i ∧ 2 * x i ≤ b i at h
  exact ⟨(min_le_right ..).trans (by linarith [h.1]), le_trans (by linarith [h.2])
    (le_max_right ..)⟩

private lemma sum_bound (hH : ∀ i, BoxTest a b (H i)) (hh : 0 < h)
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict Ω)) (x : E n) :
    |∑ i, avg Ω h (H i) (g i) x| ≤ mass Ω g * mass Set.univ H / Real.sqrt (h ^ n) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simp only [mass, Measure.restrict_univ, sum_mul, sum_div]
  refine sum_le_sum fun i _ => (abs_avg_le (hH i).1.continuous (hH i).2.1 hh (hg i) x).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => (eLpNorm (H j) 2 volume).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (mem_univ i)) ENNReal.toReal_nonneg) (Real.sqrt_nonneg _)

/-- If `K` is a box test and `delta K` is the sum of pure derivatives of order `k` of
box tests `H i` in `[a,b]`, the dyadic difference of the averages of `u` is bounded by
`h^k / √(h^n)` times the two norm sums. The box `[a,b]` fits up to `r`, `0 < h ≤ r`,
and `u` and its pure weak derivatives `g i` of order `k` are square-integrable on `Ω`. -/
public theorem increment {c d : Fin n → ℝ} (hK : BoxTest c d K)
    (hH : ∀ i, BoxTest a b (H i)) (hf : Fits Ω x r a b) (hh : h ∈ Ioc 0 r)
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : ∀ i, MemLp (g i) 2 (volume.restrict Ω))
    (hd : ∀ i, IsWeakDerivOn Ω (Pi.single i k) u (g i))
    (he : ∀ w, delta K w = ∑ i, mixedDeriv (Pi.single i k) (H i) w) :
    |avg Ω h K u x - avg Ω (h / 2) K u x| ≤
      h ^ k * (mass Ω g * mass Set.univ H / Real.sqrt (h ^ n)) := by
  rw [← avg_delta hK.1.continuous hK.2.1 hh.1 hu, avg_of_pure_sum hH hf hh hu hd he,
    abs_mul, abs_pow, abs_neg, abs_of_pos hh.1]
  exact mul_le_mul_of_nonneg_left (sum_bound hH hh.1 hg x) (pow_nonneg hh.1.le _)

/-- With `u` and its weak partial `v` in direction `j` square-integrable, suppose that
`g i` are the square-integrable pure weak derivatives of `u` of order `k+1`. Let `K` be a
box test, and `H i` tests in the hull of that box and its half. If the hull fits through
`r`, `0 < h ≤ r`, and the `j`th partial of `delta K` is the sum of pure derivatives of
order `k+1` of the corresponding partials of `H i`, the dyadic difference for `v` costs
at most `h^k / √(h^n)` times the indicated norm sums. -/
public theorem gradient_increment (hK : BoxTest a b K)
    (hH : ∀ i, BoxTest (fun l => min (a l) (a l / 2)) (fun l => max (b l) (b l / 2)) (H i))
    (hf : Fits Ω x r (fun l => min (a l) (a l / 2)) (fun l => max (b l) (b l / 2)))
    (hh : h ∈ Ioc 0 r) (hu : MemLp u 2 (volume.restrict Ω))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict Ω))
    (hd : ∀ i, IsWeakDerivOn Ω (Pi.single i (k + 1)) u (g i)) (j : Fin n)
    (hv : MemLp v 2 (volume.restrict Ω)) (hj : IsWeakPartialDerivOn Ω j u v)
    (he : ∀ w, partialDeriv j (delta K) w =
      ∑ i, mixedDeriv (Pi.single i (k + 1)) (partialDeriv j (H i)) w) :
    |avg Ω h K v x - avg Ω (h / 2) K v x| ≤
      h ^ k * (mass Ω g * mass Set.univ (fun i => partialDeriv j (H i)) / Real.sqrt (h ^ n)) := by
  have hP (i) := (hH i).partial j
  rw [← avg_delta hK.1.continuous hK.2.1 hh.1 hv, avg_partial (delta_test hK) hf hh j hj,
    avg_of_pure_sum hP hf hh hu hd he, abs_mul, abs_neg, abs_inv, abs_mul, abs_pow, abs_neg,
    abs_of_pos hh.1, ← mul_assoc, pow_succ', inv_mul_cancel_left₀ hh.1.ne']
  exact mul_le_mul_of_nonneg_left (sum_bound hP hh.1 hg x) (pow_nonneg hh.1.le _)

/-- In dimension at most three, `h² / √(h^n)` is at most `√h` for `0 < h ≤ 1`. -/
public lemma scale_le (hn : n ≤ 3) (hh : h ∈ Ioc (0 : ℝ) 1) :
    h ^ 2 / Real.sqrt (h ^ n) ≤ Real.sqrt h := by
  have hp := hh.1
  rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul hp.le]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity), ← pow_mul, ← pow_succ']
  exact pow_le_pow_of_le_one hp.le hh.2 (by omega)

private lemma telescope {F : ℝ → ℝ} {A B : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hb : 0 ≤ B)
    (h0 : |F r| ≤ A) (hd : ∀ h ∈ Ioc 0 r, |F h - F (h / 2)| ≤ Real.sqrt h * B) (m : ℕ) :
    |F (r * (1 / 2) ^ m)| + 4 * Real.sqrt (r * (1 / 2) ^ m) * B ≤ A + 4 * B := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    exact add_le_add h0 (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (Real.sqrt_le_one.mpr hr.2)) hb)
  | succ m ih =>
    let t := r * (1 / 2 : ℝ) ^ m
    have hr' := hr.1
    have ht : 0 < t := by unfold t; positivity
    have htr : t ≤ r := mul_le_of_le_one_right hr'.le
      (pow_le_one₀ (by norm_num) (by norm_num))
    have hhalf : 4 * Real.sqrt (t / 2) ≤ 3 * Real.sqrt t := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ht.le]
      linarith
    have hstep : |F (t / 2)| ≤ |F t| + Real.sqrt t * B := by
      have h := hd t ⟨ht, htr⟩
      have he := abs_sub_le (F (t / 2)) (F t) 0
      rw [sub_zero, sub_zero, abs_sub_comm (F (t / 2))] at he
      linarith
    rw [show r * (1 / 2 : ℝ) ^ (m + 1) = t / 2 by unfold t; rw [pow_succ]; ring]
    change |F t| + 4 * Real.sqrt t * B ≤ _ at ih
    linarith only [ih, hstep, mul_le_mul_of_nonneg_right hhalf hb]

/-- If `F` tends to `z` at zero from the right, `0 < r ≤ 1`, `|F r| ≤ A`, `B ≥ 0`,
and `|F h - F (h/2)| ≤ √h B` throughout `(0,r]`, then `|z| ≤ A + 4B`. -/
public theorem limit_bound {F : ℝ → ℝ} {A B z : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hb : 0 ≤ B)
    (h0 : |F r| ≤ A) (hd : ∀ h ∈ Ioc 0 r, |F h - F (h / 2)| ≤ Real.sqrt h * B)
    (hz : Tendsto F (𝓝[>] 0) (𝓝 z)) : |z| ≤ A + 4 * B := by
  have hr' := hr.1
  have ht : Tendsto (fun m : ℕ => r * (1 / 2 : ℝ) ^ m) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r
    · change 0 < r * (1 / 2 : ℝ) ^ m
      positivity
  refine le_of_tendsto (hz.comp ht).abs (Eventually.of_forall fun m => ?_)
  exact le_trans (le_add_of_nonneg_right (by positivity)) (telescope hr hb h0 hd m)

end

end MathlibExt.Analysis.BoxKernel
