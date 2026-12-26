/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Diffusion.Frozen
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Terminal values of destination-frozen Gaussian tests

The kernel frozen at the starting point has exactly unit mass. Its rescaled integral is
continuous down to scale zero. The replacement estimate transfers that limit to the kernel
frozen at the destination, even though this second kernel need not have unit mass.
-/

noncomputable section

namespace MathlibExt.Probability.Diffusion.Frozen

open MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : (ι → ℝ) → Matrix ι ι ℝ}
  {f : (ι → ℝ) → ℝ} {K : Set (Matrix ι ι ℝ)} {L : ℝ}

/-- Average of the payoff `f` against a kernel frozen at the destination, at scale `s`
and starting point `x`. -/
@[expose] public def average (a : (ι → ℝ) → Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ)
    (s : ℝ) (x : ι → ℝ) : ℝ := ∫ y, f y * density (a y) s x y

/-- For positive scale and fixed positive definite covariance the density is continuous
in its destination, by `continuous_density` with the remaining parameters constant. -/
public theorem continuous_fixed {A : Matrix ι ι ℝ} (hp : A.PosDef) {s : ℝ} (hs : 0 < s)
    (x : ι → ℝ) : Continuous (density A s x) := by
  exact continuousOn_univ.mp (continuous_density continuousOn_const (fun _ _ => hp)
    continuousOn_const (fun _ _ => hs) continuousOn_const continuousOn_id)

/-- Translation and positive scalar change of variables in a Gaussian test. The identity
uses `Measure.integral_comp_smul_of_nonneg` and holds with the Bochner integral convention
also when the integrand is not integrable. -/
public theorem rescale {A : Matrix ι ι ℝ} (f : (ι → ℝ) → ℝ) (x : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ y, f y * density A s x y) = ∫ z, f (x + s • z) * density A 1 0 z := by
  let g := fun y => f y * density A s x y
  have e := Measure.integral_comp_smul_of_nonneg volume (fun v => g (x + v)) s (hR := hs.le)
  rw [Module.finrank_pi, integral_add_left_eq_self g, smul_eq_mul] at e
  have d (z : ι → ℝ) : g (x + s • z) = (s ^ Fintype.card ι)⁻¹ *
      (f (x + s • z) * density A 1 0 z) := by
    simp [g, density, inv_smul_smul₀ hs.ne', mul_left_comm]
  simp only [d, integral_const_mul] at e
  exact mul_left_cancel₀ (by positivity : (s ^ Fintype.card ι)⁻¹ ≠ 0) e.symm

/-- For a continuous payoff bounded by one and a fixed positive definite covariance,
the average in rescaled coordinates is continuous as a function of scale on `ℝ`. -/
public theorem continuous_rescaled {A : Matrix ι ι ℝ} (hp : A.PosDef) (hf : Continuous f)
    (hb : ∀ y, |f y| ≤ 1) (x : ι → ℝ) :
    Continuous (fun s : ℝ => ∫ z, f (x + s • z) * density A 1 0 z) := by
  have hd := continuous_fixed hp one_pos 0
  have hi : Integrable (density A 1 0) := Integrable.of_integral_ne_zero (by
    rw [integral_density hp one_pos]; exact one_ne_zero)
  refine continuous_iff_continuousAt.mpr fun s => ?_
  refine tendsto_integral_filter_of_dominated_convergence (density A 1 0)
    (.of_forall fun t => ?_) (.of_forall fun t => .of_forall fun z => ?_) hi
    (.of_forall fun z => ?_)
  · exact ((hf.comp (show Continuous (fun z => x + t • z) by fun_prop)).mul hd).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (density_pos hp one_pos _ _)]
    exact mul_le_of_le_one_left (density_pos hp one_pos _ _).le (hb _)
  · exact ((hf.comp (show Continuous (fun t : ℝ => x + t • z) by fun_prop)).mul
      continuous_const).continuousAt

/-- In positive finite dimension, let the covariance field take values in a compact positive
definite family with nonnegative Lipschitz bound `L`. For all positive scales `s`, starts and
continuous payoffs of absolute value at most one, the averages frozen at the destination and
at the start differ by at most `C s` and the first has absolute value at most `1 + C s`,
for a common `C ≥ 0`. -/
public theorem average_error [Nonempty ι] (hk : IsCompact K) (hp : ∀ A ∈ K, A.PosDef)
    (ha : ∀ y, a y ∈ K) (hl : 0 ≤ L) (hlip : ∀ x y, ‖a x - a y‖ ≤ L * ‖x - y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → ∀ (x : ι → ℝ) (f : (ι → ℝ) → ℝ),
      Continuous f → (∀ y, |f y| ≤ 1) →
      |average a f s x - ∫ z, f (x + s • z) * density (a x) 1 0 z| ≤ C * s ∧
      |average a f s x| ≤ 1 + C * s := by
  obtain ⟨C, hc, e⟩ := frozen_bounds hk hp ha hl hlip
  refine ⟨C, hc, ?_⟩
  intro s hs x f hf hb
  have h := (e s hs x 0 (by simpa)).2.2
  have hA := hp _ (ha x)
  have hi : Integrable (density (a x) s x) := Integrable.of_integral_ne_zero (by
    rw [integral_density hA hs]; exact one_ne_zero)
  have hj : Integrable (fun y => density (a y) s x y) := by
    have ie : Integrable (fun y => density (a y) s x y - density (a x) s x y +
        density (a x) s x y) := h.1.add hi
    simpa only [sub_add_cancel] using ie
  have hf' : ∀ᵐ y, ‖f y‖ ≤ 1 := .of_forall hb
  rw [← rescale f x hs]
  let H := fun y => f y * density (a x) s x y
  have b : |∫ y, H y| ≤ 1 := by
    rw [← integral_density hA hs x, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hi (.of_forall fun y => ?_)
    unfold H
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (density_pos hA hs _ _)]
    exact mul_le_of_le_one_left (density_pos hA hs _ _).le (hb _)
  have he : |average a f s x - ∫ y, H y| ≤ C * s := by
    unfold average H
    rw [← integral_sub (hj.bdd_mul hf.aestronglyMeasurable hf')
      (hi.bdd_mul hf.aestronglyMeasurable hf'), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le h.1.abs (.of_forall fun y => ?_)).trans h.2
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb _)
  refine ⟨he, ?_⟩
  have htri := abs_sub_abs_le_abs_sub (average a f s x) (∫ y, H y)
  have hle := le_abs_self (|average a f s x| - |∫ y, H y|)
  linarith

/-- In positive finite dimension, the Gaussian kernel frozen at the destination recovers
any continuous payoff of absolute value at most one as positive scales tend to zero. The
covariance is Lipschitz with nonnegative bound `L` and ranges in a compact positive definite
family. -/
public theorem terminal [Nonempty ι] (hk : IsCompact K) (hp : ∀ A ∈ K, A.PosDef)
    (ha : ∀ y, a y ∈ K) (hl : 0 ≤ L) (hlip : ∀ x y, ‖a x - a y‖ ≤ L * ‖x - y‖)
    (hf : Continuous f) (hb : ∀ y, |f y| ≤ 1) (x : ι → ℝ) :
    Tendsto (fun s => average a f s x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨C, _, e⟩ := average_error hk hp ha hl hlip
  have hr := (continuous_rescaled (hp _ (ha x)) hf hb x).continuousWithinAt
    (s := Ioi 0) (x := 0)
  have h₁ : Tendsto (fun s : ℝ => ∫ z, f (x + s • z) * density (a x) 1 0 z)
      (𝓝[>] 0) (𝓝 (f x)) := by
    simpa [ContinuousWithinAt, integral_const_mul, integral_density (hp _ (ha x)) one_pos] using hr
  have h₂ : Tendsto (fun s : ℝ => C * s) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.const_mul C
  have lo := h₁.sub h₂
  have hi := h₁.add h₂
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    linarith [(abs_le.mp (e s hs x f hf hb).1).1]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    linarith [(abs_le.mp (e s hs x f hf hb).1).2]

end MathlibExt.Probability.Diffusion.Frozen
