/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar sets avoiding unit distances have density at most `1 / 4` (Erdős Problem 232)

In the namespace `MathlibExt.Geometry.UnitDistanceAvoidingDensityErdosProblem232Wanted`, the module
defines the frozen statement `unitDistanceAvoidingDensityAtMostQuarter` (for Borel-measurable
`A ⊆ ℝ²`, i.e. `MeasurableSet A`) and proves it, together with its Lebesgue-completion corollary
for `NullMeasurableSet A volume`: every unit-distance-avoiding measurable `A ⊆ ℝ²` has upper
density `limsup_{R → ∞} λ(A ∩ B_R) / λ(B_R)` at most `1 / 4` in `ℝ≥0∞`.

## Main results

* `unitDistanceAvoidingDensityAtMostQuarter_holds` proves
  `unitDistanceAvoidingDensityAtMostQuarter`.
* `unitDistanceAvoidingDensityAtMostQuarter_nullMeasurable` extends the bound to every
  Lebesgue-measurable (`NullMeasurableSet A volume`) planar set avoiding unit distances.

## Proof

Let `b` be the indicator function of a bounded part of `A`, moved to `ℂ`. The certificate is a
combination, with rational coefficients, of the indicators of the subsets with one, two or three
elements of a set of `24` points. A search through the subsets without unit distances shows that it
is at most `1 / 4` on each of them. Averaging over all translates, rotations and reflections of the
points bounds a combination of the integral of `b` and its two- and three-point correlations.
Congruent triples have the same average, and their coefficients cancel in each class. By
Plancherel's theorem the two-point correlations are integrals of `|𝓕 b|²` against Bessel functions
`J₀`, and the resulting weight is at least `1` at every frequency. This is checked by the power
series of `J₀` at the points of a mesh, by a concavity estimate between them, and by the decay of
`J₀` for large arguments. The finite checks are evaluated by the kernel.

Source: T. F. Bloom, Erdős Problems, Problem #232, https://www.erdosproblems.com/232 (status
PROVED). UnsolvedMath record UM-30006784 (`EP-232`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
Resolution: G. Ambrus, A. Csiszárik, M. Matolcsi, D. Varga and P. Zsámboki, The density of planar
sets avoiding unit distances, Math. Program. 207 (2024), 303-327, arXiv:2207.14179, Theorem 1.
-/

@[expose] public section

namespace MathlibExt.Geometry.UnitDistanceAvoidingDensityErdosProblem232Wanted

open MeasureTheory

/-- Erdős Problem 232, "is `m₁ ≤ 1/4`?": every Lebesgue-measurable `A ⊆ ℝ²` with no two points at
distance `1` has upper density `limsup_{R → ∞} λ(A ∩ B_R) / λ(B_R)` at most `1/4`. -/
def unitDistanceAvoidingDensityAtMostQuarter : Prop :=
  ∀ A : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A → (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) →
    Filter.limsup (fun R : ℝ => volume (A ∩ Metric.ball 0 R) /
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) Filter.atTop ≤ 1 / 4

section Bessel

open Set Finset

/-- `π J₀(x)`. -/
private noncomputable def bes (x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)

private noncomputable def cosP (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1) ^ k * (y ^ (2 * k) / (2 * k).factorial)

private noncomputable def sinP (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1) ^ k * (y ^ (2 * k + 1) / (2 * k + 1).factorial)

private theorem hasDerivAt_pow_div (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (n + 1) / (n + 1).factorial) (y ^ n / n.factorial) y := by
  have h := (hasDerivAt_pow (n + 1) y).div_const ((n + 1).factorial : ℝ)
  convert h using 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

private theorem hasDerivAt_sinP (n : ℕ) (y : ℝ) : HasDerivAt (sinP n) (cosP n y) y := by
  have h := HasDerivAt.fun_sum (u := range n) fun k _ =>
    (hasDerivAt_pow_div (2 * k) y).const_mul ((-1 : ℝ) ^ k)
  exact h

private theorem hasDerivAt_cosP (n : ℕ) (y : ℝ) :
    HasDerivAt (cosP (n + 1)) (-sinP n y) y := by
  have h := (HasDerivAt.fun_sum (u := range n) fun k _ =>
    (hasDerivAt_pow_div (2 * k + 1) y).const_mul ((-1 : ℝ) ^ (k + 1))).add_const 1
  have e₁ : cosP (n + 1) = fun y => ∑ k ∈ range n,
      (-1 : ℝ) ^ (k + 1) * (y ^ (2 * k + 1 + 1) / (2 * k + 1 + 1).factorial) + 1 := by
    ext z
    simp [cosP, sum_range_succ', mul_add]
  have e₂ : -sinP n y = ∑ k ∈ range n,
      (-1 : ℝ) ^ (k + 1) * (y ^ (2 * k + 1) / (2 * k + 1).factorial) := by
    rw [sinP, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [e₁, e₂]
  exact h

private theorem trig_taylor (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |Real.cos y - cosP n y| ≤ y ^ (2 * n) / (2 * n).factorial ∧
      |Real.sin y - sinP n y| ≤ y ^ (2 * n + 1) / (2 * n + 1).factorial := by
  have step (n : ℕ) (hc : ∀ z : ℝ, 0 ≤ z → |Real.cos z - cosP n z| ≤
      z ^ (2 * n) / (2 * n).factorial) {y : ℝ} (hy : 0 ≤ y) :
      |Real.sin y - sinP n y| ≤ y ^ (2 * n + 1) / (2 * n + 1).factorial := by
    have hd (x : ℝ) := (Real.hasDerivAt_sin x).sub (hasDerivAt_sinP n x)
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      (by simp [sinP]) (hasDerivAt_pow_div (2 * n)) (fun x hx => hc x hx.1) ⟨hy, le_rfl⟩
  have main (n : ℕ) : ∀ z : ℝ, 0 ≤ z →
      |Real.cos z - cosP n z| ≤ z ^ (2 * n) / (2 * n).factorial := by
    induction n with
    | zero => intro z _; simpa [cosP] using Real.abs_cos_le_one z
    | succ n ih =>
      intro z hz
      have hd (x : ℝ) := (Real.hasDerivAt_cos x).sub (hasDerivAt_cosP n x)
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := z)
        (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
        (by simp [cosP, sum_range_succ']) (hasDerivAt_pow_div (2 * n + 1)) (fun x hx => ?_)
        ⟨hz, le_rfl⟩
      have := step n ih hx.1
      rw [Real.norm_eq_abs, ← abs_neg]
      convert this using 2
      ring
  exact ⟨main n y hy, step n (main n) hy⟩

private theorem integral_sin_pow_two_mul (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k) =
      Real.pi * (2 * k).factorial / (4 ^ k * (k.factorial : ℝ) ^ 2) := by
  rw [integral_sin_pow_even]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← mul_assoc, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

private noncomputable def besP (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1) ^ k * (x ^ 2 / 4) ^ k / (k.factorial : ℝ) ^ 2

private theorem bes_sub_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |bes x - Real.pi * besP n x| ≤ Real.pi * ((x ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2) := by
  have hint (k : ℕ) (c : ℝ) : ∫ θ in (0 : ℝ)..Real.pi, c * ((x * Real.sin θ) ^ (2 * k) /
      (2 * k).factorial) = Real.pi * (c * (x ^ 2 / 4) ^ k / (k.factorial : ℝ) ^ 2) := by
    have : ∀ θ, c * ((x * Real.sin θ) ^ (2 * k) / (2 * k).factorial) =
        c * x ^ (2 * k) / (2 * k).factorial * Real.sin θ ^ (2 * k) := fun θ => by ring
    simp only [this, intervalIntegral.integral_const_mul, integral_sin_pow_two_mul]
    have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    rw [div_pow, pow_mul]
    field_simp
  have hcP (n : ℕ) : Continuous fun θ => cosP n (x * Real.sin θ) := by unfold cosP; fun_prop
  have hP (n : ℕ) : ∫ θ in (0 : ℝ)..Real.pi, cosP n (x * Real.sin θ) = Real.pi * besP n x := by
    induction n with
    | zero => simp [cosP, besP]
    | succ n ih =>
      have e : ∀ θ, cosP (n + 1) (x * Real.sin θ) = cosP n (x * Real.sin θ) +
          (-1) ^ n * ((x * Real.sin θ) ^ (2 * n) / (2 * n).factorial) := fun θ => by
        simp only [cosP, sum_range_succ]
      simp only [e]
      rw [intervalIntegral.integral_add ((hcP n).intervalIntegrable _ _)
        ((show Continuous fun θ => (-1 : ℝ) ^ n * ((x * Real.sin θ) ^ (2 * n) /
          (2 * n).factorial) by fun_prop).intervalIntegrable _ _), ih, hint]
      simp only [besP, sum_range_succ]
      ring
  have hcc : Continuous fun θ => Real.cos (x * Real.sin θ) := by fun_prop
  rw [← hP, bes, ← intervalIntegral.integral_sub (hcc.intervalIntegrable _ _)
    ((hcP n).intervalIntegrable _ _), ← one_mul ((x ^ 2 / 4) ^ n), ← hint n 1,
    ← Real.norm_eq_abs]
  have hg : Continuous fun θ : ℝ => 1 * ((x * Real.sin θ) ^ (2 * n) / (2 * n).factorial) := by
    fun_prop
  refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le
    (MeasureTheory.ae_of_all _ fun θ hθ => ?_) (hg.intervalIntegrable _ _)
  rw [one_mul]
  exact (trig_taylor n (mul_nonneg hx (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2))).1

private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg b) ha).trans hb

/-- `-bes'`. -/
private noncomputable def bes' (x : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.sin (x * Real.sin θ) * Real.sin θ

private theorem hasDerivAt_bes (x : ℝ) : HasDerivAt bes (-bes' x) x := by
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := Real.pi) (s := univ) (x₀ := x) (bound := fun _ => 1)
    (F := fun x θ => Real.cos (x * Real.sin θ))
    (F' := fun x θ => -Real.sin (x * Real.sin θ) * Real.sin θ) Filter.univ_mem
    (.of_forall fun z => Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun θ _ z _ => by
      exact abs_mul_le_one ((abs_neg _).trans_le (Real.abs_sin_le_one _)) (Real.abs_sin_le_one _))
    (by simp) (.of_forall fun θ _ z _ => by
      simpa using ((hasDerivAt_id z).mul_const (Real.sin θ)).cos)).2
  refine HasDerivAt.congr_deriv (f := bes) h ?_
  simp only [neg_mul, intervalIntegral.integral_neg, bes']

private theorem bes'_mul (x : ℝ) :
    bes' x = x * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) * Real.cos θ ^ 2 := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := Real.pi)
    (u := Real.cos) (v := fun θ => Real.sin (x * Real.sin θ)) (u' := fun θ => -Real.sin θ)
    (v' := fun θ => Real.cos (x * Real.sin θ) * (x * Real.cos θ))
    (by fun_prop) (by fun_prop) (fun θ _ => Real.hasDerivAt_cos θ)
    (fun θ _ => ((Real.hasDerivAt_sin θ).const_mul x).sin)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Real.sin_pi, Real.sin_zero, mul_zero, sub_self, zero_sub, neg_mul,
    intervalIntegral.integral_neg, neg_neg] at h
  rw [← intervalIntegral.integral_const_mul, bes']
  refine (intervalIntegral.integral_congr fun θ _ => ?_).trans
    (h.symm.trans (intervalIntegral.integral_congr fun θ _ => ?_))
  · ring
  · ring

private theorem hasDerivAt_bes' {x : ℝ} (hx : 0 < x) :
    HasDerivAt bes' (bes x - bes' x / x) x := by
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := Real.pi) (s := univ) (x₀ := x) (bound := fun _ => 1)
    (F := fun x θ => Real.sin (x * Real.sin θ) * Real.sin θ)
    (F' := fun x θ => Real.cos (x * Real.sin θ) * Real.sin θ * Real.sin θ) Filter.univ_mem
    (.of_forall fun z => Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun θ _ z _ => by
      exact abs_mul_le_one (abs_mul_le_one (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
        (Real.abs_sin_le_one _))
    (by simp) (.of_forall fun θ _ z _ => by
      simpa using (((hasDerivAt_id z).mul_const (Real.sin θ)).sin).mul_const (Real.sin θ))).2
  refine HasDerivAt.congr_deriv (f := bes') h ?_
  rw [bes'_mul, mul_div_cancel_left₀ _ hx.ne', bes, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Real.cos_sq']
  ring

private noncomputable def en (x : ℝ) : ℝ :=
  x * (bes x ^ 2 + bes' x ^ 2) - bes x * bes' x + bes x ^ 2 / (2 * x)

private theorem hasDerivAt_en {x : ℝ} (hx : 0 < x) :
    HasDerivAt en (-(bes x ^ 2 / (2 * x ^ 2))) x := by
  have h₀ := hasDerivAt_bes x
  have h₁ := hasDerivAt_bes' hx
  have h := (((hasDerivAt_id x).mul ((h₀.pow 2).add (h₁.pow 2))).sub (h₀.mul h₁)).add
    ((h₀.pow 2).div ((hasDerivAt_id x).const_mul 2) (by simpa using hx.ne'))
  refine HasDerivAt.congr_deriv (f := en) h ?_
  simp only [id_eq, Pi.pow_apply, Pi.add_apply]
  field_simp
  ring

private theorem en_two : en 2 ≤ 66 / 100 * Real.pi ^ 2 := by
  have hπ := Real.pi_pos
  have h₀ : |bes 2 - Real.pi * (22389 / 100000)| ≤ Real.pi / 10000 := by
    have h := bes_sub_le 7 (x := 2) (by norm_num)
    rw [abs_le] at h ⊢
    norm_num [besP, sum_range_succ, Nat.factorial] at h
    constructor <;> nlinarith [h.1, h.2]
  have h₁ : |bes' 2 - Real.pi * (57672 / 100000)| ≤ Real.pi / 10000 := by
    have hs (k : ℕ) := integral_sin_pow_two_mul k
    have hc : ∀ n, Continuous (sinP n) := fun n => by unfold sinP; fun_prop
    have hP : ∫ θ in (0 : ℝ)..Real.pi, sinP 6 (2 * Real.sin θ) * Real.sin θ =
        Real.pi * (1 - 1 / 2 + 1 / 12 - 1 / 144 + 1 / 2880 - 1 / 86400) := by
      have e : ∀ θ, sinP 6 (2 * Real.sin θ) * Real.sin θ = 2 * Real.sin θ ^ (2 * 1) -
          4 / 3 * Real.sin θ ^ (2 * 2) + 4 / 15 * Real.sin θ ^ (2 * 3) -
          8 / 315 * Real.sin θ ^ (2 * 4) + 4 / 2835 * Real.sin θ ^ (2 * 5) -
          8 / 155925 * Real.sin θ ^ (2 * 6) := fun θ => by
        simp only [sinP, sum_range_succ, sum_range_zero, Nat.factorial]
        push_cast
        ring
      have ii (c : ℝ) (k : ℕ) : IntervalIntegrable (fun θ => c * Real.sin θ ^ (2 * k))
        MeasureTheory.volume 0 Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
      simp only [e]
      rw [intervalIntegral.integral_sub ((((ii _ 1).sub (ii _ 2)).add (ii _ 3)).sub (ii _ 4)
          |>.add (ii _ 5)) (ii _ 6),
        intervalIntegral.integral_add (((ii _ 1).sub (ii _ 2)).add (ii _ 3) |>.sub (ii _ 4))
          (ii _ 5), intervalIntegral.integral_sub (((ii _ 1).sub (ii _ 2)).add (ii _ 3)) (ii _ 4),
        intervalIntegral.integral_add ((ii _ 1).sub (ii _ 2)) (ii _ 3),
        intervalIntegral.integral_sub (ii _ 1) (ii _ 2)]
      simp only [intervalIntegral.integral_const_mul, hs]
      norm_num [Nat.factorial]
      ring
    have hb : |bes' 2 - ∫ θ in (0 : ℝ)..Real.pi, sinP 6 (2 * Real.sin θ) * Real.sin θ| ≤
        2 ^ 13 / 6227020800 * |Real.pi - 0| := by
      rw [bes', ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      rw [← Real.norm_eq_abs (∫ θ in (0 : ℝ)..Real.pi, (Real.sin (2 * Real.sin θ) * Real.sin θ -
        sinP 6 (2 * Real.sin θ) * Real.sin θ))]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [uIoc_of_le hπ.le] at hθ
      have h0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
      have h1 := Real.sin_le_one θ
      have ht := (trig_taylor 6 (y := 2 * Real.sin θ) (by positivity)).2
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h0]
      refine (mul_le_of_le_one_right (abs_nonneg _) h1).trans (ht.trans ?_)
      have h2 : (2 * Real.sin θ) ^ 13 ≤ 2 ^ 13 := by gcongr; linarith
      norm_num [Nat.factorial] at h2 ⊢
      linarith
    rw [hP, sub_zero, abs_of_pos hπ, abs_le] at hb
    rw [abs_le]
    constructor <;> nlinarith [hb.1, hb.2]
  rw [abs_le] at h₀ h₁
  obtain ⟨u, hu⟩ : ∃ u, bes 2 = Real.pi * u := ⟨bes 2 / Real.pi, by field_simp⟩
  obtain ⟨v, hv⟩ : ∃ v, bes' 2 = Real.pi * v := ⟨bes' 2 / Real.pi, by field_simp⟩
  rw [hu] at h₀
  rw [hv] at h₁
  have u₁ : 22379 / 100000 ≤ u := by nlinarith [h₀.1]
  have u₂ : u ≤ 22399 / 100000 := by nlinarith [h₀.2]
  have v₁ : 57662 / 100000 ≤ v := by nlinarith [h₁.1]
  have v₂ : v ≤ 57682 / 100000 := by nlinarith [h₁.2]
  have key : 2 * (u ^ 2 + v ^ 2) - u * v + u ^ 2 / 4 ≤ 66 / 100 := by
    nlinarith [mul_nonneg (sub_nonneg.2 u₁) (sub_nonneg.2 v₁)]
  rw [en, hu, hv]
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg Real.pi)]

private theorem bes_decay {x : ℝ} (hx : 2 ≤ x) : x * bes x ^ 2 ≤ 66 / 100 * Real.pi ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hanti : AntitoneOn en (Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2)
      (fun z hz => (hasDerivAt_en (by linarith [mem_Ici.1 hz])).continuousAt.continuousWithinAt)
      (fun z hz => ?_) fun z hz => ?_
    · rw [interior_Ici] at hz
      exact (hasDerivAt_en (by linarith [mem_Ioi.1 hz])).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hz
      rw [(hasDerivAt_en (by linarith [mem_Ioi.1 hz])).deriv]
      have : 0 ≤ bes z ^ 2 / (2 * z ^ 2) := by positivity
      linarith
  have h := (hanti (mem_Ici.2 le_rfl) hx hx).trans en_two
  have hsq : 0 ≤ x * bes' x ^ 2 - bes x * bes' x + bes x ^ 2 / (2 * x) := by
    have : x * bes' x ^ 2 - bes x * bes' x + bes x ^ 2 / (2 * x) =
        ((2 * x * bes' x - bes x) ^ 2 + bes x ^ 2) / (4 * x) := by field_simp; ring
    rw [this]; positivity
  unfold en at h
  linarith

/-- chord inequality for `±bes` -/
private theorem bes_chord (d w : ℝ) {a b t : ℝ} (hab : a < b) (ha : a ≤ t) (hb : t ≤ b) :
    (b - t) / (b - a) * (w * bes (d * a)) + (t - a) / (b - a) * (w * bes (d * b)) -
      Real.pi * (|w| * d ^ 2 / 4 * ((t - a) * (b - t))) ≤ w * bes (d * t) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hpt (θ : ℝ) : (b - t) / (b - a) * (w * Real.cos (d * a * Real.sin θ)) +
      (t - a) / (b - a) * (w * Real.cos (d * b * Real.sin θ)) -
      |w| * d ^ 2 / 2 * ((t - a) * (b - t)) * Real.sin θ ^ (2 * 1) ≤
        w * Real.cos (d * t * Real.sin θ) := by
    set c := d * Real.sin θ with hc
    have h₁ (z : ℝ) : HasDerivAt (fun z => w * Real.cos (c * z) - |w| * c ^ 2 / 2 * z ^ 2)
        (-(w * (Real.sin (c * z) * c)) - |w| * c ^ 2 * z) z := by
      refine HasDerivAt.congr_deriv (((((hasDerivAt_id z).const_mul c).cos.const_mul w).sub
        ((hasDerivAt_pow 2 z).const_mul (|w| * c ^ 2 / 2)))) ?_
      simp only [id_eq]
      push_cast
      ring
    have h₂ (z : ℝ) : HasDerivAt (fun z => -(w * (Real.sin (c * z) * c)) - |w| * c ^ 2 * z)
        (-(w * (Real.cos (c * z) * c * c)) - |w| * c ^ 2) z := by
      refine HasDerivAt.congr_deriv ((((((hasDerivAt_id z).const_mul c).sin.mul_const
        c).const_mul w).neg).sub ((hasDerivAt_id z).const_mul (|w| * c ^ 2))) ?_
      simp only [id_eq]
      ring
    have hd : deriv (fun z => w * Real.cos (c * z) - |w| * c ^ 2 / 2 * z ^ 2) =
      fun z => -(w * (Real.sin (c * z) * c)) - |w| * c ^ 2 * z := funext fun z => (h₁ z).deriv
    have hconc : ConcaveOn ℝ univ fun z => w * Real.cos (c * z) - |w| * c ^ 2 / 2 * z ^ 2 := by
      refine concaveOn_of_deriv2_nonpos' convex_univ
        (fun z _ => (h₁ z).differentiableAt.differentiableWithinAt)
        (by rw [hd]; exact fun z _ => (h₂ z).differentiableAt.differentiableWithinAt)
        fun z _ => ?_
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd, (h₂ z).deriv]
      have hw : -(w * Real.cos (c * z)) ≤ |w| := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg c)]
    have h := hconc.2 (mem_univ a) (mem_univ b)
      (show 0 ≤ (b - t) / (b - a) from div_nonneg (by linarith) hba.le)
      (show 0 ≤ (t - a) / (b - a) from div_nonneg (by linarith) hba.le) (by field_simp; ring)
    simp only [smul_eq_mul] at h
    have ht : (b - t) / (b - a) * a + (t - a) / (b - a) * b = t := by field_simp; ring
    rw [ht] at h
    have e : (b - t) / (b - a) * a ^ 2 + (t - a) / (b - a) * b ^ 2 = t ^ 2 + (t - a) * (b - t) := by
      field_simp; ring
    have ea : d * a * Real.sin θ = c * a := by rw [hc]; ring
    have eb : d * b * Real.sin θ = c * b := by rw [hc]; ring
    have et : d * t * Real.sin θ = c * t := by rw [hc]; ring
    rw [ea, eb, et, mul_one]
    have hc2 : c ^ 2 = d ^ 2 * Real.sin θ ^ 2 := by rw [hc]; ring
    have e' := congrArg (fun r => |w| * c ^ 2 / 2 * r) e
    rw [hc2] at h e'
    linarith
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => hpt θ
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at hi
  simp only [intervalIntegral.integral_const_mul, integral_sin_pow_two_mul] at hi
  norm_num [Nat.factorial] at hi
  unfold bes
  linarith

end Bessel

open scoped FourierTransform ComplexConjugate SchwartzMap

private theorem energy {h : ℂ → ℂ} (h₁ : Integrable h) (h₂ : MemLp h 2) :
    MemLp (𝓕 h) 2 ∧ ∫ ξ, ‖𝓕 h ξ‖ ^ 2 = ∫ u, ‖h u‖ ^ 2 := by
  have hae : 𝓕 h =ᵐ[volume] (𝓕 (h₂.toLp h) : Lp ℂ 2 volume) := by
    refine ae_eq_of_integral_contDiff_smul_eq
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner h₁).locallyIntegrable
      ((Lp.memLp _).locallyIntegrable (by norm_num)) fun g hg hc => ?_
    have hc' : HasCompactSupport fun x => (g x : ℂ) := hc.comp_left Complex.ofReal_zero
    let φ : 𝓢(ℂ, ℂ) := hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
    have hφ (x : ℂ) : φ x = (g x : ℂ) := rfl
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := (innerₗ ℂ : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ)) Real.continuous_fourierChar continuous_inner h₁
      φ.integrable
    have hdist := congrArg (fun D => D φ) (Lp.fourier_toTemperedDistribution_eq (h₂.toLp h))
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hdist
    calc ∫ x, g x • 𝓕 h x = ∫ x, 𝓕 h x • φ x :=
          integral_congr_ae (.of_forall fun x => by
            simp only [hφ, smul_eq_mul, Complex.real_smul]; ring)
      _ = ∫ x, h x • 𝓕 (φ : ℂ → ℂ) x := by
          refine hflip.trans (integral_congr_ae (.of_forall fun x => ?_))
          simp only [smul_eq_mul, Real.fourier_eq, VectorFourier.fourierIntegral]
          congr 2
          ext v
          simp [real_inner_comm]
      _ = ∫ x, (𝓕 φ) x • (h₂.toLp h) x := by
          refine integral_congr_ae ?_
          filter_upwards [h₂.coeFn_toLp] with x hx
          rw [hx, SchwartzMap.fourier_coe, smul_eq_mul, smul_eq_mul, mul_comm]
      _ = ∫ x, g x • (𝓕 (h₂.toLp h) : Lp ℂ 2 volume) x := by
          rw [hdist]
          exact integral_congr_ae (.of_forall fun x => by simp [hφ])
  refine ⟨(memLp_congr_ae hae).2 (Lp.memLp _), ?_⟩
  have hnorm : ∀ F : Lp ℂ 2 (volume : Measure ℂ), ((∫ x, ‖F x‖ ^ 2 : ℝ) : ℂ) = inner ℂ F F := by
    intro F
    rw [L2.inner_def, ← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun x => by simp [inner_self_eq_norm_sq_to_K])
  rw [integral_congr_ae (g := fun x => ‖(𝓕 (h₂.toLp h) : Lp ℂ 2 volume) x‖ ^ 2)
      (hae.mono fun x hx => by simp only [hx]),
    integral_congr_ae (f := fun x => ‖h x‖ ^ 2) (g := fun x => ‖(h₂.toLp h) x‖ ^ 2)
      (h₂.coeFn_toLp.mono fun x hx => by simp only [hx])]
  apply Complex.ofReal_injective
  rw [hnorm, hnorm, Lp.inner_fourier_eq]

/-- `|𝓕 b|²` for a real function `b`. -/
private noncomputable def spec (b : ℂ → ℝ) (ξ : ℂ) : ℝ := ‖𝓕 (fun u => (b u : ℂ)) ξ‖ ^ 2

private theorem spec_facts {b : ℂ → ℝ} (h₁ : Integrable b) (h₂ : MemLp b 2) :
    Integrable (spec b) ∧ ∫ ξ, spec b ξ = ∫ u, b u ^ 2 := by
  obtain ⟨hm, he⟩ := energy h₁.ofReal h₂.ofReal
  refine ⟨hm.integrable_norm_pow (by norm_num), ?_⟩
  simpa [spec] using he

private theorem corr_eq {b : ℂ → ℝ} (h₁ : Integrable b) (h₂ : MemLp b 2) (x : ℂ) :
    ∫ u, b u * b (u + x) = ∫ ξ, spec b ξ * Real.cos (2 * Real.pi * (conj x * ξ).re) := by
  have hs₁ : Integrable fun u => b (u + x) := h₁.comp_add_right x
  have hs₂ : MemLp (fun u => b (u + x)) 2 :=
    h₂.comp_measurePreserving (measurePreserving_add_right volume x)
  obtain ⟨-, he⟩ := energy (h := fun u => ((b u - b (u + x) : ℝ) : ℂ))
    (h₁.sub hs₁).ofReal (h₂.sub hs₂).ofReal
  obtain ⟨hi, hb⟩ := spec_facts h₁ h₂
  have hpt (ξ : ℂ) : ‖𝓕 (fun u => ((b u - b (u + x) : ℝ) : ℂ)) ξ‖ ^ 2 =
      2 * spec b ξ - 2 * (spec b ξ * Real.cos (2 * Real.pi * (conj x * ξ).re)) := by
    have hshift : 𝓕 (fun u => (b (u + x) : ℂ)) ξ =
        Complex.exp ((2 * Real.pi * (conj x * ξ).re : ℝ) * Complex.I) *
          𝓕 (fun u => (b u : ℂ)) ξ := by
      have := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
        (volume : Measure ℂ) (innerₗ ℂ : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) (fun u => (b u : ℂ)) x) ξ
      refine this.trans ?_
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      simp only [innerₗ_apply_apply, Complex.inner, mul_comm ξ]
      rfl
    have hsub : 𝓕 (fun u => ((b u - b (u + x) : ℝ) : ℂ)) ξ =
        𝓕 (fun u => (b u : ℂ)) ξ - 𝓕 (fun u => (b (u + x) : ℂ)) ξ := by
      simp only [Real.fourier_eq, Complex.ofReal_sub, smul_sub]
      exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 h₁.ofReal)
        ((Real.fourierIntegral_convergent_iff ξ).2 hs₁.ofReal)
    rw [hsub, hshift, ← one_sub_mul, norm_mul, mul_pow, spec, ← Complex.normSq_eq_norm_sq (1 - _),
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    linear_combination ‖𝓕 (fun u => (b u : ℂ)) ξ‖ ^ 2 *
      Real.sin_sq_add_cos_sq (2 * Real.pi * (conj x * ξ).re)
  have hci : Integrable fun ξ => spec b ξ * Real.cos (2 * Real.pi * (conj x * ξ).re) :=
    hi.mul_bdd (c := 1) (by fun_prop) (.of_forall fun ξ => by simpa using Real.abs_cos_le_one _)
  have hp : Integrable fun u => b u * b (u + x) := h₂.integrable_mul hs₂
  have hr : ∫ u, ‖((b u - b (u + x) : ℝ) : ℂ)‖ ^ 2 =
      (2 * ∫ u, b u ^ 2) - 2 * ∫ u, b u * b (u + x) := by
    have ht : ∫ u, b (u + x) ^ 2 = ∫ u, b u ^ 2 :=
      integral_add_right_eq_self (fun u => b u ^ 2) x
    have hq : ∫ u, ‖((b u - b (u + x) : ℝ) : ℂ)‖ ^ 2 =
        ∫ u, (b u ^ 2 + b (u + x) ^ 2 - 2 * (b u * b (u + x))) :=
      integral_congr_ae (.of_forall fun u => by
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring)
    have hA : Integrable fun u => b u ^ 2 + b (u + x) ^ 2 :=
      h₂.integrable_sq.add hs₂.integrable_sq
    rw [hq, integral_sub hA (hp.const_mul 2),
      integral_add h₂.integrable_sq hs₂.integrable_sq, ht, integral_const_mul]
    ring
  rw [hr, integral_congr_ae (.of_forall hpt), integral_sub (hi.const_mul 2) (hci.const_mul 2),
    integral_const_mul, integral_const_mul, hb] at he
  linarith

private theorem circle_avg (s α : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (s * Real.cos (θ - α)) = 2 * bes s := by
  have hf : Function.Periodic (fun θ => Real.cos (s * Real.sin θ)) Real.pi := fun θ => by
    simp [Real.sin_add_pi]
  have hc : Continuous fun θ => Real.cos (s * Real.sin θ) := by fun_prop
  have hf' : Function.Periodic (fun θ => Real.cos (s * Real.sin θ)) (2 * Real.pi) := fun θ => by
    simp [Real.sin_add_two_pi]
  have h₁ : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (s * Real.cos (θ - α)) =
      ∫ θ in 0 + (Real.pi / 2 - α)..2 * Real.pi + (Real.pi / 2 - α),
        Real.cos (s * Real.sin θ) := by
    rw [← intervalIntegral.integral_comp_add_right (fun θ => Real.cos (s * Real.sin θ))]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_neg (θ - α)]
    ring_nf
  have h₂ := hf.intervalIntegral_add_eq Real.pi 0
  have h₃ := hf'.intervalIntegral_add_eq (Real.pi / 2 - α) 0
  have h₄ := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 Real.pi) (hc.intervalIntegrable Real.pi (2 * Real.pi))
  rw [zero_add, ← two_mul] at h₂
  rw [zero_add, add_comm] at h₃
  rw [h₁, zero_add, h₃, ← h₄, h₂, bes]
  ring

private theorem rot_avg {b : ℂ → ℝ} (h₁ : Integrable b) (h₂ : MemLp b 2) (x : ℂ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ u, b u * b (u + Complex.exp (θ * Complex.I) * x) =
      ∫ ξ, spec b ξ * (2 * bes (2 * Real.pi * ‖x‖ * ‖ξ‖)) := by
  obtain ⟨hi, -⟩ := spec_facts h₁ h₂
  simp_rw [corr_eq h₁ h₂]
  rw [intervalIntegral_integral_swap]
  · refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [intervalIntegral.integral_const_mul]
    congr 1
    rw [← circle_avg _ (Complex.arg (conj x * ξ))]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 1
    have hexp : conj (Complex.exp (θ * Complex.I) * x) * ξ =
        (‖x‖ * ‖ξ‖ : ℝ) * Complex.exp ((Complex.arg (conj x * ξ) - θ : ℝ) * Complex.I) := by
      have hp := Complex.norm_mul_exp_arg_mul_I (conj x * ξ)
      rw [norm_mul, Complex.norm_conj] at hp
      generalize Complex.arg (conj x * ξ) = α at hp ⊢
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_assoc,
        ← hp, Complex.ofReal_sub, sub_mul, Complex.exp_sub, mul_neg, Complex.exp_neg]
      field_simp
    rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg, neg_sub]
    ring
  · rw [Set.uIoc_of_le (by positivity)]
    refine Integrable.mul_bdd (c := 1) (f := fun p : ℝ × ℂ => spec b p.2) (hi.comp_snd _) ?_
      (.of_forall fun p => by simpa using Real.abs_cos_le_one _)
    exact Continuous.aestronglyMeasurable (by fun_prop)

/-- The three-point correlation `∫ b(u) b(u + p) b(u + q) du`. -/
private noncomputable def tri (b : ℂ → ℝ) (p q : ℂ) : ℝ := ∫ u, b u * b (u + p) * b (u + q)

/-- The average of `tri` over rotations of `(p, q)`, without the factor `1 / (2 π)`. -/
private noncomputable def avg₁ (b : ℂ → ℝ) (p q : ℂ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi,
    tri b (Complex.exp (θ * Complex.I) * p) (Complex.exp (θ * Complex.I) * q)

/-- Unnormalized integral of `tri` over all rotations and reflections (total angular mass `4π`). -/
private noncomputable def avg (b : ℂ → ℝ) (p q : ℂ) : ℝ := avg₁ b p q + avg₁ b (conj p) (conj q)

private theorem tri_swap (b : ℂ → ℝ) (p q : ℂ) : tri b q p = tri b p q := by
  simp only [tri, mul_right_comm]

private theorem tri_shift (b : ℂ → ℝ) (p q : ℂ) : tri b (-p) (q - p) = tri b p q := by
  rw [tri, ← integral_add_right_eq_self _ p, tri]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [add_neg_cancel_right, add_add_sub_cancel]
  ring

private theorem tri_translate (b : ℂ → ℝ) (x y z : ℂ) :
    ∫ u, b (u + x) * b (u + y) * b (u + z) = tri b (y - x) (z - x) := by
  rw [tri, ← integral_add_right_eq_self
    (fun u => b u * b (u + (y - x)) * b (u + (z - x))) x]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [add_add_sub_cancel]

private theorem avg_swap (b : ℂ → ℝ) (p q : ℂ) : avg b q p = avg b p q := by
  simp only [avg, avg₁, tri_swap b (_ * p), tri_swap b (_ * conj p)]

private theorem avg_shift (b : ℂ → ℝ) (p q : ℂ) : avg b (-p) (q - p) = avg b p q := by
  simp only [avg, avg₁, map_neg, map_sub, mul_neg, mul_sub, tri_shift]

private theorem avg₁_rot (b : ℂ → ℝ) {c : ℂ} (hc : ‖c‖ = 1) (p q : ℂ) :
    avg₁ b (c * p) (c * q) = avg₁ b p q := by
  have he : c = Complex.exp (Complex.arg c * Complex.I) := by
    simpa [hc] using (Complex.norm_mul_exp_arg_mul_I c).symm
  let h (θ : ℝ) := tri b (Complex.exp (θ * Complex.I) * p) (Complex.exp (θ * Complex.I) * q)
  have hp : Function.Periodic h (2 * Real.pi) := fun θ => by
    simp only [h]
    rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I = θ * Complex.I + 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_periodic]
  have hs (θ : ℝ) (v : ℂ) : Complex.exp (θ * Complex.I) * (c * v) =
      Complex.exp ((θ + Complex.arg c : ℝ) * Complex.I) * v := by
    conv_lhs => rw [he]
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have := intervalIntegral.integral_comp_add_right h (a := 0) (b := 2 * Real.pi) (Complex.arg c)
  rw [zero_add, add_comm (2 * Real.pi), hp.intervalIntegral_add_eq _ 0, zero_add] at this
  simpa only [avg₁, hs] using this

private theorem avg_rot (b : ℂ → ℝ) {c : ℂ} (hc : ‖c‖ = 1) (p q : ℂ) :
    avg b (c * p) (c * q) = avg b p q := by
  simp only [avg, map_mul, avg₁_rot b hc, avg₁_rot b ((Complex.norm_conj c).trans hc)]

private theorem avg_refl (b : ℂ → ℝ) {c : ℂ} (hc : ‖c‖ = 1) (p q : ℂ) :
    avg b (c * conj p) (c * conj q) = avg b p q := by
  simp only [avg, map_mul, avg₁_rot b hc, avg₁_rot b ((Complex.norm_conj c).trans hc),
    Complex.conj_conj, add_comm]

/-- The hypotheses on `b`: the indicator of a set of finite measure without unit distances. -/
private structure Good (b : ℂ → ℝ) : Prop where
  meas : Measurable b
  int : Integrable b
  range : ∀ u, b u = 0 ∨ b u = 1
  unit : ∀ u v, ‖u - v‖ = 1 → b u * b v = 0

private theorem Good.memLp {b : ℂ → ℝ} (h : Good b) : MemLp b 2 := by
  refine (memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).2
    (h.int.congr (.of_forall fun u => ?_))
  rcases h.range u with hu | hu <;> simp [hu]

private theorem avg_diag {b : ℂ → ℝ} (h : Good b) (p : ℂ) :
    avg b p p = 4 * ∫ ξ, spec b ξ * bes (2 * Real.pi * ‖p‖ * ‖ξ‖) := by
  have key (p : ℂ) : avg₁ b p p = 2 * ∫ ξ, spec b ξ * bes (2 * Real.pi * ‖p‖ * ‖ξ‖) := by
    have hd (θ : ℝ) : tri b (Complex.exp (θ * Complex.I) * p) (Complex.exp (θ * Complex.I) * p) =
        ∫ u, b u * b (u + Complex.exp (θ * Complex.I) * p) := by
      refine integral_congr_ae (.of_forall fun u => ?_)
      rcases h.range (u + Complex.exp (θ * Complex.I) * p) with hu | hu <;> simp [hu]
    simp only [avg₁, hd]
    rw [rot_avg h.int h.memLp, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ξ => by ring)
  rw [avg, key, key, Complex.norm_conj]
  ring

private theorem avg_unit {b : ℂ → ℝ} (h : Good b) {p : ℂ} (hp : ‖p‖ = 1) : avg b p p = 0 := by
  have key {p : ℂ} (hp : ‖p‖ = 1) : avg₁ b p p = 0 := by
    have hd (θ : ℝ) : tri b (Complex.exp (θ * Complex.I) * p)
        (Complex.exp (θ * Complex.I) * p) = 0 := by
      refine (integral_congr_ae (g := fun _ => 0) (.of_forall fun u => ?_)).trans
        (by simp)
      simp only [h.unit u (u + Complex.exp (θ * Complex.I) * p)
        (by simp [hp, Complex.norm_exp_ofReal_mul_I]), zero_mul]
    simp only [avg₁, hd, intervalIntegral.integral_zero]
  rw [avg, key hp, key ((Complex.norm_conj p).trans hp), add_zero]

private theorem int_list {ι X : Type} [MeasurableSpace X] {μ : Measure X} (L : List ι)
    (f : ι → X → ℝ) (h : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => (L.map (f · x)).sum) μ ∧
      ∫ x, (L.map (f · x)).sum ∂μ = (L.map fun i => ∫ x, f i x ∂μ).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ⟨(h i).add ih.1, by rw [integral_add (h i) ih.1, ih.2]⟩

private theorem Good.integrable_tri {b : ℂ → ℝ} (h : Good b) (x y z : ℂ) :
    Integrable fun u => b (u + x) * b (u + y) * b (u + z) := by
  have hb (v : ℂ) : ‖b v‖ ≤ 1 := by rcases h.range v with hv | hv <;> simp [hv]
  have hm := h.meas
  have hs (v : ℂ) : AEStronglyMeasurable (fun u => b (u + v)) volume :=
    Measurable.aestronglyMeasurable (by fun_prop)
  exact ((h.int.comp_add_right x).mul_bdd (c := 1) (hs y) (.of_forall fun u => hb _)).mul_bdd
    (c := 1) (hs z) (.of_forall fun u => hb _)

private theorem Good.integrable_rot {b : ℂ → ℝ} (h : Good b) (p q : ℂ) :
    IntervalIntegrable (fun θ : ℝ => tri b (Complex.exp (θ * Complex.I) * p)
      (Complex.exp (θ * Complex.I) * q)) volume 0 (2 * Real.pi) := by
  have hm := h.meas
  have hb (v : ℂ) : ‖b v‖ ≤ 1 := by rcases h.range v with hv | hv <;> simp [hv]
  have hs : StronglyMeasurable fun θ : ℝ => tri b (Complex.exp (θ * Complex.I) * p)
      (Complex.exp (θ * Complex.I) * q) := by
    refine StronglyMeasurable.integral_prod_right' (ν := volume)
      (f := fun z : ℝ × ℂ => b z.2 * b (z.2 + Complex.exp (z.1 * Complex.I) * p) *
        b (z.2 + Complex.exp (z.1 * Complex.I) * q)) (Measurable.stronglyMeasurable ?_)
    fun_prop
  refine IntervalIntegrable.mono_fun (f := fun _ => ∫ u, ‖b u‖) (by simp) hs.aestronglyMeasurable
    (.of_forall fun θ => ?_)
  refine (norm_integral_le_of_norm_le h.int.norm (.of_forall fun u => ?_)).trans (le_abs_self _)
  rw [norm_mul, norm_mul]
  exact mul_le_of_le_one_right (by positivity) (hb _) |>.trans
    (mul_le_of_le_one_right (norm_nonneg _) (hb _))

private theorem sum_avg₁_le {ι : Type} {b : ℂ → ℝ} (h : Good b) (L : List ι) (c : ι → ℝ)
    (x y z : ι → ℂ) {M ρ : ℝ} (hρ : 0 ≤ ρ)
    (H : ∀ (θ : ℝ) (u : ℂ), (L.map fun t => c t * (b (u + Complex.exp (θ * Complex.I) * x t) *
      b (u + Complex.exp (θ * Complex.I) * y t) * b (u + Complex.exp (θ * Complex.I) * z t))).sum ≤
        (Metric.ball (0 : ℂ) ρ).indicator (fun _ => M) u) :
    (L.map fun t => c t * avg₁ b (y t - x t) (z t - x t)).sum ≤
      2 * Real.pi * (M * (Real.pi * ρ ^ 2)) := by
  have h₁ (θ : ℝ) : (L.map fun t => c t * tri b (Complex.exp (θ * Complex.I) * (y t - x t))
      (Complex.exp (θ * Complex.I) * (z t - x t))).sum ≤ M * (Real.pi * ρ ^ 2) := by
    obtain ⟨hi, he⟩ := int_list (μ := volume) L (fun t u => c t *
      (b (u + Complex.exp (θ * Complex.I) * x t) * b (u + Complex.exp (θ * Complex.I) * y t) *
        b (u + Complex.exp (θ * Complex.I) * z t))) fun t => (h.integrable_tri _ _ _).const_mul _
    simp only [integral_const_mul, tri_translate, ← mul_sub] at he
    rw [← he]
    refine (integral_mono hi ?_ (H θ)).trans_eq ?_
    · exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    · rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm,
        measureReal_def, Complex.volume_ball]
      simp [hρ, mul_comm]
  have h₂ := int_list (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi))) L
    (fun t θ => c t * tri b (Complex.exp ((θ : ℝ) * Complex.I) * (y t - x t))
      (Complex.exp (θ * Complex.I) * (z t - x t))) fun t =>
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1
          (h.integrable_rot (y t - x t) (z t - x t))).const_mul _)
  simp only [integral_const_mul] at h₂
  simp only [avg₁, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
  rw [← h₂.2]
  refine (integral_mono h₂.1 (integrable_const _) h₁).trans_eq ?_
  simp [Real.pi_pos.le]

private def wts : List (ℤ × ℤ × ℤ × ℤ) := [
    (6, 0, 507971, 52442), (7, -1, 1, 77538), (7, 1, -17669, 43440), (9, -1, 32834, 61103),
    (9, 1, -66183, 41885), (10, 0, 19462, 46155), (12, -2, -37771, 97081), (12, 2, -47170, 37282),
    (14, 0, 26216, 42431), (15, -1, -142625, 47056), (15, 1, -8128, 38459),
    (16, -2, -26530, 56318), (17, -1, -79436, 44810), (17, 1, -49097, 37584),
    (19, -3, 82792, 71195), (20, -2, -64664, 48053), (20, 2, 11484, 34648),
    (21, -3, -74422, 58916), (23, -1, 16182, 40271), (23, 1, -186737, 35447),
    (24, -2, 78707, 43641), (24, 0, 20439, 37082), (24, 2, -26007, 33628), (26, -4, -1, 62252),
    (27, -3, 4115, 46429), (28, -4, -94964, 54828), (28, -2, -96836, 40717),
    (30, -4, -44384, 50420), (35, -5, -34327, 51853), (36, -6, 122905, 73766),
    (36, -2, 21357, 36888), (39, -1, -45348, 34179), (39, 1, 108556, 31735),
    (42, 0, -18365, 32241)]

/-- The certificate, by lowest vertex: the mask of the earlier neighbours of `i`, then for each
`j > i` the coefficient of `{i, j}` and those of `{i, j, k}` for `k > j`, all plus `10 ^ 7`. -/
private def forms : List (ℕ × List (ℕ × List ℕ)) := [
    (0, [(9978113, [9994043, 10000000, 9980393, 10000000, 9994683, 10019905, 10000000, 10000000,
    10034020, 10000000, 9970961, 10000000, 10000000, 10000000, 10000000, 10028379, 10000000,
    10000000, 10002416]), (10011977, [10000000, 10000000, 9981609, 10000000, 10000000, 10008597,
    10000000, 9980106, 10000000, 10003772, 10000000, 10009506, 10000000, 9993553, 10000000,
    10000000, 10000000, 9990910, 10013947]), (10000000, []), (9987895, [10000000, 10000000,
    10022078, 10017003, 10000000, 10000000, 9991434, 10049745, 10000000, 9969804, 10008038,
    9966030, 10000000, 9949888, 10000000, 10064703, 10006916, 10043605, 9997584]), (9882452,
    [10000000, 10056465, 10056496, 10000000, 10088828, 10000000, 10012412, 10000000, 10000000,
    10011905, 10018772, 10027069, 10000000, 10000000, 10000000, 10002279, 10040330]), (9986104,
    [9994302, 10000000, 10000000, 10036012, 10006828, 10030070, 10000000, 9901372, 10000000,
    9975466, 9978699, 9996647, 10000000, 10015459, 10006875, 10025985]), (9983125, [10000000,
    10000000, 10000000, 10061383, 10000000, 10000000, 10053922, 10000000, 9980280, 10000795,
    10005854, 10000000, 10000000, 9982549, 10003147, 9970086]), (9918824, [10000000, 10000000,
    10000000, 10037429, 10000000, 10071551, 9971319, 10000000, 10013984, 10045814, 10000000,
    10065373, 10000000, 10093017, 10004430]), (10000000, []), (9959993, [10000000, 9969956,
    10000000, 10070752, 10068435, 10006489, 10000000, 10014189, 10000000, 10033357, 10003468,
    9967706, 10004375]), (9883773, [10027939, 10000000, 10023981, 10000000, 10030095, 10043086,
    10000000, 10000000, 10066027, 10012168]), (9988046, [10000000, 10000000, 9968033, 9982298,
    9964295, 9960274, 10000000, 10000000, 10032475, 10000000, 9994045]), (10000000, []),
    (9959210, [9982875, 9994114, 9997694, 10000000, 10000000, 9995707]), (10071143, [10000000,
    10000000, 9968521, 10000000, 10000000, 9962576, 10000000, 9947113]), (10025399, [10000000,
    10000000, 10000000, 9970886, 10000000, 10037424]), (10008895, [10000000, 10000000, 10006764,
    10013397, 10000000, 9963240]), (9993119, [10000000, 9955474, 10000000, 9986603]), (10000000,
    []), (9933088, [10057569, 10000000, 9969810]), (9978581, []), (9882509, [10059460]),
    (10032330, [])]),
    (0, [(10051934, [10000000, 10000000, 10000000, 10003472, 10000000, 9985668, 9999881, 9995522,
    9997711, 10001161, 10000000, 10000000, 10000000, 9996883, 9991467, 9987876, 9953184,
    9971049]), (10072813, [10000000, 10000000, 10011939, 9966675, 10000000, 10008348, 9997778,
    9990501, 9973045, 10000000, 10000000, 10000000, 10000000, 9996408, 9958530, 10000000,
    9943972, 9997744]), (10077743, [10000000, 10000000, 9974634, 9987203, 9989203, 10000000,
    9997397, 10038320, 9978721, 10000000, 10000000, 9967230, 10000000, 9982220, 9937757,
    9973654]), (10000000, []), (9996148, [10009693, 10004797, 10017870, 10023995, 10002182,
    9996335, 10000000, 10000000, 10000000, 9992176, 10006129, 10003576, 9963014, 9995019]),
    (10004666, [10000000, 10000000, 10000000, 9997713, 10000000, 10000000, 10000000, 10000000,
    9995741, 10028956, 10009126, 10056420, 10000000, 10012674, 9988436]), (10012379, [10002615,
    10000000, 10000000, 9963838, 10000000, 10000000, 10000000, 10000000, 10014555, 9978536,
    10059344, 9989810, 10000000, 10009792]), (9963169, [10000000, 10000000, 10000000, 10000000,
    10000000, 10000000, 10000000, 10026492, 9997385, 10023738, 10013409]), (9974006, [10000000,
    10028882, 10021279, 10000000, 10000000, 10020449, 10000000, 10009685, 10000000, 9971526,
    10000000, 10026031]), (10004890, [10010255, 10000000, 10000000, 10000000, 9998303, 10006897,
    10000000, 10000000, 9995530]), (10003286, [10000000, 10000000, 10000000, 9954712, 10013414,
    10015141, 10021966]), (10000000, []), (10000000, []), (10000000, []), (10055071, [10000000,
    10000000, 9997745, 9966112, 9987326, 9973969]), (9967739, [10000000, 10020109, 10011543,
    10000000, 9990208]), (10004091, [9983207, 10017354, 10000000, 10011564]), (10007316, []),
    (10035546, [10002256]), (9965673, []), (10021357, []), (10000000, [])]),
    (0, [(10000000, []), (10000000, []), (9994865, [10000000, 10000000, 9978385, 10000209,
    9955987, 10000000, 9995595, 10000000, 10000000, 10000000, 10045679, 10025334, 10000000,
    9989236, 10000000, 10016793]), (9988491, [10000000, 10008868, 9991132, 10001706, 10000000,
    10000000, 10000000, 10008265, 10000000, 9999355, 10001061, 10000000, 10006331, 10002182]),
    (10000000, []), (10033713, [9967493, 10000000, 10000000, 9987902, 10000000, 10000000,
    10000000, 10000000, 10000000, 10000000, 9997527, 10065644]), (10054494, [10000000, 10000000,
    9997818, 10000000, 10008265, 10000000, 9969788, 9979986, 10000000, 10000973, 9993931,
    10010590]), (10079286, [10000000, 9991259, 10000000, 10014413, 10000000, 10000298, 10000000,
    10000000, 9971213, 10034500, 9993063, 9950904]), (10108556, [10002289]), (10009188,
    [10000000, 10000000, 10000000, 9998952, 9991132, 10000000, 10013135, 10000000, 10001234]),
    (10011484, []), (9942891, [10000000, 10023719, 10047639, 10000000, 10016325, 10001206]),
    (10000000, []), (9950499, [10000000, 10000000, 10006506, 10026595, 10011017]), (9974666,
    [10000000, 9996109, 9991048]), (9954652, [10000000, 10012124]), (10020176, [10000000,
    10000000, 10049096]), (9929806, [10021388]), (9978281, []), (9981635, []), (10016182, [])]),
    (5, [(10000000, []), (10000000, []), (9957172, [9975023, 10000000, 9993412, 9977159, 9986171,
    10035703, 10002279, 9970827, 10009803, 10000000, 10045784, 10062250, 10000000, 10037766,
    10013621, 9991337]), (10059772, [10000000, 10000000, 10000000, 9928737, 10000000, 9979972,
    10022785, 10000000, 10000000, 9950670, 9960615, 10000000, 10000000, 10050131, 10032880]),
    (10000000, []), (10109576, [10000000, 9984356, 10019720, 10000000, 9964203, 9934421,
    10000000, 9924469, 9937361, 10000000, 10045169, 9987179]), (10101993, [10000000, 9986921,
    9971154, 10019204, 10000000, 10000000, 10000000, 9946020, 10000000, 9971204, 9981109,
    9980833]), (10012624, [10020590, 10000000, 9991085, 10000000, 10000000, 10000000, 10000000,
    10000000, 9936549, 10004631]), (9961666, [10000000, 10000000, 9955732, 10000000, 9998450,
    10000000, 10000000, 10000000, 10038171]), (10023352, [9993376, 9960408, 10000000, 9974919,
    9984201, 10000000, 9986624, 9995570]), (9977624, [9938080, 10000000, 10050552, 10000000,
    10000000, 10016536, 10012000, 10016898]), (10129320, [10000000, 10000000, 9941529, 10000000,
    10000000, 10002325]), (10000000, []), (10038194, [10000000, 10000000, 10005109, 9970875,
    9988605]), (10008301, [10000000, 10008827, 9979969, 10014884]), (10000000, []), (9912628,
    [10082950]), (9914692, []), (9856847, []), (9991872, [])]),
    (12, [(10000000, []), (10000000, []), (9959600, [10000000, 10000000, 10000000, 10000179,
    10000000, 9998843, 9976987, 10000000, 10013468, 10000000, 10004120, 9974846, 10000000,
    10039448, 10047789, 9987795]), (10020306, [10004135, 10000000, 10000000, 9958492, 9980280,
    9964350, 10007389, 10000000, 10000000, 10000000, 9994829, 9995634, 10000000, 9997196,
    10006624]), (9989056, [10000000, 10013640, 10027192, 10000000, 10026841, 9986041, 10001386,
    10000000, 10007722, 10033900, 10038748, 9939316, 10015928, 9993093]), (10000000, []),
    (10025633, [10012805, 10000000, 10005454, 10000000, 9985357, 10000000, 10000000, 9985116,
    10003744, 10020031]), (9959957, [10000000, 10000000, 9986133, 9994837, 10000000, 10017141,
    10004699, 10000000, 10013692, 10000000, 9971621]), (9983173, [9978185, 10019870, 10000000,
    10000000, 9991167, 9965128, 10064372, 10017246, 10040661]), (9972657, [10013602, 9999879,
    10000000, 10000000, 9973042, 10033371, 10022519, 10025638]), (9998656, [10000000, 10000000,
    10001206, 9917775, 10000000, 9967544, 9998766, 10006735]), (9973835, [10000000, 10000000,
    9944700, 10026331, 10016339, 10018533]), (10000000, []), (9975588, [9970411, 10008730,
    10000000, 10018572]), (10138623, [10000000, 10000000, 10013234]), (9904112, [9978011,
    10000000, 10010206]), (10000504, []), (9890074, []), (10005817, [])]),
    (26, [(10000000, []), (9952206, [10000000, 10000000, 10000000, 10000000, 10000000, 9997411,
    10000000, 10000000, 9981420, 10047766, 10000000, 10005307, 10000000, 9973011, 10018598]),
    (10016502, [9981207, 10000000, 10000000, 9947031, 9968819, 10000000, 9974849, 10000000,
    10000747, 10000000, 10042634, 10000000, 10000000, 10023159]), (10004009, [10000000, 10000000,
    9995754, 10000000, 10000000, 10028502, 9947428, 9995347, 10000000, 10026845, 10000000,
    9990676, 9998805]), (9977149, [10000000, 9965389, 10013745, 10000000, 9993886, 9989228,
    10000000, 10000000, 9980637, 10000000, 10016123, 10017490]), (10000000, []), (9966210,
    [10000000, 10000000, 9983861, 10019524, 10024139, 10000000, 10003686, 10000000, 9992080]),
    (9971140, [10000000, 10000000, 10000000, 10035116, 10000000, 10000000, 10000000, 10004396,
    10031680]), (10000000, []), (10053192, [10000000, 10000000, 10000000, 9904744, 10000000,
    9920547, 10004470]), (9959125, [10000000, 10000000, 10011303, 10000000, 9997468, 10039580]),
    (9915125, [10000000, 9959369, 10000000, 10000000, 9989036]), (10000000, []), (10005446,
    [10000000, 10000000, 9995369]), (10000000, []), (10074210, []), (9885253, []), (10026216,
    [])]),
    (48, [(10010585, [10000000, 10000000, 10000000, 10019480, 10000000, 9981345, 10033433,
    10000000, 9986271, 10004402, 10030122, 10033871, 10000000, 10006174, 9995174]), (10051680,
    [10000000, 10000000, 10000000, 9944819, 9984908, 10000000, 10001550, 10000000, 10022718,
    10037933, 10027540, 9955918, 10000000, 9946770]), (9989362, [10000000, 10027842, 9985470,
    10000000, 10049203, 10012055, 9996479, 9973209, 10049183, 10065409, 9951729, 10022844,
    9964746]), (9927627, [10000000, 9986212, 10030801, 10049918, 10013586, 10040146, 10000000,
    10040871, 10027540, 10016092, 10054546, 10009956]), (10001075, [9975157, 10002485, 9995722,
    10000000, 10004276, 9991091, 10000000, 9983102, 10023455, 9988000]), (10000395, [10000000,
    10000000, 9995776, 10012053, 10003970, 9987268, 10003665, 10000000, 9974116]), (10032541,
    [9982476, 10022967, 10000000, 9998440, 10013732, 10000000, 9966533, 9974646, 9970103]),
    (9937028, [10032580, 9981408, 10018338, 10000000, 9949753, 10058169, 10000000, 10050247]),
    (9973626, [10000000, 10000000, 10007210, 9969344]), (10008850, [10000000, 10000000, 9983523,
    9988058, 10006072, 10009949]), (9971245, [10000000, 9960354, 10026139, 10021816, 10021474]),
    (9923071, [9974362, 10038882, 9977481, 10042756]), (10027087, [10000000, 10000000,
    10001666]), (9983381, [9944908]), (10070629, []), (9979273, []), (10000000, [])]),
    (4, [(10000000, []), (10000000, []), (10000000, []), (10026220, [10000000, 9980474, 9984877,
    10000000, 10027099, 10047034, 10000000, 9967120, 10000000, 9969467]), (10000000, []),
    (10039629, [10005317, 10000000, 10000000, 9997251, 10001492, 10013810, 10000000, 9948780,
    9972172]), (9984366, [10000000, 9981433, 9987994, 10000000, 10086860, 10000000, 9977156,
    9984859, 10009324]), (10000000, []), (9982521, [10000000, 10000000, 9989163, 10000000,
    10043191, 10033865]), (9929771, [10000000, 10014194, 10000000, 10043671, 10020905,
    10010594]), (9998299, [9984072, 10000000, 9947378, 9991850, 10001195]), (9986773, [10000000,
    10000000, 10015674]), (10000000, []), (10010800, []), (9978221, [10053782]), (9985210, [])]),
    (136, [(10049425, [10000000, 10000000, 10000000, 10000000, 9997818, 10002615, 10000000,
    10004154, 9981079, 9962747, 10024390, 10000000, 10000000, 9997721]), (10000000, []),
    (10000000, []), (10043900, [10000000, 9967162, 9998474, 10000000, 10007790, 9989509,
    10006800, 10000000, 10000000, 10000000, 10013376]), (10053331, [10000000, 9974054, 10000000,
    9989838, 9989445, 10000000, 9966074, 10000000, 10002890]), (10083104, [9929725, 10000000,
    9961238, 10000000, 10043724, 9964574, 10000000, 9959046]), (9994323, [10000000, 10000000,
    9975710, 10022578, 10000000, 10000000, 10008747, 10025081]), (10000000, []), (9957687,
    [10000000, 10026472, 10087890, 10000000, 10021612, 10015799]), (10029151, [10002804,
    10002909, 10000000, 9989023]), (9885221, [10000000, 10000000, 10089397]), (9927252,
    [10000000, 10000000, 10048874]), (10000000, []), (9915637, [10039592]), (9929478, [])]),
    (129, [(10000000, []), (10031431, [9973851, 10000000, 9993540, 10000000, 9966885, 9986204,
    10000000, 10000000, 10001983]), (10036550, [10000000, 10000000, 9973616, 9970878, 9969878,
    9976031, 10025092, 10000000, 9999712]), (10000000, []), (10035686, [10012588, 9953451,
    10006859, 10000000, 9989518, 9982076, 9993125, 10000000, 9997721]), (10039388, [10000000,
    10000000, 9979266, 9977065, 10000000, 9993566, 9991735, 9959254]), (10138165, [10000000,
    10000000, 9938818, 9947854, 10009075]), (10066585, [10000000, 9953281, 9975826, 10025741,
    10005583, 9961533]), (10085846, [9956395, 9921870, 9974015, 10000000, 9984262]), (9996088,
    [10000000, 10000000, 10019163]), (10021918, [10030775, 10000000, 9988272]), (9995435, []),
    (10025316, [10045612]), (10040746, [])]),
    (912, [(10000000, []), (10086560, [10000000, 9968532, 10004930, 9978618, 10000000, 9974793,
    9978174, 10000000, 9989926, 10000000, 9996341]), (10013672, [9971166, 10036481, 10000000,
    10000000, 9976982, 9971154, 10028544, 10000250, 10001711]), (10062040, [9955529, 9958085,
    10000000, 10000000, 9989930, 9960175, 10019282, 9996356, 9971866]), (9988877, [10000000,
    10000000, 9966741, 9936921, 10000000, 9930214, 9997358, 9925761]), (10055482, [10000000,
    10000000, 9903243, 9977849, 9956526, 10011835]), (10000000, []), (10082005, [9940806,
    9950778, 10003646, 9976542, 9950536]), (10164647, [10000000, 10000000, 9986471]), (10044001,
    [9936238, 10000000, 9997052]), (10033435, []), (10036800, [10023961]), (10065691, [])]),
    (1312, [(9968859, [10000000, 10011546, 10038550, 10071805, 10036699, 10000000, 9961134,
    10000000, 10006539]), (9981348, [10000000, 10000000, 10000000, 10035694, 10000000, 10000000,
    9980474, 10026042]), (9997147, [9961450, 10002163, 10018229, 10000000, 10008663, 9997818,
    9986379]), (9973993, []), (9893029, [10000000, 10000000, 10058033, 10071195, 10027081]),
    (9907891, [10000000, 10011395, 10130161, 10029125]), (10000000, []), (9956416, []), (9933489,
    [9996953]), (9969555, []), (10000000, []), (10000000, [])]),
    (128, [(10000000, []), (9955616, [9988454, 10031468, 10032838]), (10021091, [10000000,
    10000000, 10015123, 10015900, 10000000, 9995048, 10000000, 10052931]), (9997475, [10000000,
    10000000, 9965364, 10000000, 9977322]), (9977417, [10000000, 9995203, 10000000, 10045357,
    10000000, 10015092]), (9959673, [9989410, 10000000, 10018530, 10000000, 10012821]), (9997360,
    []), (10000000, []), (10008197, []), (10000000, []), (9987714, [])]),
    (4609, [(9989540, [10005957, 10000000, 10031500, 10000000, 10000000, 10004526, 10000000,
    10029039]), (10039666, [10000000, 10000000, 9998946, 9951941, 10000000, 9929231, 9994245]),
    (10000000, []), (9975046, [10000000, 9911725, 10038664, 10032473, 10042404]), (9990138,
    [9986053, 9991386, 10007859, 10026779]), (10063647, [10000000, 10000000, 9966320]),
    (10016685, [9991800]), (10029238, []), (9987041, []), (10000000, [])]),
    (34, [(10064668, [10000000, 10000000, 10000000, 9950219, 10000000, 9993826, 9982253,
    10076060]), (10002666, [10000000, 10000000, 10027949, 10011579, 10019745, 10001189]),
    (9938285, [10000000, 9999596, 10045549, 10004068, 10003617, 9994537]), (10000000, []),
    (9997960, [10000000, 10000000, 9998334]), (9952406, [9980801, 10000000, 10005615]),
    (10052276, []), (9973742, [10015020]), (10001266, [])]),
    (134, [(10000000, []), (10000000, []), (10041962, [9930823, 10000000, 9980845, 10010970,
    10034296]), (10134177, [10000000, 10000000, 10030330]), (10000000, []), (10050861, []),
    (9986439, [10029715]), (9946304, [])]),
    (41224, [(10000000, []), (10000000, []), (10010359, [10000000, 10000000, 10019191]),
    (9941255, [10043650]), (9927930, []), (9920634, []), (10000000, [])]),
    (99344, [(10000000, []), (10088198, [10000000, 10000000, 9956914]), (9861864, [9999599,
    10000000, 10046650]), (9911522, []), (9952333, [10016885]), (9991147, [])]),
    (215072, [(10034809, [10000000, 10000000, 9993703]), (9975474, [9953861, 10000000, 9999654]),
    (10063052, []), (9978888, [9993105]), (10014553, [])]),
    (9, [(10000000, []), (10000000, []), (9918585, []), (10000000, [])]),
    (561312, [(9980520, []), (10000000, []), (9959463, [])]),
    (524544, [(10000000, []), (10000000, [])]),
    (3151872, [(9939104, [])]),
    (2695168, [])]

/-- The coefficients of the single vertices, plus `10 ^ 7`. -/
private abbrev CertRow := ℕ × List ℕ

private def lin0 : List CertRow :=
    [(10090098, []), (9962743, []), (9993037, []), (10081159, []), (10077095, []), (10165800,
    []), (10011880, []), (10063984, []), (10067689, []), (9897090, []), (9922830, []), (10077494,
    []), (10033512, []), (9995226, []), (10033266, []), (9975400, []), (10108345, []), (10126440,
    []), (10063851, []), (9989612, []), (10180919, []), (10009980, []), (10160439, []),
    (10021178, [])]

/-- For each triple in `forms`, the congruence that brings it to its normal form. -/
private def codes : List (List (List ℕ)) := [
    [[4, 0, 4, 0, 4, 13, 0, 0, 13, 0, 62, 0, 0, 0, 0, 4, 0, 0, 62], [0, 0, 55, 0, 0, 55, 0, 4, 0,
    62, 0, 40, 0, 40, 0, 0, 0, 62, 29], [], [0, 0, 4, 4, 0, 0, 55, 62, 0, 40, 40, 40, 0, 40, 0,
    4, 29, 29, 48], [0, 19, 10, 0, 10, 0, 19, 0, 0, 40, 10, 40, 0, 0, 0, 29, 29], [66, 0, 0, 4,
    46, 66, 0, 40, 0, 40, 40, 40, 0, 66, 66, 29], [0, 0, 0, 55, 0, 0, 49, 0, 49, 49, 55, 0, 0,
    48, 48, 48], [0, 0, 0, 19, 0, 49, 49, 0, 49, 46, 0, 19, 0, 48, 48], [], [0, 10, 0, 49, 49,
    40, 0, 40, 0, 48, 33, 48, 48], [19, 0, 49, 0, 10, 19, 0, 0, 19, 66], [0, 0, 49, 49, 49, 49,
    0, 0, 39, 0, 48], [], [4, 4, 4, 0, 0, 13], [0, 0, 4, 0, 0, 29, 0, 39], [0, 0, 0, 4, 0, 39],
    [0, 0, 4, 13, 0, 39], [0, 4, 0, 39], [], [39, 0, 39], [], [39], []],
    [[0, 0, 0, 69, 0, 53, 43, 53, 53, 53, 0, 0, 0, 6, 21, 69, 42, 53], [0, 0, 35, 38, 0, 58, 53,
    53, 53, 0, 0, 0, 0, 38, 38, 0, 53, 53], [0, 0, 53, 53, 38, 0, 53, 53, 53, 0, 0, 38, 0, 38,
    57, 53], [], [33, 38, 58, 38, 53, 53, 0, 0, 0, 38, 38, 38, 33, 53], [0, 0, 0, 38, 0, 0, 0, 0,
    2, 2, 2, 38, 0, 38, 38], [2, 0, 0, 38, 0, 0, 0, 0, 2, 2, 38, 38, 0, 38], [0, 0, 0, 0, 0, 0,
    0, 2, 70, 38, 38], [0, 38, 38, 0, 0, 2, 0, 2, 0, 38, 0, 38], [38, 0, 0, 0, 2, 2, 0, 0, 38],
    [0, 0, 0, 2, 2, 2, 2], [], [], [], [0, 0, 38, 38, 53, 53], [0, 57, 38, 0, 53], [33, 38, 0,
    53], [], [38], [], [], []],
    [[], [], [0, 0, 18, 67, 9, 0, 53, 0, 0, 0, 18, 9, 0, 66, 0, 53], [0, 18, 18, 9, 0, 0, 0, 9,
    0, 18, 9, 0, 66, 18], [], [67, 0, 0, 38, 0, 0, 0, 0, 0, 0, 38, 38], [0, 0, 53, 0, 31, 0, 31,
    48, 0, 38, 38, 53], [0, 38, 0, 45, 0, 2, 0, 0, 66, 38, 53, 53], [38], [0, 0, 0, 17, 17, 0, 2,
    0, 38], [], [0, 18, 9, 0, 66, 29], [], [0, 0, 33, 53, 53], [0, 66, 53], [0, 18], [0, 0, 38],
    [38], [], [], []],
    [[], [], [66, 0, 8, 8, 23, 53, 53, 23, 66, 0, 8, 23, 0, 66, 33, 53], [0, 0, 0, 30, 0, 53, 25,
    0, 0, 48, 30, 0, 0, 53, 53], [], [0, 70, 53, 0, 70, 7, 0, 22, 70, 0, 7, 53], [0, 38, 38, 25,
    0, 0, 0, 48, 0, 38, 53, 53], [38, 0, 25, 0, 0, 0, 0, 0, 38, 33], [0, 0, 17, 0, 17, 0, 0, 0,
    38], [64, 17, 0, 17, 17, 0, 2, 38], [66, 0, 39, 0, 0, 29, 29, 29], [0, 0, 30, 0, 0, 53], [],
    [0, 0, 53, 53, 53], [0, 66, 33, 53], [], [38], [], [], []],
    [[], [], [0, 0, 0, 69, 0, 53, 25, 0, 2, 0, 69, 42, 0, 53, 53, 53], [34, 0, 0, 38, 38, 25, 64,
    0, 0, 0, 57, 38, 0, 53, 53], [0, 31, 53, 0, 31, 2, 70, 0, 31, 57, 38, 53, 53, 53], [], [38,
    0, 25, 0, 2, 0, 0, 33, 38, 53], [0, 0, 17, 17, 0, 17, 2, 0, 38, 0, 38], [64, 17, 0, 0, 17, 2,
    2, 38, 38], [33, 10, 0, 0, 33, 29, 29, 29], [0, 0, 69, 57, 0, 53, 53, 53], [0, 0, 57, 53, 53,
    53], [], [33, 33, 0, 53], [0, 0, 38], [38, 0, 38], [], [], []],
    [[], [0, 0, 0, 0, 0, 43, 0, 0, 6, 21, 0, 42, 0, 42, 53], [58, 0, 0, 38, 58, 0, 42, 0, 64, 0,
    57, 0, 0, 53], [0, 0, 7, 0, 0, 7, 22, 7, 0, 42, 0, 53, 53], [0, 53, 38, 0, 57, 2, 0, 0, 57,
    0, 57, 53], [], [0, 0, 17, 17, 17, 0, 42, 0, 38], [0, 0, 0, 17, 0, 0, 0, 38, 38], [], [0, 0,
    0, 42, 0, 53, 53], [0, 0, 57, 0, 53, 53], [0, 57, 0, 0, 53], [], [0, 0, 6], [], [], [], []],
    [[0, 0, 0, 21, 0, 6, 21, 0, 6, 21, 21, 42, 0, 42, 53], [0, 0, 0, 42, 38, 0, 42, 0, 20, 11,
    57, 42, 0, 53], [0, 70, 42, 0, 70, 42, 6, 6, 70, 42, 42, 42, 53], [0, 38, 38, 25, 57, 56, 0,
    2, 57, 42, 57, 53], [57, 34, 25, 0, 47, 64, 0, 57, 57, 57], [0, 0, 42, 6, 17, 21, 42, 0, 42],
    [64, 42, 0, 17, 17, 0, 2, 42, 38], [57, 47, 11, 0, 57, 29, 0, 29], [0, 0, 21, 42], [0, 0, 57,
    42, 57, 53], [0, 57, 57, 57, 53], [57, 57, 57, 53], [0, 0, 6], [42], [], [], []],
    [[], [], [], [0, 67, 9, 0, 18, 9, 0, 66, 0, 66], [], [25, 0, 0, 25, 31, 71, 0, 38, 38], [0,
    4, 4, 0, 66, 0, 29, 29, 66], [], [0, 0, 33, 0, 29, 29], [0, 66, 0, 29, 29, 48], [66, 0, 66,
    29, 66], [0, 0, 53], [], [], [39], []],
    [[0, 0, 0, 0, 70, 7, 0, 22, 70, 7, 7, 0, 0, 48], [], [], [0, 25, 25, 0, 25, 25, 57, 0, 0, 0,
    48], [0, 7, 0, 25, 70, 0, 7, 0, 7], [4, 0, 4, 0, 33, 62, 0, 29], [0, 0, 30, 57, 0, 0, 29,
    48], [], [0, 33, 13, 0, 29, 48], [33, 66, 0, 29], [0, 0, 21], [0, 0, 39], [], [39], []],
    [[], [19, 0, 10, 0, 10, 19, 0, 0, 19], [0, 0, 25, 25, 25, 55, 47, 0, 38], [], [19, 10, 10, 0,
    66, 19, 29, 0, 29], [0, 0, 55, 47, 0, 29, 29, 48], [0, 0, 19, 19, 29], [0, 33, 10, 29, 29,
    33], [66, 19, 66, 0, 66], [0, 0, 53], [47, 0, 39], [], [39], []],
    [[], [0, 25, 25, 25, 0, 25, 57, 0, 42, 0, 48], [25, 25, 0, 0, 31, 57, 2, 57, 38], [4, 4, 0,
    0, 33, 62, 29, 29, 33], [0, 0, 69, 42, 0, 29, 29, 48], [0, 0, 57, 11, 29, 29], [], [33, 33,
    33, 29, 33], [0, 0, 21], [57, 0, 39], [], [39], []],
    [[0, 25, 25, 6, 25, 0, 42, 0, 42], [0, 0, 0, 7, 0, 0, 7, 42], [4, 4, 4, 0, 57, 62, 29], [],
    [0, 0, 57, 42, 57], [0, 57, 57, 57], [], [], [42], [], [], []],
    [[], [4, 4, 4], [0, 0, 4, 4, 0, 62, 0, 4], [0, 0, 4, 0, 62], [0, 33, 0, 62, 0, 66], [66, 0,
    66, 0, 66], [], [], [], [], []],
    [[4, 0, 4, 0, 0, 13, 0, 62], [0, 0, 55, 4, 0, 62, 62], [], [0, 33, 4, 33, 62], [66, 19, 66,
    19], [0, 0, 11], [47], [], [], []],
    [[0, 0, 0, 42, 0, 53, 53, 42], [0, 0, 57, 38, 53, 53], [0, 57, 53, 53, 53, 57], [], [0, 0,
    38], [38, 0, 38], [], [2], []],
    [[], [], [66, 0, 66, 53, 66], [0, 0, 53], [], [], [2], []],
    [[], [], [0, 0, 53], [53], [], [], []],
    [[], [0, 0, 21], [38, 0, 42], [], [2], []],
    [[0, 0, 6], [42, 0, 42], [], [42], []],
    [[], [], [], []],
    [[], [], []],
    [[], []],
    [[]],
    []]

/-- Coordinates of a point `a + b ω + (c + d ω) η`, or a pair `(r, s)` standing for `r + s √33`. -/
private abbrev Quad := ℤ × ℤ × ℤ × ℤ

private def pts : List Quad := [
    (-1, 2, 1, -1), (0, -1, 1, 1), (0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1),
    (0, 0, 2, 0), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, -1), (0, 1, 1, 0), (0, 1, 1, 1),
    (0, 2, 0, 0), (0, 2, 1, -1), (1, -1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0),
    (1, 0, 1, 1), (1, 1, -1, 0), (1, 1, 0, 0), (1, 2, -1, 0), (1, 2, 0, 0), (2, 1, -1, 0)]

private def rot (z : Quad) : Quad := (-z.2.1, z.1 + z.2.1, -z.2.2.2, z.2.2.1 + z.2.2.2)

private def refl (z : Quad) : Quad := (z.2.2.1 + z.2.2.2, -z.2.2.2, z.1 + z.2.1, -z.2.1)

private def diff (x y : Quad) : Quad :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

/-- `6 |z|² = r + s √33`, as the pair `(r, s)`. -/
private def nsq (z : Quad) : Quad :=
  (6 * (z.1 * z.1 + z.1 * z.2.1 + z.2.1 * z.2.1 + z.2.2.1 * z.2.2.1 + z.2.2.1 * z.2.2.2 +
      z.2.2.2 * z.2.2.2) +
    10 * (z.1 * z.2.2.1 + z.1 * z.2.2.2 + z.2.1 * z.2.2.2) +
    5 * (z.2.1 * z.2.2.1 - z.1 * z.2.2.2), z.2.1 * z.2.2.1 - z.1 * z.2.2.2, 0, 0)

private def rotN : ℕ → Quad × Quad → Quad × Quad
  | 0, x => x
  | n + 1, x => rotN n (rot x.1, rot x.2)

/-- The action of the 72 congruences and relabellings on a triangle `(0, p, q)`. -/
private def act (code : ℕ) (x : Quad × Quad) : Quad × Quad :=
  let x := if 36 ≤ code then (x.2, x.1) else x
  let x := if code / 12 % 3 = 0 then x
    else if code / 12 % 3 = 1 then (diff (0, 0, 0, 0) x.1, diff x.2 x.1)
    else (diff x.1 x.2, diff (0, 0, 0, 0) x.2)
  let x := if code / 6 % 2 = 0 then x else (refl x.1, refl x.2)
  rotN (code % 6) x

/-- A term `(i, j, k, c, code)` of the certificate: `c` times the indicator of `{i, j, k}`. -/
private abbrev Term := ℕ × ℕ × ℕ × ℤ × ℕ

private def pt (i : ℕ) : Quad := pts.getD i (0, 0, 0, 0)

private def termsL (i j : ℕ) : ℕ → List ℕ → List ℕ → List Term
  | _, [], _ => []
  | k, a :: l, cs => (i, j, k, (a : ℤ) - 10000000, cs.headD 0) :: termsL i j (k + 1) l cs.tail

private def termsQ (i : ℕ) : ℕ → List (ℕ × List ℕ) → List (List ℕ) → List Term
  | _, [], _ => []
  | j, a :: q, cs => (i, j, j, (a.1 : ℤ) - 10000000, 0) ::
      (termsL i j (j + 1) a.2 (cs.headD []) ++ termsQ i (j + 1) q cs.tail)

private def termsF : ℕ → List (ℕ × List (ℕ × List ℕ)) → List (List (List ℕ)) → List Term
  | _, [], _ => []
  | i, r :: f, cs => termsQ i (i + 1) r.2 (cs.headD []) ++ termsF (i + 1) f cs.tail

private def termsS : ℕ → List (ℕ × List ℕ) → List Term
  | _, [] => []
  | i, a :: q => (i, i, i, (a.1 : ℤ) - 10000000, 0) :: termsS (i + 1) q

private def terms : List Term := termsS 0 lin0 ++ termsF 0 forms codes

/-- A congruence class: `(true, 6|p|², 0)` (via `nsq`) for the pair `{0, p}` and `(false, p, q)`
for the triangle `{0, p, q}` in normal form. -/
private abbrev Key := Bool × Quad × Quad

private def key (t : Term) : Key :=
  if t.2.1 = t.2.2.1 then (true, nsq (diff (pt t.2.1) (pt t.1)), (0, 0, 0, 0))
  else (false, act t.2.2.2.2 (diff (pt t.2.1) (pt t.1), diff (pt t.2.2.1) (pt t.1)))

/-- `n` passed on in evaluated form. -/
private def force {β : Type} (n : ℕ) (c : ℕ → β) : β :=
  match n with
  | .zero => c .zero
  | .succ m => c (.succ m)

/-- Sums of coefficient lists, all entries being shifted by `10 ^ 7`. -/
private def addL {β : Type} : List ℕ → List ℕ → (List ℕ → β) → β
  | [], m, c => c m
  | a :: l, [], c => c (a :: l)
  | a :: l, b :: m, c => force (Nat.sub (Nat.add a b) 10000000) fun x =>
      addL l m fun t => c (x :: t)

private def addQ {β : Type} : List (ℕ × List ℕ) → List (ℕ × List ℕ) →
    (List (ℕ × List ℕ) → β) → β
  | [], r, c => c r
  | a :: q, [], c => c (a :: q)
  | (a, l) :: q, (b, m) :: r, c => force (Nat.sub (Nat.add a b) 10000000) fun x =>
      addL l m fun l' => addQ q r fun t => c ((x, l') :: t)

private def addH {β : Type} : List ℕ → List (ℕ × List ℕ) → (List (ℕ × List ℕ) → β) → β
  | [], r, c => c r
  | a :: l, [], c => addH l [] fun t => c ((a, []) :: t)
  | a :: l, (b, m) :: r, c => force (Nat.sub (Nat.add a b) 10000000) fun x =>
      addH l r fun t => c ((x, m) :: t)

/-- Runs through the independent sets `S`; `q` is the part of the certificate that is still
undecided once the vertices of `S` are chosen, and `v` the part that is decided. -/
private def dfs : List (ℕ × List (ℕ × List ℕ)) → ℕ → ℕ → List (ℕ × List ℕ) → ℕ → Bool
  | [], _, _, [], v => Nat.ble v 10250000
  | [], _, _, _ :: _, _ => false
  | _ :: _, _, _, [], _ => false
  | (m, r) :: f, i, S, (a, l) :: q, v => force (Nat.succ i) fun i' => dfs f i' S q v &&
      (cond (Nat.beq (Nat.land S m) 0)
        (addQ q r fun q₁ => addH l q₁ fun q₂ => force (Nat.sub (Nat.add v a) 10000000) fun v' =>
          force (Nat.lor S (Nat.pow 2 i)) fun S' => dfs f i' S' q₂ v') true)

/-- The masks in `forms` mark unit distances. -/
private def masksOK : ℕ → List (ℕ × List (ℕ × List ℕ)) → Bool
  | _, [] => true
  | i, r :: f => decide (r.1 < 2 ^ 24) && (List.range 24).all (fun j =>
      !r.1.testBit j || decide (nsq (diff (pt i) (pt j)) = (6, 0, 0, 0))) && masksOK (i + 1) f

private def ins (k : Key) (c : ℤ) : List (Key × ℤ) → List (Key × ℤ)
  | [] => [(k, c)]
  | e :: l => if e.1 = k then (k, e.2 + c) :: l else e :: ins k c l

private def merge : List (Key × ℤ) → List (Key × ℤ)
  | [] => []
  | e :: l => if e.2 = 0 then merge l else ins e.1 e.2 (merge l)

private theorem dfs_forms : dfs forms 0 0 lin0 10000000 = true := by
  decide +kernel

private theorem masksOK_forms : masksOK 0 forms = true := by
  decide +kernel

private theorem merge_terms : (merge (terms.map (fun t => (key t, t.2.2.2.1)) ++
    ((true, (0, 0, 0, 0), (0, 0, 0, 0)), -1109067) ::
      wts.map (fun e => ((true, (e.1, e.2.1, 0, 0), (0, 0, 0, 0)), -e.2.2.1)))).all
      (fun e => decide (e.2 = 0 ∨ e.1 = (true, (6, 0, 0, 0), (0, 0, 0, 0)))) = true := by
  decide +kernel

private theorem force_eq {β : Type} (n : ℕ) (c : ℕ → β) : force n c = c n := by
  cases n <;> rfl

private def evL (σ : ℕ → Bool) : ℕ → List ℕ → ℤ
  | _, [] => 0
  | k, a :: l => (if σ k then (a : ℤ) - 10000000 else 0) + evL σ (k + 1) l

private def evQ (σ : ℕ → Bool) : ℕ → List (ℕ × List ℕ) → ℤ
  | _, [] => 0
  | j, a :: q => (if σ j then (a.1 : ℤ) - 10000000 + evL σ (j + 1) a.2 else 0) + evQ σ (j + 1) q

private def evF (σ : ℕ → Bool) : ℕ → List (ℕ × List (ℕ × List ℕ)) → ℤ
  | _, [] => 0
  | i, r :: f => (if σ i then evQ σ (i + 1) r.2 else 0) + evF σ (i + 1) f

private theorem addL_spec {β : Type} (l m : List ℕ) : ∃ t, (∀ c : List ℕ → β, addL l m c = c t) ∧
    ∀ σ k, evL σ k l + evL σ k m ≤ evL σ k t := by
  induction l generalizing m with
  | nil => exact ⟨m, fun c => by rw [addL], fun σ k => by simp [evL]⟩
  | cons a l ih =>
    cases m with
    | nil => exact ⟨a :: l, fun c => by rw [addL], fun σ k => by simp [evL]⟩
    | cons b m =>
      obtain ⟨t, h₁, h₂⟩ := ih m
      refine ⟨(a + b - 10000000) :: t, fun c => by rw [addL, force_eq, h₁]; rfl, fun σ k => ?_⟩
      have := h₂ σ (k + 1)
      simp only [evL]
      split_ifs <;> omega

private theorem addQ_spec {β : Type} (q r : List (ℕ × List ℕ)) :
    ∃ t, (∀ c : List (ℕ × List ℕ) → β, addQ q r c = c t) ∧
      ∀ σ k, evQ σ k q + evQ σ k r ≤ evQ σ k t := by
  induction q generalizing r with
  | nil => exact ⟨r, fun c => by rw [addQ], fun σ k => by simp [evQ]⟩
  | cons a q ih =>
    cases r with
    | nil => exact ⟨a :: q, fun c => by rw [addQ], fun σ k => by simp [evQ]⟩
    | cons b r =>
      obtain ⟨a, l⟩ := a
      obtain ⟨b, m⟩ := b
      obtain ⟨t, h₁, h₂⟩ := ih r
      obtain ⟨u, h₃, h₄⟩ := addL_spec (β := β) l m
      refine ⟨(a + b - 10000000, u) :: t, fun c => by rw [addQ, force_eq, h₃, h₁]; rfl,
        fun σ k => ?_⟩
      have := h₂ σ (k + 1)
      have := h₄ σ (k + 1)
      simp only [evQ]
      split_ifs <;> omega

private theorem addH_spec {β : Type} (l : List ℕ) (r : List (ℕ × List ℕ)) :
    ∃ t, (∀ c : List (ℕ × List ℕ) → β, addH l r c = c t) ∧
      ∀ σ k, evL σ k l + evQ σ k r ≤ evQ σ k t := by
  induction l generalizing r with
  | nil => exact ⟨r, fun c => by rw [addH], fun σ k => by simp [evL]⟩
  | cons a l ih =>
    cases r with
    | nil =>
      obtain ⟨t, h₁, h₂⟩ := ih []
      refine ⟨(a, []) :: t, fun c => by rw [addH, h₁], fun σ k => ?_⟩
      have := h₂ σ (k + 1)
      simp only [evQ, evL] at this ⊢
      split_ifs <;> omega
    | cons b r =>
      obtain ⟨b, m⟩ := b
      obtain ⟨t, h₁, h₂⟩ := ih r
      refine ⟨(a + b - 10000000, m) :: t, fun c => by rw [addH, force_eq, h₁]; rfl,
        fun σ k => ?_⟩
      have := h₂ σ (k + 1)
      simp only [evQ, evL]
      split_ifs <;> omega

private theorem dfs_sound (σ : ℕ → Bool)
    (hσ : ∀ i j, nsq (diff (pt i) (pt j)) = (6, 0, 0, 0) → ¬ (σ i = true ∧ σ j = true))
    (f : List (ℕ × List (ℕ × List ℕ))) : ∀ (i S : ℕ) (q : List (ℕ × List ℕ)) (v : ℕ),
      dfs f i S q v = true → masksOK i f = true →
      (∀ j, S.testBit j = (decide (j < i) && σ j)) →
      (v : ℤ) - 10000000 + evQ σ i q + evF σ i f ≤ 250000 := by
  induction f with
  | nil =>
    intro i S q v h _ _
    cases q with
    | nil =>
      have := Nat.le_of_ble_eq_true h
      simp only [evQ, evF]
      omega
    | cons a q => simp [dfs] at h
  | cons r f ih =>
    intro i S q v h hok hS
    obtain ⟨m, r⟩ := r
    simp only [masksOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hm, hadj⟩, hok⟩ := hok
    cases q with
    | nil => simp [dfs] at h
    | cons a q =>
      obtain ⟨a, l⟩ := a
      simp only [dfs, force_eq, Bool.and_eq_true] at h
      simp only [evQ, evF]
      cases hi : σ i with
      | false =>
        have := ih _ _ _ _ h.1 hok fun j => by
          rw [hS j]
          rcases eq_or_ne j i with rfl | hj
          · simp [hi]
          · congr 1
            exact decide_eq_decide.2 (by omega)
        simpa using this
      | true =>
        have hz : Nat.land S m = 0 := by
          refine Nat.eq_of_testBit_eq fun j => ?_
          rw [show Nat.land S m = S &&& m from rfl, Nat.testBit_and, hS j, Nat.zero_testBit]
          by_contra hne
          simp only [Bool.not_eq_false, Bool.and_eq_true] at hne
          obtain ⟨⟨-, hj⟩, hmj⟩ := hne
          have hj24 : j < 24 := by
            by_contra hge
            rw [Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num)
              (not_lt.1 hge)))] at hmj
            exact absurd hmj (by simp)
          have := List.all_eq_true.1 hadj j (List.mem_range.2 hj24)
          simp only [hmj, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
          exact hσ i j this ⟨hi, hj⟩
        obtain ⟨q₁, h₁, h₂⟩ := addQ_spec (β := Bool) q r
        obtain ⟨q₂, h₃, h₄⟩ := addH_spec (β := Bool) l q₁
        have h' := h.2
        rw [hz, show Nat.beq 0 0 = true from rfl, Bool.cond_true, h₁, h₃] at h'
        have := ih _ _ _ _ h' hok fun j => by
          rw [show Nat.lor S (Nat.pow 2 i) = S ||| 2 ^ i from rfl, Nat.testBit_or, hS,
            Nat.testBit_two_pow]
          rcases lt_trichotomy j i with hj | rfl | hj
          · simp [hj, hj.ne', Nat.lt_succ_of_lt hj]
          · simp [hi]
          · simp [hj.ne, show ¬ j < i by omega, show ¬ j < i.succ by omega]
        have e₁ := h₂ σ (i + 1)
        have e₂ := h₄ σ (i + 1)
        simp only [Nat.succ_eq_add_one, Nat.sub_eq, Nat.add_eq] at this
        simp only [ite_true]
        omega

/-- The value of a term on the point set `{i | σ i}`. -/
private def val (σ : ℕ → Bool) (t : Term) : ℤ :=
  if σ t.1 && (σ t.2.1 && σ t.2.2.1) then t.2.2.2.1 else 0

private theorem sum_termsL (σ : ℕ → Bool) (i j k : ℕ) (l : List ℕ) (cs : List ℕ) :
    ((termsL i j k l cs).map (val σ)).sum = if σ i && σ j then evL σ k l else 0 := by
  induction l generalizing k cs with
  | nil => simp [termsL, evL]
  | cons a l ih =>
    simp only [termsL, List.map_cons, List.sum_cons, ih, val, evL]
    cases σ i <;> cases σ j <;> cases σ k <;> simp

private theorem sum_termsQ (σ : ℕ → Bool) (i j : ℕ) (q : List (ℕ × List ℕ))
    (cs : List (List ℕ)) :
    ((termsQ i j q cs).map (val σ)).sum = if σ i then evQ σ j q else 0 := by
  induction q generalizing j cs with
  | nil => simp [termsQ, evQ]
  | cons a q ih =>
    simp only [termsQ, List.map_cons, List.map_append, List.sum_cons, List.sum_append, ih, val,
      sum_termsL, evQ]
    cases σ i <;> cases σ j <;> simp [add_assoc]

private theorem sum_termsF (σ : ℕ → Bool) (i : ℕ) (f : List (ℕ × List (ℕ × List ℕ)))
    (cs : List (List (List ℕ))) : ((termsF i f cs).map (val σ)).sum = evF σ i f := by
  induction f generalizing i cs with
  | nil => simp [termsF, evF]
  | cons r f ih => simp only [termsF, List.map_append, List.sum_append, ih, sum_termsQ, evF]

private theorem sum_termsS (σ : ℕ → Bool) (i : ℕ) (q : List (ℕ × List ℕ))
    (h : ∀ a ∈ q, a.2 = []) : ((termsS i q).map (val σ)).sum = evQ σ i q := by
  induction q generalizing i with
  | nil => simp [termsS, evQ]
  | cons a q ih =>
    simp only [termsS, List.map_cons, List.sum_cons, val, evQ, h a List.mem_cons_self, evL,
      ih (i + 1) fun b hb => h b (List.mem_cons_of_mem a hb)]
    cases σ i <;> simp

private theorem terms_le (σ : ℕ → Bool)
    (hσ : ∀ i j, nsq (diff (pt i) (pt j)) = (6, 0, 0, 0) → ¬ (σ i = true ∧ σ j = true)) :
    (terms.map (val σ)).sum ≤ 250000 := by
  have h := dfs_sound σ hσ forms 0 0 lin0 10000000 dfs_forms masksOK_forms fun j => by simp
  rw [terms, List.map_append, List.sum_append, sum_termsS σ 0 lin0 (by decide), sum_termsF]
  push_cast at h
  linarith

private theorem ins_sum (Φ : Key → ℝ) (k : Key) (c : ℤ) (l : List (Key × ℤ)) :
    ((ins k c l).map fun e => (e.2 : ℝ) * Φ e.1).sum =
      c * Φ k + (l.map fun e => (e.2 : ℝ) * Φ e.1).sum := by
  induction l with
  | nil => simp [ins]
  | cons e l ih =>
    rw [ins]
    split_ifs with h
    · simp only [List.map_cons, List.sum_cons, ← h]
      push_cast
      ring
    · simp only [List.map_cons, List.sum_cons, ih]
      ring

private theorem merge_sum (Φ : Key → ℝ) (l : List (Key × ℤ)) :
    ((merge l).map fun e => (e.2 : ℝ) * Φ e.1).sum = (l.map fun e => (e.2 : ℝ) * Φ e.1).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [merge]
    split_ifs with h
    · simp [ih, h]
    · rw [ins_sum, ih, List.map_cons, List.sum_cons]

private theorem terms_sum (Φ : Key → ℝ) (h : Φ (true, (6, 0, 0, 0), (0, 0, 0, 0)) = 0) :
    (terms.map fun t => (t.2.2.2.1 : ℝ) * Φ (key t)).sum =
      1109067 * Φ (true, (0, 0, 0, 0), (0, 0, 0, 0)) +
        (wts.map fun e => (e.2.2.1 : ℝ) * Φ (true, (e.1, e.2.1, 0, 0), (0, 0, 0, 0))).sum := by
  have h₁ := merge_sum Φ (terms.map (fun t => (key t, t.2.2.2.1)) ++
    ((true, (0, 0, 0, 0), (0, 0, 0, 0)), -1109067) ::
      wts.map (fun e => ((true, (e.1, e.2.1, 0, 0), (0, 0, 0, 0)), -e.2.2.1)))
  rw [List.sum_eq_zero fun x hx => ?_] at h₁
  · have hn : ((wts.map (fun e => ((true, (e.1, e.2.1, 0, 0), (0, 0, 0, 0)), -e.2.2.1))).map
        fun e : Key × ℤ => (e.2 : ℝ) * Φ e.1).sum =
        -(wts.map fun e => (e.2.2.1 : ℝ) * Φ (true, (e.1, e.2.1, 0, 0), (0, 0, 0, 0))).sum := by
      rw [List.sum_neg, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hn, List.map_map] at h₁
    simp only [Function.comp_def] at h₁
    push_cast at h₁
    linarith
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have := List.all_eq_true.1 merge_terms e he
    simp only [decide_eq_true_eq] at this
    rcases this with h0 | h0
    · simp [h0]
    · simp [h0, h]

/-- The weights with sign `p`, as pairs of `50760 d²` (with `48599 / 8460` for `√33`) and the
absolute value of the weight. -/
private def ini (p : Bool) : List (ℕ × ℕ) :=
  (wts.filter fun e => decide (0 ≤ e.2.2.1) == p).map fun e =>
    ((8460 * e.1 + 48599 * e.2.1).toNat, e.2.2.1.natAbs)

private abbrev WeightPair := ℕ × ℕ

private def iniP : List WeightPair := [
    (50760, 507971), (10621, 1), (27541, 32834), (84600, 19462), (118440, 26216), (14943, 82792),
    (266398, 11484), (145981, 16182), (105842, 78707), (203040, 20439), (82623, 4115),
    (12966, 122905), (207362, 21357), (378539, 108556)]

private def iniN : List WeightPair := [
    (107819, 17669), (124739, 66183), (4322, 37771), (198718, 47170), (78301, 142625),
    (175499, 8128), (38162, 26530), (95221, 79436), (192419, 49097), (72002, 64664),
    (31863, 74422), (243179, 186737), (300238, 26007), (25564, 1), (42484, 94964),
    (139682, 96836), (59404, 44384), (53105, 34327), (281341, 45348), (355320, 18365)]

/-- The sum of the second entries, and the list with each second entry multiplied by the first. -/
private def adv {β : Type} : List (ℕ × ℕ) → ℕ → (ℕ → List (ℕ × ℕ) → β) → β
  | [], x, c => c x []
  | (e, u) :: l, x, c => force (Nat.mul e u) fun u' => force (Nat.add x u) fun x' =>
      adv l x' fun y t => c y ((e, u') :: t)

/-- An entry `(x, y, f)` with index `k` stands for the coefficient `(x - y) / f`, where `f` is
the square of `k!`. -/
private abbrev Stack := List (ℕ × ℕ × ℕ)

/-- Puts the next `n` power sums on the stack, from index `k` on; the lists of the positive and of
the negative weights change places at each step. -/
private def sums {β : Type} : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Stack →
    (ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Stack → β) → β
  | 0, k, f, p, m, st, c => c k f p m st
  | n + 1, k, f, p, m, st, c => adv p 0 fun x p' => adv m 0 fun y m' =>
      force (Nat.succ k) fun k' => force (Nat.mul f (Nat.mul k' k')) fun f' =>
        sums n k' f' m' p' ((x, y, f) :: st) c

/-- For a stack of height `k`, floors the scaled positive and negative contributions `D * x / F`
and `D * y / F` separately (with `F = f * a ^ k'`; the proof tracks the rounding error). -/
private def digs {β : Type} (a D : ℕ) : Stack → ℕ → List ℕ → List ℕ →
    (List ℕ → List ℕ → β) → β
  | [], _, P, M, c => c P M
  | (x, y, f) :: l, k, P, M, c => force (Nat.pred k) fun k' =>
      force (Nat.mul f (Nat.pow a k')) fun F => force (Nat.div (Nat.mul D x) F) fun x' =>
        force (Nat.div (Nat.mul D y) F) fun y' => digs a D l k' (x' :: P) (y' :: M) c

/-- The powers `x ^ 2 ^ i` for `i < n`, in decreasing order. -/
private def pws {β : Type} : ℕ → ℕ → List ℕ → (List ℕ → β) → β
  | 0, _, l, c => c l
  | n + 1, x, l, c => force (Nat.mul x x) fun y => pws n y (x :: l) c

/-- The number with the given digits, the base being given by its powers; and the digits left. -/
private def pack {β : Type} : List ℕ → List ℕ → (ℕ → List ℕ → β) → β
  | [], [], c => c 0 []
  | [], a :: l, c => c a l
  | x :: xs, l, c => pack xs l fun a l' => pack xs l' fun b l'' =>
      force (Nat.add a (Nat.mul x b)) fun s => c s l''

/-- The check of the interval from `v` to `v'`, with values `r` and `r'` at its ends. -/
private def okI (D q v v' g r r' : ℕ) : Bool :=
  force (Nat.mul (Nat.mul 16 q) (Nat.add (Nat.mul 3 v) v')) fun a =>
    force (Nat.mul (Nat.add (Nat.mul 4923163 (Nat.mul g g)) (Nat.mul a 1000040)) D) fun b =>
      Nat.ble b (Nat.mul a r) && Nat.ble b (Nat.mul a r')

private def mesh (A X D cap q : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | v, r, g :: gs => force (Nat.add v g) fun v' => force (Nat.mod A (Nat.sub X v')) fun r' =>
      (Nat.ble r' cap && okI D q v v' g r r') && mesh A X D cap q v' r' gs

/-- The check on a segment: `t² = v / q` runs from `v₀ / q` through the steps in `gs`. The value
at `v` of the polynomial with digits `P` and `M` is the residue of its value at `X`
modulo `X - v`. -/
private def seg (q n v₀ : ℕ) (gs : List ℕ) (K f : ℕ) (st : Stack) : Bool :=
  force (Nat.mul 203040 q) fun a => force (Nat.add v₀ gs.sum) fun v₁ =>
    force (Nat.mul 1000 (Nat.pow v₁ K)) fun D => force (Nat.mul 10000000 D) fun X =>
    force (Nat.mul 3400000 D) fun cap =>
    (Nat.ble v₁ 1000000 && Nat.ble K 1000 &&
      Nat.ble (Nat.mul 2213685 (Nat.pow (Nat.mul 378539 v₁) K)) (Nat.mul f (Nat.pow a K))) &&
    digs a D st K [] [] fun P M => pws n X [] fun xs =>
    pack xs P fun b l => pack xs M fun b' l' => (l.isEmpty && l'.isEmpty && Nat.ble b' b) &&
    force (Nat.add (Nat.sub b b') (Nat.mul 1109067 D)) fun A =>
    force (Nat.mod A (Nat.sub X v₀)) fun r => Nat.ble r cap && mesh A X D cap q v₀ r gs

private def segs : List (ℕ × ℕ × ℕ × ℕ × List ℕ) → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) →
    Stack → Bool
  | [], _, _, _, _, _ => true
  | s :: ss, k, f, p, m, st => sums s.1 k f p m st fun k' f' p' m' st' =>
      seg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 k' f' st' && segs ss k' f' p' m' st'

/-- The segments: number of further terms of the series, `q`, logarithm of the number of digits,
first point and steps. -/
private def segL₁ : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
    (13, 1024, 4, 0, [
      4, 16, 54, 179, 583, 1788, 1472]),
    (22, 64, 6, 256, [
      236, 173, 106, 62, 39, 31, 32, 40, 63, 105, 170, 244, 203, 143, 95, 64, 50, 50, 55, 81, 134,
      232, 399, 618, 415]),
    (26, 4, 6, 256, [
      24, 18, 14, 13, 13, 13, 14, 13, 12, 10, 8, 7, 6, 5, 5, 5, 6, 8, 11, 17, 26, 40, 62, 88, 102,
      77, 27]),
    (56, 1, 7, 225, [
      11, 8, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 4, 6, 9, 13, 20, 27, 24, 21, 21, 20, 18,
      15, 11, 9, 6, 5, 4, 3, 3, 3, 3, 3, 4, 5, 7, 11, 16, 24, 35, 41, 37, 37, 33, 24, 15, 10, 6,
      4, 3, 4, 4, 5, 8, 12, 19, 1]),
    (110, 1, 8, 900, [
      28, 35, 35, 35, 39, 44, 40, 35, 30, 28, 28, 30, 37, 46, 53, 59, 63, 47, 33, 23, 17, 13, 10,
      9, 7, 7, 6, 6, 5, 5, 5, 5, 5, 6, 6, 7, 9, 11, 15, 21, 31, 45, 63, 62, 52, 45, 41, 39, 38,
      39, 40, 42, 46, 53, 65, 77, 69, 69, 69, 59, 46, 38, 37, 37, 44, 54, 63, 68, 74, 80, 77, 68,
      27]),
    (112, 1, 9, 3600, [
      54, 49, 49, 56, 72, 90, 85, 78, 74, 69, 62, 60, 60, 62, 65, 68, 72, 80, 89, 96, 89, 73, 59,
      53, 53, 59, 74, 88, 94, 96, 106, 101, 94, 95, 96, 85, 72, 66, 67, 72, 86, 104, 113, 102, 96,
      96, 92, 82, 76, 76, 81, 98, 115, 117, 118, 66])]

private def segL₂ : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
    (449, 1, 9, 8100, [
      103, 87, 77, 76, 77, 84, 97, 114, 131, 123, 114, 110, 103, 89, 79, 80, 82, 99, 121, 136,
      139, 143, 134, 122, 113, 107, 104, 104, 106, 111, 115, 123, 139, 151, 125, 102, 92, 89, 87,
      84, 84, 86, 99, 126, 158, 170, 156, 138, 119, 104, 97, 98, 101, 112, 132, 157, 91]),
    (112, 1, 10, 14400, [
      152, 138, 138, 137, 126, 113, 114, 115, 131, 152, 166, 176, 177, 160, 139, 124, 116, 117,
      122, 140, 160, 153, 145, 146, 152, 157, 147, 140, 138, 137, 138, 140, 154, 177, 200, 203,
      181, 155, 139, 137, 138, 143, 147, 154, 172, 194, 175, 156, 150, 151, 155, 159, 163, 174,
      17])]

private def segL₃ : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
    (673, 1, 10, 22500, [
      195, 208, 190, 173, 171, 172, 181, 164, 148, 149, 155, 179, 195, 181, 178, 179, 172, 163,
      163, 163, 176, 195, 212, 227, 235, 229, 211, 182, 155, 141, 141, 143, 155, 168, 183, 204,
      229, 215, 194, 181, 176, 174, 175, 182, 197, 215, 230, 247, 230, 196, 180, 181, 185, 77]),
    (74, 1, 10, 32400, [
      175, 170, 170, 187, 219, 242, 228, 216, 208, 206, 207, 210, 214, 224, 246, 270, 250, 237,
      228, 203, 171, 146, 140, 140, 154, 180, 209, 237, 263, 259, 228, 203, 194, 195, 199, 215,
      157])]

private def segL₄ : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
    (821, 1, 10, 40000, [
      252, 261, 262, 270, 247, 217, 204, 205, 215, 226, 220, 221, 228, 249, 268, 270, 260, 252,
      249, 244, 234, 234, 235, 262, 300, 267, 229, 208, 202, 203, 206, 216, 231, 248, 262, 43]),
    (74, 1, 10, 48400, [
      274, 279, 270, 265, 260, 247, 235, 236, 246, 280, 307, 291, 281, 266, 244, 229, 229, 236,
      259, 281, 280, 277, 278, 286, 297, 277, 261, 261, 266, 278, 264, 264, 269, 297, 130])]

private theorem ini_eq : ini true = iniP ∧ ini false = iniN := by
  decide +kernel

private theorem segs₁ : segs segL₁ 0 1 iniP iniN [] = true := by
  decide +kernel

private theorem segs₂ : segs segL₂ 0 1 iniP iniN [] = true := by
  decide +kernel

private theorem segs₃ : segs segL₃ 0 1 iniP iniN [] = true := by
  decide +kernel

private theorem segs₄ : segs segL₄ 0 1 iniP iniN [] = true := by
  decide +kernel

/-- The sum of `u * φ e` over the pairs `(e, u)` of a list. -/
private noncomputable def psum (l : List (ℕ × ℕ)) (φ : ℕ → ℝ) : ℝ :=
  (l.map fun e => (e.2 : ℝ) * φ e.1).sum

private theorem psum_cons (e : ℕ × ℕ) (l : List (ℕ × ℕ)) (φ : ℕ → ℝ) :
    psum (e :: l) φ = e.2 * φ e.1 + psum l φ := by
  simp [psum]

private def stp (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.map fun e => (e.1, e.1 * e.2)

private theorem adv_eq {β : Type} (l : List (ℕ × ℕ)) (x : ℕ) (c : ℕ → List (ℕ × ℕ) → β) :
    adv l x c = c (x + (l.map Prod.snd).sum) (stp l) := by
  induction l generalizing x c with
  | nil => rfl
  | cons e l ih =>
    simp only [adv, force_eq, ih, stp, List.map_cons, List.sum_cons, Nat.add_eq, Nat.mul_eq,
      add_assoc]

/-- The lists of positive and of negative terms at index `k`. -/
private def pm : ℕ → List (ℕ × ℕ) × List (ℕ × ℕ)
  | 0 => (iniP, iniN)
  | k + 1 => (stp (pm k).2, stp (pm k).1)

/-- The coefficients of the power series. -/
private noncomputable def cf (k : ℕ) : ℝ := (-1) ^ k *
  (psum iniP (fun e => (e : ℝ) ^ k) - psum iniN fun e => (e : ℝ) ^ k) / (k.factorial : ℝ) ^ 2

private theorem psum_stp (l : List (ℕ × ℕ)) (φ : ℕ → ℝ) :
    psum (stp l) φ = psum l fun e => e * φ e := by
  simp only [psum, stp, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, Nat.cast_mul]
  ring

private theorem pm_sum (k j : ℕ) :
    psum (pm k).1 (fun e => (e : ℝ) ^ j) - psum (pm k).2 (fun e => (e : ℝ) ^ j) = (-1) ^ k *
      (psum iniP (fun e => (e : ℝ) ^ (j + k)) - psum iniN fun e => (e : ℝ) ^ (j + k)) := by
  induction k generalizing j with
  | zero => simp [pm]
  | succ k ih =>
    have := ih (j + 1)
    simp only [pm, psum_stp, ← pow_succ']
    rw [show j + (k + 1) = j + 1 + k by ring, pow_succ (-1 : ℝ)]
    linarith

private theorem snd_sum (l : List (ℕ × ℕ)) :
    (((l.map Prod.snd).sum : ℕ) : ℝ) = psum l fun e => (e : ℝ) ^ 0 := by
  induction l with
  | nil => simp [psum]
  | cons e l ih => simp [psum_cons, ih]

/-- The stack holds the coefficients of index less than `k`. -/
private def OkS : ℕ → Stack → Prop
  | 0, st => st = []
  | k + 1, st => ∃ x y f l, st = (x, y, f) :: l ∧ 0 < f ∧ ((x : ℝ) - y) / f = cf k ∧ OkS k l

private theorem sums_spec (n : ℕ) : ∀ (k : ℕ) (st : Stack)
    (c : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Stack → Bool), OkS k st →
    sums n k (k.factorial ^ 2) (pm k).1 (pm k).2 st c = true → ∃ st', OkS (k + n) st' ∧
      c (k + n) ((k + n).factorial ^ 2) (pm (k + n)).1 (pm (k + n)).2 st' = true := by
  induction n with
  | zero => exact fun k st c h h' => ⟨st, h, h'⟩
  | succ n ih =>
    intro k st c h h'
    simp only [sums, adv_eq, force_eq, zero_add] at h'
    rw [show k + (n + 1) = k + 1 + n by ring]
    have hf : (k.factorial ^ 2).mul (k.succ.mul k.succ) = (k + 1).factorial ^ 2 := by
      rw [Nat.factorial_succ]
      simp only [Nat.mul_eq, Nat.succ_eq_add_one]
      ring
    rw [hf] at h'
    refine ih (k + 1) _ c ⟨_, _, _, _, rfl, by positivity, ?_, h⟩ h'
    have := pm_sum k 0
    rw [snd_sum, snd_sum, this, cf]
    simp

/-- The number with the given digits in base `v`. -/
private def ev (v : ℤ) : List ℕ → ℤ
  | [] => 0
  | a :: l => a + v * ev v l

private theorem digs_spec {a D : ℕ} (ha : 0 < a) (k : ℕ) : ∀ (st : Stack) (P M : List ℕ)
    (c : List ℕ → List ℕ → Bool), OkS k st → digs a D st k P M c = true →
    ∃ P' M', c P' M' = true ∧ ∀ v : ℕ, |((ev v P' : ℝ) - ev v M') -
      (D * ∑ j ∈ Finset.range k, cf j * (v / a : ℝ) ^ j + v ^ k * (ev v P - ev v M))| ≤
        ∑ j ∈ Finset.range k, (v : ℝ) ^ j := by
  induction k with
  | zero =>
    rintro st P M c rfl h
    exact ⟨P, M, h, fun v => by simp⟩
  | succ k ih =>
    rintro _ P M c ⟨x, y, f, l, rfl, hf, hc, hl⟩ h
    simp only [digs, force_eq] at h
    obtain ⟨P', M', h', hb⟩ := ih _ _ _ _ hl h
    refine ⟨P', M', h', fun v => ?_⟩
    have hb := hb v
    have hF : 0 < f * a ^ k := by positivity
    have hdig (x : ℕ) : ((D * x / (f * a ^ k) : ℕ) : ℝ) ≤ D * x / (f * a ^ k) ∧
        D * x / (f * a ^ k) - 1 ≤ ((D * x / (f * a ^ k) : ℕ) : ℝ) := by
      have h₁ : ((D * x / (f * a ^ k) : ℕ) : ℝ) ≤ ((D * x : ℕ) : ℝ) / ((f * a ^ k : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h₂ : ((D * x : ℕ) : ℝ) / ((f * a ^ k : ℕ) : ℝ) <
          ((D * x / (f * a ^ k) : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ (by exact_mod_cast hF)]
        exact_mod_cast (Nat.div_lt_iff_lt_mul hF).1 (Nat.lt_add_one (D * x / (f * a ^ k)))
      push_cast at h₁ h₂
      exact ⟨h₁, by linarith⟩
    obtain ⟨x₁, x₂⟩ := hdig x
    obtain ⟨y₁, y₂⟩ := hdig y
    change |((ev v P' : ℝ) - ev v M') - (D * ∑ j ∈ Finset.range k, cf j * (v / a : ℝ) ^ j +
      v ^ k * (ev v ((D * x / (f * a ^ k)) :: P) - ev v ((D * y / (f * a ^ k)) :: M)))| ≤ _ at hb
    simp only [ev, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hb
    set x' : ℝ := ((D * x / (f * a ^ k) : ℕ) : ℝ)
    set y' : ℝ := ((D * y / (f * a ^ k) : ℕ) : ℝ)
    have hd : |x' - y' - D * cf k / a ^ k| ≤ 1 := by
      have : D * cf k / a ^ k = D * x / (f * a ^ k) - D * y / (f * a ^ k) := by
        have : (f : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
        have : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
        rw [← hc]
        field_simp
      rw [this, abs_le]
      constructor <;> linarith
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => (v : ℝ) ^ j)]
    have hv : (0 : ℝ) ≤ v ^ k := by positivity
    have hm := mul_le_mul_of_nonneg_left hd hv
    rw [mul_one, ← abs_of_nonneg hv, ← abs_mul, abs_of_nonneg hv] at hm
    refine (le_of_eq ?_).trans ((abs_add_le _ _).trans (add_le_add hb hm))
    congr 1
    rw [div_pow]
    ring

private def PW (X : ℕ) : List ℕ → Prop
  | [] => True
  | x :: l => x = X ^ 2 ^ l.length ∧ PW X l

private theorem pws_spec {X : ℕ} (n : ℕ) : ∀ (x : ℕ) (l : List ℕ) (c : List ℕ → Bool), PW X l →
    x = X ^ 2 ^ l.length → pws n x l c = true → ∃ l', PW X l' ∧ c l' = true := by
  induction n with
  | zero => exact fun x l c hl _ h => ⟨l, hl, h⟩
  | succ n ih =>
    intro x l c hl hx h
    simp only [pws, force_eq] at h
    refine ih (Nat.mul x x) (x :: l) c ⟨hx, hl⟩ ?_ h
    rw [Nat.mul_eq, hx, ← pow_two, ← pow_mul, List.length_cons, pow_succ]

private theorem pack_spec {X : ℕ} (xs : List ℕ) : ∀ (l : List ℕ) (c : ℕ → List ℕ → Bool),
    PW X xs → pack xs l c = true → ∃ s l', c s l' = true ∧
      ev X l = s + X ^ 2 ^ xs.length * ev X l' := by
  induction xs with
  | nil =>
    rintro (_ | ⟨a, l⟩) c - h
    · exact ⟨0, [], h, by simp [ev]⟩
    · exact ⟨a, l, h, by simp [ev]⟩
  | cons x xs ih =>
    rintro l c ⟨hx, hxs⟩ h
    simp only [pack] at h
    obtain ⟨a, l', h, h₁⟩ := ih _ _ hxs h
    obtain ⟨b, l'', h, h₂⟩ := ih _ _ hxs h
    rw [force_eq] at h
    refine ⟨_, l'', h, ?_⟩
    rw [h₁, h₂, List.length_cons, pow_succ, pow_mul]
    simp only [Nat.add_eq, Nat.mul_eq, hx]
    push_cast
    ring

private theorem ev_dvd (X v : ℤ) (l : List ℕ) : X - v ∣ ev X l - ev v l := by
  induction l with
  | nil => simp [ev]
  | cons a l ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨X * c + ev v l, by simp only [ev]; linear_combination X * hc⟩

private theorem mod_eq {A X v cap : ℕ} {p : ℤ} (hv : v ≤ X) (hd : (X : ℤ) - v ∣ A - p)
    (h₁ : A % (X - v) ≤ cap) (h₂ : |p| + cap < X - v) : ((A % (X - v) : ℕ) : ℤ) = p := by
  have hr : ((A % (X - v) : ℕ) : ℤ) = A - ((X : ℤ) - v) * (A / (X - v)) := by
    rw [Int.natCast_mod, Int.emod_def, Nat.cast_sub hv]
  refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := (X : ℤ) - v) ?_ ?_)
  · rw [hr, sub_right_comm]
    exact dvd_sub hd (dvd_mul_right _ _)
  · have h₃ : (0 : ℤ) ≤ ((A % (X - v) : ℕ) : ℤ) := Int.natCast_nonneg _
    have h₄ : ((A % (X - v) : ℕ) : ℤ) ≤ cap := by exact_mod_cast h₁
    rw [abs_lt]
    constructor <;> linarith [neg_abs_le p, le_abs_self p]

private theorem mesh_spec {A X D cap q v₁ : ℕ} {F : ℕ → ℝ} {t : ℝ} {Q : Prop} (hD : 0 < D)
    (hF : ∀ v ≤ v₁, A % (X - v) ≤ cap → ((A % (X - v) : ℕ) : ℝ) ≤ D * F v)
    (hQ : ∀ v g : ℕ, v + g ≤ v₁ →
      4923163 * (g : ℝ) ^ 2 + 16 * q * (4 * v + g) * 1000040 ≤ 16 * q * (4 * v + g) * F v →
      4923163 * (g : ℝ) ^ 2 + 16 * q * (4 * v + g) * 1000040 ≤ 16 * q * (4 * v + g) * F (v + g) →
      v ≤ q * t ^ 2 → q * t ^ 2 < v + g → Q) (gs : List ℕ) :
    ∀ v r : ℕ, (r : ℝ) ≤ D * F v → v + gs.sum ≤ v₁ → mesh A X D cap q v r gs = true →
      v ≤ q * t ^ 2 → q * t ^ 2 < v + gs.sum → Q := by
  induction gs with
  | nil =>
    intro v r _ _ _ h₁ h₂
    simp only [List.sum_nil, Nat.cast_zero, add_zero] at h₂
    exact absurd h₂ (not_lt.2 h₁)
  | cons g gs ih =>
    intro v r hr hv h h₁ h₂
    simp only [mesh, force_eq, Bool.and_eq_true, Nat.ble_eq, okI] at h
    obtain ⟨⟨hc, h₃, h₄⟩, h₅⟩ := h
    rw [List.sum_cons] at hv h₂
    have hr' := hF (v + g) (by omega) hc
    have key {r v' : ℕ} (hr : (r : ℝ) ≤ D * F v')
        (h : (4923163 * (g * g) + 16 * q * (3 * v + (v + g)) * 1000040) * D ≤
          16 * q * (3 * v + (v + g)) * r) :
        4923163 * (g : ℝ) ^ 2 + 16 * q * (4 * v + g) * 1000040 ≤
          16 * q * (4 * v + g) * F v' := by
      have h' : ((4923163 * (g * g) + 16 * q * (3 * v + (v + g)) * 1000040) * D : ℝ) ≤
        16 * q * (3 * v + (v + g)) * r := by exact_mod_cast h
      have h'' := mul_le_mul_of_nonneg_left hr
        (show (0 : ℝ) ≤ 16 * q * (3 * v + (v + g)) by positivity)
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < D by exact_mod_cast hD)
      linarith
    rcases lt_or_ge ((q : ℝ) * t ^ 2) (v + g) with hlt | hge
    · exact hQ v g (by omega) (key hr h₃) (key hr' h₄) h₁ hlt
    · refine ih _ _ hr' (by omega) h₅ ?_ ?_
      · simpa using hge
      · push_cast at h₂ ⊢
        linarith

private theorem psum_close {l : List (ℕ × ℕ)} {φ ψ : ℕ → ℝ} {B : ℝ}
    (h : ∀ e ∈ l, |φ e.1 - ψ e.1| ≤ B) : |psum l φ - psum l ψ| ≤ psum l (fun _ => 1) * B := by
  induction l with
  | nil => simp [psum]
  | cons e l ih =>
    have h₁ := mul_le_mul_of_nonneg_left (h e List.mem_cons_self) (Nat.cast_nonneg (α := ℝ) e.2)
    have h₂ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) e.2), ← abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) e.2)] at h₁
    simp only [psum_cons]
    refine (le_of_eq ?_).trans ((abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring)))
    congr 1
    ring

private theorem psum_series (l : List (ℕ × ℕ)) (z : ℝ) (K : ℕ) :
    psum l (fun e => ∑ j ∈ Finset.range K, (-1) ^ j * (e * z) ^ j / (j.factorial : ℝ) ^ 2) =
      ∑ j ∈ Finset.range K, (-1) ^ j * psum l (fun e => (e : ℝ) ^ j) / (j.factorial : ℝ) ^ 2 *
        z ^ j := by
  induction l with
  | nil => simp [psum]
  | cons e l ih =>
    simp only [psum_cons, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring

private theorem psum_mul (l : List (ℕ × ℕ)) (c : ℝ) (φ : ℕ → ℝ) :
    psum l (fun e => c * φ e) = c * psum l φ := by
  induction l with
  | nil => simp [psum]
  | cons e l ih => rw [psum_cons, psum_cons, ih]; ring

private theorem mass : psum iniP (fun _ => 1) + psum iniN (fun _ => 1) = 2213685 := by
  norm_num [psum, iniP, iniN]

private theorem mass₂ : psum iniP (fun e => (e : ℝ) / 50760) +
    psum iniN (fun e => (e : ℝ) / 50760) ≤ 4923163 := by
  norm_num [psum, iniP, iniN]

/-- The sum of the Bessel terms, with `48599 / 8460` for `√33`. -/
private noncomputable def G (t : ℝ) : ℝ := psum iniP (fun e => bes (√((e : ℝ) / 50760) * t)) -
  psum iniN fun e => bes (√((e : ℝ) / 50760) * t)

private theorem G_series {K q v v₁ : ℕ} (hq : 0 < q) (hv : v ≤ v₁)
    (h : 2213685 * (378539 * v₁) ^ K ≤ K.factorial ^ 2 * (203040 * q) ^ K) :
    |G √((v : ℝ) / q) - Real.pi * ∑ j ∈ Finset.range K, cf j * ((v : ℝ) / (203040 * q)) ^ j| ≤
      Real.pi := by
  have hπ := Real.pi_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set z : ℝ := (v : ℝ) / (203040 * q) with hz
  have hz0 : 0 ≤ z := by positivity
  set B : ℝ := Real.pi * ((378539 * z) ^ K / (K.factorial : ℝ) ^ 2)
  have hterm (e : ℕ) (he : e ≤ 378539) : |bes (√((e : ℝ) / 50760) * √((v : ℝ) / q)) -
      Real.pi * ∑ j ∈ Finset.range K, (-1) ^ j * (e * z) ^ j / (j.factorial : ℝ) ^ 2| ≤ B := by
    have hs : (√((e : ℝ) / 50760) * √((v : ℝ) / q)) ^ 2 / 4 = e * z := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hz]
      ring
    have hb := bes_sub_le K (x := √((e : ℝ) / 50760) * √((v : ℝ) / q)) (by positivity)
    rw [besP, hs] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hπ.le)
    have : (e : ℝ) ≤ 378539 := by exact_mod_cast he
    gcongr
  have hP : ∀ e ∈ iniP, e.1 ≤ 378539 := by decide
  have hN : ∀ e ∈ iniN, e.1 ≤ 378539 := by decide
  have hl {l : List (ℕ × ℕ)} (hl : ∀ e ∈ l, e.1 ≤ 378539) :
      |psum l (fun e => bes (√((e : ℝ) / 50760) * √((v : ℝ) / q))) - psum l (fun e => Real.pi *
        ∑ j ∈ Finset.range K, (-1) ^ j * (e * z) ^ j / (j.factorial : ℝ) ^ 2)| ≤
          psum l (fun _ => 1) * B :=
    psum_close fun e he => hterm e.1 (hl e he)
  have h₁ := hl hP
  have h₂ := hl hN
  have hB : 2213685 * B ≤ Real.pi := by
    have h' : (2213685 * (378539 * v₁) ^ K : ℝ) ≤ (K.factorial : ℝ) ^ 2 * (203040 * q) ^ K := by
      exact_mod_cast h
    have hvv : (v : ℝ) ≤ v₁ := by exact_mod_cast hv
    have h'' : 2213685 * ((378539 * z) ^ K / (K.factorial : ℝ) ^ 2) ≤ 1 := by
      rw [hz, ← mul_div_assoc, ← mul_div_assoc, div_pow, ← mul_div_assoc, div_div,
        div_le_one (by positivity)]
      refine (le_trans ?_ h').trans_eq (mul_comm _ _)
      gcongr
    calc 2213685 * B = Real.pi * (2213685 * ((378539 * z) ^ K / (K.factorial : ℝ) ^ 2)) := by ring
      _ ≤ Real.pi := mul_le_of_le_one_right hπ.le h''
  have he : Real.pi * ∑ j ∈ Finset.range K, cf j * z ^ j =
      psum iniP (fun e => Real.pi * ∑ j ∈ Finset.range K, (-1) ^ j * (e * z) ^ j /
        (j.factorial : ℝ) ^ 2) - psum iniN fun e => Real.pi * ∑ j ∈ Finset.range K,
          (-1) ^ j * (e * z) ^ j / (j.factorial : ℝ) ^ 2 := by
    rw [psum_mul, psum_mul, psum_series, psum_series, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [cf]; ring
  rw [he, G]
  have hm := mass
  have h₃ : psum iniP (fun _ => 1) * B + psum iniN (fun _ => 1) * B ≤ Real.pi := by
    rw [← add_mul, hm]
    exact hB
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem psum_chord {s : ℝ} (hs : |s| = 1) {a b t : ℝ} (hab : a < b) (ha : a ≤ t)
    (hb : t ≤ b) (l : List (ℕ × ℕ)) :
    (b - t) / (b - a) * (s * psum l fun e => bes (√((e : ℝ) / 50760) * a)) +
      (t - a) / (b - a) * (s * psum l fun e => bes (√((e : ℝ) / 50760) * b)) -
      Real.pi * (psum l (fun e => (e : ℝ) / 50760) / 4 * ((t - a) * (b - t))) ≤
        s * psum l fun e => bes (√((e : ℝ) / 50760) * t) := by
  induction l with
  | nil => simp [psum]
  | cons e l ih =>
    have h := bes_chord √((e.1 : ℝ) / 50760) (s * e.2) hab ha hb
    rw [abs_mul, hs, one_mul, Nat.abs_cast, Real.sq_sqrt (by positivity)] at h
    simp only [psum_cons]
    generalize (b - t) / (b - a) = x at *
    generalize (t - a) / (b - a) = y at *
    linarith

private theorem G_chord {a b t : ℝ} (hab : a < b) (ha : a ≤ t) (hb : t ≤ b) :
    (b - t) / (b - a) * G a + (t - a) / (b - a) * G b -
      Real.pi * (4923163 / 4 * ((t - a) * (b - t))) ≤ G t := by
  have hP := psum_chord (s := 1) (by simp) hab ha hb iniP
  have hN := psum_chord (s := -1) (by simp) hab ha hb iniN
  have hS := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mass₂
    (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb))) Real.pi_pos.le
  simp only [G]
  generalize (b - t) / (b - a) = x at *
  generalize (t - a) / (b - a) = y at *
  generalize (t - a) * (b - t) = z at *
  generalize psum iniP (fun e => bes (√((e : ℝ) / 50760) * a)) = p₁ at *
  generalize psum iniP (fun e => bes (√((e : ℝ) / 50760) * b)) = p₂ at *
  generalize psum iniP (fun e => bes (√((e : ℝ) / 50760) * t)) = p₃ at *
  generalize psum iniP (fun e => (e : ℝ) / 50760) = p₄ at *
  generalize psum iniN (fun e => bes (√((e : ℝ) / 50760) * a)) = n₁ at *
  generalize psum iniN (fun e => bes (√((e : ℝ) / 50760) * b)) = n₂ at *
  generalize psum iniN (fun e => bes (√((e : ℝ) / 50760) * t)) = n₃ at *
  generalize psum iniN (fun e => (e : ℝ) / 50760) = n₄ at *
  linarith

private theorem interval {q v g : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t)
    (h₁ : 4923163 * (g : ℝ) ^ 2 + 16 * q * (4 * v + g) * 1000040 ≤
      16 * q * (4 * v + g) * (1109069 + G √((v : ℝ) / q) / Real.pi))
    (h₂ : 4923163 * (g : ℝ) ^ 2 + 16 * q * (4 * v + g) * 1000040 ≤
      16 * q * (4 * v + g) * (1109069 + G √(((v + g : ℕ) : ℝ) / q) / Real.pi))
    (h₃ : v ≤ q * t ^ 2) (h₄ : q * t ^ 2 < v + g) :
    1000038 * Real.pi ≤ 1109067 * Real.pi + G t := by
  have hπ := Real.pi_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hg : (0 : ℝ) < g := by linarith
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  set c : ℝ := 16 * q * (4 * v + g) with hc
  have hc0 : 0 < c := by positivity
  push_cast at h₂
  set a := √((v : ℝ) / q) with ha
  set b := √(((v : ℝ) + g) / q) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = v / q := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (v + g) / q := Real.sq_sqrt (by positivity)
  have hat : a ≤ t := Real.sqrt_le_iff.2 ⟨ht, by rw [div_le_iff₀ hq']; linarith⟩
  have htb : t < b := (Real.lt_sqrt ht).2 (by rw [lt_div_iff₀ hq']; linarith)
  have hab : a < b := hat.trans_lt htb
  have hgap : (b - a) ^ 2 * c ≤ 16 * (g : ℝ) ^ 2 := by
    have e₁ : q * a ^ 2 = v := by rw [ha2]; field_simp
    have e₂ : q * b ^ 2 = v + g := by rw [hb2]; field_simp
    have e₃ : (g : ℝ) = q * ((b - a) * (b + a)) := by linarith
    have e₄ : c = 16 * q ^ 2 * (3 * a ^ 2 + b ^ 2) := by
      rw [hc]
      linear_combination -48 * q * e₁ - 16 * q * e₂
    rw [e₃, e₄]
    have : 3 * a ^ 2 + b ^ 2 ≤ (b + a) ^ 2 := by nlinarith
    calc (b - a) ^ 2 * (16 * q ^ 2 * (3 * a ^ 2 + b ^ 2)) =
          16 * q ^ 2 * (b - a) ^ 2 * (3 * a ^ 2 + b ^ 2) := by ring
      _ ≤ 16 * q ^ 2 * (b - a) ^ 2 * (b + a) ^ 2 := by gcongr
      _ = 16 * (q * ((b - a) * (b + a))) ^ 2 := by ring
  set y : ℝ := 4923163 * (g : ℝ) ^ 2 / c with hy
  have hyc : 4923163 * (g : ℝ) ^ 2 = c * y := by rw [hy]; field_simp
  have hnode {x : ℝ} (h : 4923163 * (g : ℝ) ^ 2 + c * 1000040 ≤ c * (1109069 + x / Real.pi)) :
      Real.pi * (y - 109029) ≤ x := by
    rw [hyc, ← mul_add] at h
    have h' := le_of_mul_le_mul_left h hc0
    have h'' : y - 109029 ≤ x / Real.pi := by linarith
    rw [le_div_iff₀ hπ] at h''
    linarith
  have hA := hnode h₁
  have hB := hnode h₂
  have hch := G_chord hab hat htb.le
  have hba : 0 < b - a := sub_pos.2 hab
  have hx : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith) hba.le
  have hz : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith) hba.le
  have hxz : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by field_simp; ring
  have hk : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (t - a - (b - t))]
  have hy' : 4923163 / 4 * ((t - a) * (b - t)) ≤ y := by
    refine le_of_mul_le_mul_left ?_ hc0
    rw [← hyc]
    nlinarith [mul_le_mul_of_nonneg_left hk hc0.le]
  have hfin := mul_le_mul_of_nonneg_left hy' hπ.le
  have hA' := mul_le_mul_of_nonneg_left hA hx
  have hB' := mul_le_mul_of_nonneg_left hB hz
  generalize G a = Ga at *
  generalize G b = Gb at *
  generalize G t = Gt at *
  generalize (b - t) / (b - a) = x at *
  generalize (t - a) / (b - a) = z at *
  have hsum : x * (Real.pi * (y - 109029)) + z * (Real.pi * (y - 109029)) =
      Real.pi * (y - 109029) := by rw [← add_mul, hxz, one_mul]
  linarith

private theorem seg_spec {q n v₀ K : ℕ} {gs : List ℕ} {st : Stack} (hq : 0 < q) (hst : OkS K st)
    (h : seg q n v₀ gs K (K.factorial ^ 2) st = true) {t : ℝ} (ht : 0 ≤ t)
    (h₁ : v₀ ≤ q * t ^ 2) (h₂ : q * t ^ 2 < v₀ + gs.sum) :
    1000038 * Real.pi ≤ 1109067 * Real.pi + G t := by
  have hπ := Real.pi_pos
  simp only [seg, force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq,
    Nat.pow_eq] at h
  set v₁ := v₀ + gs.sum with hv₁
  set D := 1000 * v₁ ^ K with hD
  set X := 10000000 * D with hX
  obtain ⟨⟨⟨hv, hK⟩, hT⟩, h⟩ := h
  have hv₁0 : 1 ≤ v₁ := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have : ((v₀ + gs.sum : ℕ) : ℝ) = 0 := by rw [← hv₁, h0, Nat.cast_zero]
    rw [Nat.cast_add] at this
    have : (0 : ℝ) ≤ q * t ^ 2 := by positivity
    linarith
  have hD0 : 0 < D := by positivity
  obtain ⟨P, M, h, hb⟩ := digs_spec (by positivity) K _ _ _ _ hst h
  obtain ⟨xs, hxs, h⟩ := pws_spec (X := X) n _ [] _ trivial (by simp) h
  obtain ⟨b, l, h, hP⟩ := pack_spec _ _ _ hxs h
  obtain ⟨b', l', h, hM⟩ := pack_spec _ _ _ hxs h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Nat.ble_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, hbb⟩, hr₀, h⟩ := h
  simp only [ev, mul_zero, add_zero] at hP hM
  set A := b - b' + 1109067 * D with hA
  have hA' : (A : ℤ) = ev X P - ev X M + 1109067 * D := by
    rw [hP, hM, hA]
    push_cast [Nat.cast_sub hbb]
    ring
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  -- the values at the nodes
  have hval (v : ℕ) (hvv : v ≤ v₁) : |((ev v P : ℝ) - ev v M) - D * (G √((v : ℝ) / q) / Real.pi)| ≤
      2 * D := by
    have h₃ := hb v
    simp only [ev, Int.cast_zero, sub_zero, mul_zero, add_zero] at h₃
    have h₄ := G_series hq hvv hT
    push_cast at h₃
    have h₅ : ∑ j ∈ Finset.range K, (v : ℝ) ^ j ≤ D := by
      have : ∀ j ∈ Finset.range K, v ^ j ≤ v₁ ^ K := fun j hj =>
        (Nat.pow_le_pow_left hvv j).trans
          (Nat.pow_le_pow_right hv₁0 (Finset.mem_range.1 hj).le)
      have := Finset.sum_le_sum this
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
      have h' : ∑ j ∈ Finset.range K, v ^ j ≤ D :=
        this.trans (Nat.mul_le_mul_right _ hK)
      exact_mod_cast h'
    set S := ∑ j ∈ Finset.range K, cf j * ((v : ℝ) / (203040 * q)) ^ j
    have h₆ : |S - G √((v : ℝ) / q) / Real.pi| ≤ 1 := by
      have : S - G √((v : ℝ) / q) / Real.pi = -(G √((v : ℝ) / q) - Real.pi * S) / Real.pi := by
        field_simp
        ring
      rw [this, abs_div, abs_neg, abs_of_pos hπ, div_le_one hπ]
      exact h₄
    have h₇ := mul_le_mul_of_nonneg_left h₆ hDr.le
    rw [abs_le] at h₃
    rw [← abs_of_pos hDr, ← abs_mul, abs_of_pos hDr, abs_le] at h₇
    rw [abs_le]
    constructor <;> linarith [h₃.1, h₃.2, h₇.1, h₇.2]
  have hGb (x : ℝ) : |G x| ≤ 2213685 * Real.pi := by
    have hbb (x : ℝ) : |bes x| ≤ Real.pi := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (C := 1)
        (f := fun θ => Real.cos (x * Real.sin θ)) fun θ _ => Real.abs_cos_le_one _
      simpa [bes, abs_of_pos Real.pi_pos] using this
    have h₁ := psum_close (l := iniP) (φ := fun e => bes (√((e : ℝ) / 50760) * x))
      (ψ := fun _ => 0) (B := Real.pi) fun e _ => by simpa using hbb _
    have h₂ := psum_close (l := iniN) (φ := fun e => bes (√((e : ℝ) / 50760) * x))
      (ψ := fun _ => 0) (B := Real.pi) fun e _ => by simpa using hbb _
    have h0 (l : List (ℕ × ℕ)) : psum l (fun _ => 0) = 0 := by simp [psum]
    rw [h0, sub_zero] at h₁ h₂
    refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [← add_mul, mass]
  have hmod (v : ℕ) (hvv : v ≤ v₁) (hc : A % (X - v) ≤ 3400000 * D) :
      ((A % (X - v) : ℕ) : ℝ) ≤ D * (1109069 + G √((v : ℝ) / q) / Real.pi) := by
    have hvX : v ≤ 1000 * D := by
      have : 1000 ≤ D := Nat.le_mul_of_pos_right 1000 (by positivity)
      omega
    have h₃ := hval v hvv
    have h₄ : |G √((v : ℝ) / q) / Real.pi| ≤ 2213685 := by
      rw [abs_div, abs_of_pos hπ, div_le_iff₀ hπ]
      exact hGb _
    have h₅ := mul_le_mul_of_nonneg_left h₄ hDr.le
    rw [← abs_of_pos hDr, ← abs_mul, abs_of_pos hDr] at h₅
    rw [abs_le] at h₃ h₅
    have hp : ((A % (X - v) : ℕ) : ℤ) = 1109067 * D + (ev v P - ev v M) := by
      refine mod_eq (cap := 3400000 * D) (by omega) ?_ hc ?_
      · rw [hA']
        have := dvd_sub (ev_dvd X v P) (ev_dvd X v M)
        convert this using 1
        ring
      · have : |((1109067 * D + (ev v P - ev v M) : ℤ) : ℝ)| ≤ ((3322754 * D : ℕ) : ℝ) := by
          push_cast
          rw [abs_le]
          constructor <;> linarith [h₃.1, h₃.2, h₅.1, h₅.2]
        have : |1109067 * D + (ev v P - ev v M)| ≤ ((3322754 * D : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at this ⊢
        omega
    have hp' : ((A % (X - v) : ℕ) : ℝ) = 1109067 * D + ((ev v P : ℝ) - ev v M) := by
      rw [← Int.cast_natCast (R := ℝ), hp]
      push_cast
      rfl
    rw [hp']
    linarith [h₃.2]
  refine mesh_spec (t := t) (F := fun v => 1109069 + G √((v : ℝ) / q) / Real.pi) hD0 hmod
    (fun v g _ h₃ h₄ h₅ h₆ => interval hq ht h₃ h₄ h₅ h₆) gs v₀ _
    (hmod v₀ (Nat.le_add_right _ _) hr₀) le_rfl h h₁ h₂

private theorem segs_spec (L : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) : ∀ (k : ℕ) (st : Stack), OkS k st →
    segs L k (k.factorial ^ 2) (pm k).1 (pm k).2 st = true → ∀ s ∈ L, 0 < s.2.1 → ∀ t : ℝ, 0 ≤ t →
      s.2.2.2.1 ≤ s.2.1 * t ^ 2 → s.2.1 * t ^ 2 < s.2.2.2.1 + s.2.2.2.2.sum →
        1000038 * Real.pi ≤ 1109067 * Real.pi + G t := by
  induction L with
  | nil => exact fun k st _ _ s hs => absurd hs List.not_mem_nil
  | cons s L ih =>
    intro k st hst h
    rw [segs] at h
    obtain ⟨st', hst', h⟩ := sums_spec _ _ _ _ hst h
    rw [Bool.and_eq_true] at h
    intro s' hs' hq t ht h₁ h₂
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact seg_spec hq hst' h.1 ht h₁ h₂
    · exact ih _ _ hst' h.2 s' hs' hq t ht h₁ h₂

private theorem G_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t < 240) :
    1000038 * Real.pi ≤ 1109067 * Real.pi + G t := by
  have key {L : List (ℕ × ℕ × ℕ × ℕ × List ℕ)} (h : segs L 0 1 iniP iniN [] = true) (i q v s : ℕ)
      (hi : i < L.length) (e : (L[i].2.1, L[i].2.2.2.1, L[i].2.2.2.2.sum) = (q, v, s))
      (hq : 0 < q) (h₁ : (v : ℝ) ≤ q * t ^ 2) (h₂ : (q : ℝ) * t ^ 2 < v + s) :
      1000038 * Real.pi ≤ 1109067 * Real.pi + G t := by
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact segs_spec L 0 [] rfl h _ (List.getElem_mem hi) hq t ht h₁ h₂
  have h₀ : t ^ 2 < 57600 := by nlinarith
  have h₀' : 0 ≤ t ^ 2 := sq_nonneg t
  rcases lt_or_ge (t ^ 2) 4 with h₁ | h₁
  · exact key segs₁ 0 1024 0 4096 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge (t ^ 2) 64 with h₂ | h₂
  · exact key segs₁ 1 64 256 3840 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge (t ^ 2) 225 with h₃ | h₃
  · exact key segs₁ 2 4 256 644 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge (t ^ 2) 900 with h₄ | h₄
  · exact key segs₁ 3 1 225 675 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge (t ^ 2) 3600 with h₅ | h₅
  · exact key segs₁ 4 1 900 2700 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge (t ^ 2) 8100 with h₆ | h₆
  · exact key segs₁ 5 1 3600 4500 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge (t ^ 2) 14400 with h₇ | h₇
  · exact key segs₂ 0 1 8100 6300 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge (t ^ 2) 22500 with h₈ | h₈
  · exact key segs₂ 1 1 14400 8100 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge (t ^ 2) 32400 with h₉ | h₉
  · exact key segs₃ 0 1 22500 9900 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge (t ^ 2) 40000 with h₁₀ | h₁₀
  · exact key segs₃ 1 1 32400 7600 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge (t ^ 2) 48400 with h₁₁ | h₁₁
  · exact key segs₄ 0 1 40000 8400 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)
  · exact key segs₄ 1 1 48400 9200 (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith)

/-- `50760 d²`, with `48599 / 8460` for `√33`. -/
private def num (e : ℤ × ℤ × ℤ × ℤ) : ℤ := 8460 * e.1 + 48599 * e.2.1

private theorem split_sum (φ : ℕ → ℝ) :
    (wts.map fun e => (e.2.2.1 : ℝ) * φ (num e).toNat).sum = psum iniP φ - psum iniN φ := by
  have key (L : List (ℤ × ℤ × ℤ × ℤ)) :
      (L.map fun e => (e.2.2.1 : ℝ) * φ (num e).toNat).sum =
        psum ((L.filter fun e => decide (0 ≤ e.2.2.1) == true).map fun e =>
          ((8460 * e.1 + 48599 * e.2.1).toNat, e.2.2.1.natAbs)) φ -
        psum ((L.filter fun e => decide (0 ≤ e.2.2.1) == false).map fun e =>
          ((8460 * e.1 + 48599 * e.2.1).toNat, e.2.2.1.natAbs)) φ := by
    induction L with
    | nil => simp [psum]
    | cons e L ih =>
      rw [List.map_cons, List.sum_cons, ih]
      by_cases h : 0 ≤ e.2.2.1
      · have h' : ((e.2.2.1.natAbs : ℕ) : ℝ) = e.2.2.1 := by
          rw [Nat.cast_natAbs, abs_of_nonneg h]
        rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h)]
        simp only [List.map_cons, psum_cons, h', num]
        ring
      · have h' : ((e.2.2.1.natAbs : ℕ) : ℝ) = -e.2.2.1 := by
          rw [Nat.cast_natAbs, abs_of_neg (not_le.1 h), Int.cast_neg]
        rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using h)]
        simp only [List.map_cons, psum_cons, h', num]
        ring
  rw [← ini_eq.1, ← ini_eq.2]
  exact key wts

private theorem bes_lipschitz (x y : ℝ) : |bes x - bes y| ≤ Real.pi / 4 * |x ^ 2 - y ^ 2| := by
  have hpt (θ : ℝ) : ‖Real.cos (x * Real.sin θ) - Real.cos (y * Real.sin θ)‖ ≤
      |x ^ 2 - y ^ 2| / 2 * Real.sin θ ^ (2 * 1) := by
    rw [Real.norm_eq_abs, Real.cos_sub_cos, abs_mul, abs_mul]
    have h₁ := Real.abs_sin_le_abs (x := (x * Real.sin θ + y * Real.sin θ) / 2)
    have h₂ := Real.abs_sin_le_abs (x := (x * Real.sin θ - y * Real.sin θ) / 2)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) h₂ (abs_nonneg _)
      (by positivity)).trans_eq ?_
    have e : -2 * ((x * Real.sin θ + y * Real.sin θ) / 2) *
        ((x * Real.sin θ - y * Real.sin θ) / 2) =
          -((x ^ 2 - y ^ 2) * (Real.sin θ ^ (2 * 1) / 2)) := by
      ring
    rw [← abs_mul, ← abs_mul, e, abs_neg, abs_mul,
      abs_of_nonneg (show 0 ≤ Real.sin θ ^ (2 * 1) / 2 by rw [mul_one]; positivity)]
    ring
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) Real.pi_pos.le
    (ae_of_all _ fun θ _ => hpt θ) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_sin_pow_two_mul, Real.norm_eq_abs] at h
  norm_num [Nat.factorial] at h
  rw [bes, bes]
  linarith

private theorem lsum_le {L : List (ℤ × ℤ × ℤ × ℤ)} {f g B : ℤ × ℤ × ℤ × ℤ → ℝ}
    (h : ∀ e ∈ L, f e - B e ≤ g e) : (L.map f).sum - (L.map B).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have h₁ := h e List.mem_cons_self
    have h₂ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- The fourth entry `z` of a weight bounds `10 ^ 6 |J₀(d t)|` for `t ≥ 240`. -/
private theorem wts_ok : ∀ e ∈ wts, 4 ≤ num e ∧ |e.2.1| ≤ 7 ∧ 0 ≤ e.2.2.2 ∧
    (66 * 10 ^ 10) ^ 2 * 50760000 ≤ e.2.2.2 ^ 4 * 240 ^ 2 * (1000 * num e - 1) := by
  decide +kernel

private theorem sqrt33 : |√33 - 48599 / 8460| ≤ 13 / 10 ^ 10 := by
  have h₁ : 48599 / 8460 - 13 / 10 ^ 10 ≤ √(33 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have h₂ : √(33 : ℝ) ≤ 48599 / 8460 := Real.sqrt_le_iff.2 (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem dist_sq (e : ℤ × ℤ × ℤ × ℤ) :
    |((e.1 : ℝ) + e.2.1 * √33) / 6 - (num e : ℝ) / 50760| ≤ |(e.2.1 : ℝ)| * (13 / 10 ^ 10 / 6) := by
  have : ((e.1 : ℝ) + e.2.1 * √33) / 6 - (num e : ℝ) / 50760 =
      e.2.1 * ((√33 - 48599 / 8460) / 6) := by
    simp only [num]
    push_cast
    ring
  rw [this, abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
  have := sqrt33
  gcongr

private theorem weight_near {t : ℝ} (ht : 0 ≤ t) (ht' : t < 240) : 1000000 * Real.pi ≤
    1109067 * Real.pi +
      (wts.map fun e => (e.2.2.1 : ℝ) * bes (√(((e.1 : ℝ) + e.2.1 * √33) / 6) * t)).sum := by
  have hπ := Real.pi_pos
  have hG := G_lower ht ht'
  rw [G, ← split_sum fun e => bes (√((e : ℝ) / 50760) * t)] at hG
  have h := lsum_le (L := wts)
    (f := fun e => (e.2.2.1 : ℝ) * bes (√(((num e).toNat : ℝ) / 50760) * t))
    (g := fun e => (e.2.2.1 : ℝ) * bes (√(((e.1 : ℝ) + e.2.1 * √33) / 6) * t))
    (B := fun e => |(e.2.2.1 : ℝ)| * |(e.2.1 : ℝ)| * (Real.pi * (312 / 10 ^ 8))) fun e he => by
      obtain ⟨h₁, h₂, -, -⟩ := wts_ok e he
      have hc : (((num e).toNat : ℕ) : ℝ) = num e := by
        exact_mod_cast Int.toNat_of_nonneg (by linarith : 0 ≤ num e)
      have hn : (4 : ℝ) ≤ num e := by exact_mod_cast h₁
      have hs : |(e.2.1 : ℝ)| ≤ 7 := by exact_mod_cast h₂
      have hd := dist_sq e
      have hpos : 0 ≤ ((e.1 : ℝ) + e.2.1 * √33) / 6 := by
        have := (abs_le.1 hd).1
        linarith
      have hl := bes_lipschitz (√(((e.1 : ℝ) + e.2.1 * √33) / 6) * t) (√((num e : ℝ) / 50760) * t)
      rw [mul_pow, mul_pow, Real.sq_sqrt hpos, Real.sq_sqrt (by positivity), ← sub_mul, abs_mul,
        abs_of_nonneg (sq_nonneg t)] at hl
      have ht2 : t ^ 2 ≤ 57600 := by nlinarith
      have h₃ := hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul hd ht2 (sq_nonneg t)
        (by positivity)) (by positivity))
      have h₄ := mul_le_mul_of_nonneg_left h₃ (abs_nonneg (e.2.2.1 : ℝ))
      rw [← abs_mul, mul_sub] at h₄
      have h₅ := (abs_le.1 h₄).1
      simp only [hc]
      linarith
  have hB : (wts.map fun e : ℤ × ℤ × ℤ × ℤ => |(e.2.2.1 : ℝ)| * |(e.2.1 : ℝ)| *
      (Real.pi * (312 / 10 ^ 8))).sum ≤ 38 * Real.pi := by
    rw [List.sum_map_mul_right]
    have : (wts.map fun e : ℤ × ℤ × ℤ × ℤ => |(e.2.2.1 : ℝ)| * |(e.2.1 : ℝ)|).sum ≤ 4000000 := by
      norm_num [wts]
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.pi * (312 / 10 ^ 8) by positivity)
    linarith
  linarith

private theorem weight_far {t : ℝ} (ht : 240 ≤ t) : 1000000 * Real.pi ≤ 1109067 * Real.pi +
    (wts.map fun e => (e.2.2.1 : ℝ) * bes (√(((e.1 : ℝ) + e.2.1 * √33) / 6) * t)).sum := by
  have hπ := Real.pi_pos
  have h := lsum_le (L := wts) (f := fun _ => 0)
    (g := fun e => (e.2.2.1 : ℝ) * bes (√(((e.1 : ℝ) + e.2.1 * √33) / 6) * t))
    (B := fun e => |(e.2.2.1 : ℝ)| * (e.2.2.2 : ℝ) * (Real.pi / 10 ^ 6)) fun e he => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := wts_ok e he
      have hn : (4 : ℝ) ≤ num e := by exact_mod_cast h₁
      have hs : |(e.2.1 : ℝ)| ≤ 7 := by exact_mod_cast h₂
      have hz : (0 : ℝ) ≤ e.2.2.2 := by exact_mod_cast h₃
      have hk : ((66 * 10 ^ 10) ^ 2 * 50760000 : ℝ) ≤
        (e.2.2.2 : ℝ) ^ 4 * 240 ^ 2 * (1000 * num e - 1) := by exact_mod_cast h₄
      have hd := (abs_le.1 (dist_sq e)).1
      set d := ((e.1 : ℝ) + e.2.1 * √33) / 6
      have hd' : (1000 * num e - 1 : ℝ) / 50760000 ≤ d := by linarith
      have hpos : 0 ≤ d := le_trans (by linarith) hd'
      set x := √d * t with hx
      have hx0 : 0 ≤ x := by positivity
      have hx2 : (1000 * num e - 1 : ℝ) / 50760000 * 240 ^ 2 ≤ x ^ 2 := by
        rw [hx, mul_pow, Real.sq_sqrt hpos]
        exact mul_le_mul hd' (by gcongr) (by positivity) hpos
      have hx3 : 2 ≤ x := by
        refine (sq_le_sq₀ (by norm_num) hx0).1 ?_
        linarith
      have hb := bes_decay hx3
      set z : ℝ := (e.2.2.2 : ℝ) with hzdef
      have hxz : 66 / 100 ≤ x * (z / 10 ^ 6) ^ 2 := by
        refine (sq_le_sq₀ (by norm_num) (by positivity)).1 ?_
        have := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ z ^ 4 by positivity)
        have e₁ : (x * (z / 10 ^ 6) ^ 2) ^ 2 = z ^ 4 * x ^ 2 / 10 ^ 24 := by ring
        rw [e₁, le_div_iff₀ (by positivity)]
        linarith
      have hbz : |bes x| ≤ z * (Real.pi / 10 ^ 6) := by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        refine le_of_mul_le_mul_left (hb.trans ?_) (show 0 < x by linarith)
        have := mul_le_mul_of_nonneg_right hxz (sq_nonneg Real.pi)
        linarith
      have := mul_le_mul_of_nonneg_left hbz (abs_nonneg (e.2.2.1 : ℝ))
      rw [← abs_mul] at this
      have := (abs_le.1 this).1
      linarith
  have hB : (wts.map fun e : ℤ × ℤ × ℤ × ℤ => |(e.2.2.1 : ℝ)| * (e.2.2.2 : ℝ) *
      (Real.pi / 10 ^ 6)).sum ≤ 109067 * Real.pi := by
    rw [List.sum_map_mul_right]
    have : (wts.map fun e : ℤ × ℤ × ℤ × ℤ => |(e.2.2.1 : ℝ)| * (e.2.2.2 : ℝ)).sum ≤
        109067000000 := by
      norm_num [wts]
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.pi / 10 ^ 6 by positivity)
    linarith
  have h0 : (wts.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rw [h0] at h
  linarith

/-- The lower bound of the weight function, in the form used by the averaging argument. -/
private theorem weight_lower {t : ℝ} (ht : 0 ≤ t) : 1000000 * Real.pi ≤ 1109067 * Real.pi +
    (wts.map fun e => (e.2.2.1 : ℝ) * bes (√(((e.1 : ℝ) + e.2.1 * √33) / 6) * t)).sum :=
  (lt_or_ge t 240).elim (weight_near ht) weight_far

/-- The point `a + b ω + (c + d ω) η` with `ω = 1/2 + i √3/2` and `η = 5/6 + i √11/6`. -/
private noncomputable def emb (z : Quad) : ℂ :=
  ⟨z.1 + z.2.1 / 2 + 5 * z.2.2.1 / 6 + 5 * z.2.2.2 / 12 - z.2.2.2 * (√3 * √11) / 12,
    √3 * (z.2.1 / 2 + 5 * z.2.2.2 / 12) + √11 * (z.2.2.1 / 6 + z.2.2.2 / 12)⟩

private noncomputable def om : ℂ := ⟨1 / 2, √3 / 2⟩
private noncomputable def et : ℂ := ⟨5 / 6, √11 / 6⟩

private theorem sq3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
private theorem sq11 : √11 * √11 = (11 : ℝ) := Real.mul_self_sqrt (by norm_num)
private theorem sq33 : √3 * √11 = √33 := by
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

private theorem norm_om : ‖om‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [om]
  linear_combination (1 / 4) * sq3

private theorem norm_et : ‖et‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [et]
  linear_combination (1 / 36) * sq11

private theorem emb_diff (x y : Quad) : emb (diff x y) = emb x - emb y := by
  apply Complex.ext
  · simp only [emb, diff, Complex.sub_re]
    push_cast
    ring
  · simp only [emb, diff, Complex.sub_im]
    push_cast
    ring

private theorem emb_zero : emb (0, 0, 0, 0) = 0 := by
  apply Complex.ext <;> simp [emb]

private theorem emb_rot (z : Quad) : emb (rot z) = om * emb z := by
  apply Complex.ext
  · simp only [emb, rot, om, Complex.mul_re]
    push_cast
    linear_combination (z.2.1 / 4 + 5 * z.2.2.2 / 24 : ℝ) * sq3
  · simp only [emb, rot, om, Complex.mul_im]
    push_cast
    linear_combination (z.2.2.2 * √11 / 24 : ℝ) * sq3

private theorem emb_refl (z : Quad) : emb (refl z) = et * (starRingEnd ℂ) (emb z) := by
  apply Complex.ext
  · simp only [emb, refl, et, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    push_cast
    linear_combination (-(z.2.2.1 / 36 + z.2.2.2 / 72) : ℝ) * sq11
  · simp only [emb, refl, et, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    push_cast
    linear_combination (z.2.2.2 * √3 / 72 : ℝ) * sq11

private theorem norm_emb (z : Quad) :
    ‖emb z‖ = √((((nsq z).1 : ℝ) + (nsq z).2.1 * √33) / 6) := by
  rw [← Real.sqrt_sq (norm_nonneg (emb z)), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    ← sq33]
  congr 1
  simp only [emb, nsq]
  push_cast
  linear_combination
    ((z.2.2.2 : ℝ) ^ 2 * √11 ^ 2 / 144 + (z.2.1 / 2 + 5 * z.2.2.2 / 12) ^ 2) * sq3 +
    (3 * (z.2.2.2 : ℝ) ^ 2 / 144 + (z.2.2.1 / 6 + z.2.2.2 / 12) ^ 2) * sq11

private theorem avg_rotN (b : ℂ → ℝ) (n : ℕ) (x : Quad × Quad) :
    avg b (emb (rotN n x).1) (emb (rotN n x).2) = avg b (emb x.1) (emb x.2) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [rotN, ih, emb_rot, emb_rot, avg_rot b norm_om]

private theorem avg_act (b : ℂ → ℝ) (code : ℕ) (x : Quad × Quad) :
    avg b (emb (act code x).1) (emb (act code x).2) = avg b (emb x.1) (emb x.2) := by
  rw [act, avg_rotN]
  split_ifs <;>
    simp only [emb_refl, avg_refl b norm_et, emb_diff, emb_zero, zero_sub, avg_shift,
      avg_swap b] <;>
    rw [avg_swap b, avg_shift, avg_swap b]

/-- The value of a congruence class of certificate terms. -/
private noncomputable def cls (b : ℂ → ℝ) (k : Key) : ℝ :=
  if k.1 then 4 * ∫ ξ, spec b ξ *
    bes (√(((k.2.1.1 : ℝ) + k.2.1.2.1 * √33) / 6) * (2 * Real.pi * ‖ξ‖))
  else avg b (emb k.2.1) (emb k.2.2)

private theorem avg_key {b : ℂ → ℝ} (h : Good b) (t : Term) :
    avg b (emb (pt t.2.1) - emb (pt t.1)) (emb (pt t.2.2.1) - emb (pt t.1)) = cls b (key t) := by
  rw [← emb_diff, ← emb_diff, key]
  split_ifs with hjk
  · rw [← hjk, avg_diag h, norm_emb, cls, ite_eq_left rfl]
    congr 2
    ext ξ
    congr 2
    ring
  · simp only [cls, avg_act, Bool.false_eq_true, ite_false]

private theorem cls_unit {b : ℂ → ℝ} (h : Good b) :
    cls b (true, (6, 0, 0, 0), (0, 0, 0, 0)) = 0 := by
  rw [← avg_unit h (norm_one (α := ℂ)), avg_diag h, cls, ite_eq_left rfl]
  congr 2
  ext ξ
  congr 2
  norm_num

private theorem exists_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖emb (pt i)‖ ≤ C := by
  have h0 : ∀ x ∈ pts.map fun z => ‖emb z‖, 0 ≤ x := fun x hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg _
  refine ⟨(pts.map fun z => ‖emb z‖).sum, List.sum_nonneg h0, fun i => ?_⟩
  by_cases hi : i < pts.length
  · refine List.single_le_sum h0 _ (List.mem_map.2 ⟨pts[i], List.getElem_mem hi, ?_⟩)
    simp [pt, List.getD_eq_getElem?_getD, hi]
  · have : pt i = (0, 0, 0, 0) := by
      simp [pt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)]
    rw [this, emb_zero, norm_zero]
    exact List.sum_nonneg h0

private theorem terms_ind_le {B : Set ℂ} {R C : ℝ} (hBR : B ⊆ Metric.ball 0 R)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≠ 1) (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ ≤ C)
    (hu : ∀ i j, nsq (diff (pt i) (pt j)) = (6, 0, 0, 0) → ‖z i - z j‖ = 1) (θ : ℝ) (u : ℂ) :
    (terms.map fun t => (t.2.2.2.1 : ℝ) *
      (B.indicator (fun _ => (1 : ℝ)) (u + Complex.exp (θ * Complex.I) * z t.1) *
        B.indicator (fun _ => 1) (u + Complex.exp (θ * Complex.I) * z t.2.1) *
        B.indicator (fun _ => 1) (u + Complex.exp (θ * Complex.I) * z t.2.2.1))).sum ≤
      (Metric.ball (0 : ℂ) (R + C)).indicator (fun _ => 250000) u := by
  classical
  let σ (i : ℕ) : Bool := decide (u + Complex.exp (θ * Complex.I) * z i ∈ B)
  have hval (t : Term) : (t.2.2.2.1 : ℝ) *
      (B.indicator (fun _ => (1 : ℝ)) (u + Complex.exp (θ * Complex.I) * z t.1) *
        B.indicator (fun _ => 1) (u + Complex.exp (θ * Complex.I) * z t.2.1) *
        B.indicator (fun _ => 1) (u + Complex.exp (θ * Complex.I) * z t.2.2.1)) =
      ((val σ t : ℤ) : ℝ) := by
    simp only [Set.indicator_apply, val, σ, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> simp_all
  have hsum (L : List Term) : (L.map fun t => ((val σ t : ℤ) : ℝ)).sum =
      (((L.map (val σ)).sum : ℤ) : ℝ) := by
    induction L with
    | nil => simp
    | cons t L ih => simp only [List.map_cons, List.sum_cons, ih, Int.cast_add]
  simp only [hval, hsum]
  by_cases hi : ∃ i, σ i = true
  · obtain ⟨i, hi⟩ := hi
    have hmem := hBR (of_decide_eq_true hi)
    have hub : u ∈ Metric.ball (0 : ℂ) (R + C) := by
      rw [mem_ball_zero_iff] at hmem ⊢
      have h₁ : ‖Complex.exp (θ * Complex.I) * z i‖ ≤ C := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hz i
      have h₂ := norm_sub_le (u + Complex.exp (θ * Complex.I) * z i)
        (Complex.exp (θ * Complex.I) * z i)
      rw [add_sub_cancel_right] at h₂
      linarith
    rw [Set.indicator_of_mem hub]
    exact_mod_cast terms_le σ fun i j hij hs => by
      refine hB _ (of_decide_eq_true hs.1) _ (of_decide_eq_true hs.2) ?_
      rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        hu i j hij]
  · have hz : (terms.map (val σ)).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      have : σ t.1 = false := by simpa using fun h => hi ⟨t.1, h⟩
      simp [val, this]
    rw [hz, Int.cast_zero]
    exact Set.indicator_nonneg (fun _ _ => by norm_num) _

private theorem main_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Set ℂ) (R : ℝ), 0 ≤ R → MeasurableSet B →
    B ⊆ Metric.ball 0 R → (∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≠ 1) →
      volume.real B ≤ 1 / 4 * (Real.pi * (R + C) ^ 2) := by
  obtain ⟨C, hC, hz⟩ := exists_bound
  refine ⟨C, hC, fun B R hR hm hBR hB => ?_⟩
  have hfin : volume B ≠ ⊤ := ((measure_mono hBR).trans_lt measure_ball_lt_top).ne
  set b : ℂ → ℝ := B.indicator fun _ => 1 with hb
  have hg : Good b :=
    { meas := measurable_const.indicator hm
      int := (integrableOn_const hfin).integrable_indicator hm
      range := fun u => by by_cases hu : u ∈ B <;> simp [hb, hu]
      unit := fun u v huv => by
        by_cases hu : u ∈ B
        · by_cases hv : v ∈ B
          · exact absurd huv (hB u hu v hv)
          · simp [hb, hv]
        · simp [hb, hu] }
  have hu (i j : ℕ) (hij : nsq (diff (pt i) (pt j)) = (6, 0, 0, 0)) :
      ‖emb (pt i) - emb (pt j)‖ = 1 := by
    rw [← emb_diff, norm_emb, hij]
    norm_num
  have h₁ := sum_avg₁_le hg terms (fun t => (t.2.2.2.1 : ℝ)) (fun t => emb (pt t.1))
    (fun t => emb (pt t.2.1)) (fun t => emb (pt t.2.2.1)) (add_nonneg hR hC)
    (terms_ind_le hBR hB (fun i => emb (pt i)) hz hu)
  have h₂ := sum_avg₁_le hg terms (fun t => (t.2.2.2.1 : ℝ))
    (fun t => (starRingEnd ℂ) (emb (pt t.1))) (fun t => (starRingEnd ℂ) (emb (pt t.2.1)))
    (fun t => (starRingEnd ℂ) (emb (pt t.2.2.1))) (add_nonneg hR hC)
    (terms_ind_le hBR hB (fun i => (starRingEnd ℂ) (emb (pt i)))
      (fun i => (Complex.norm_conj _).trans_le (hz i)) fun i j hij => by
        rw [← map_sub, Complex.norm_conj, hu i j hij])
  have h₃ := add_le_add h₁ h₂
  rw [← List.sum_map_add] at h₃
  simp only [← mul_add, ← map_sub] at h₃
  change (terms.map fun t => (t.2.2.2.1 : ℝ) * avg b (emb (pt t.2.1) - emb (pt t.1))
    (emb (pt t.2.2.1) - emb (pt t.1))).sum ≤ _ at h₃
  simp only [avg_key hg] at h₃
  rw [terms_sum (cls b) (cls_unit hg)] at h₃
  obtain ⟨hi, he⟩ := spec_facts hg.int hg.memLp
  have hbc : Continuous bes :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_bes x).continuousAt
  have hbb (x : ℝ) : ‖bes x‖ ≤ Real.pi := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (C := 1)
      (f := fun θ => Real.cos (x * Real.sin θ)) fun θ _ => Real.abs_cos_le_one _
    simpa [bes, abs_of_pos Real.pi_pos] using this
  have hint (d : ℝ) : Integrable fun ξ => spec b ξ * bes (d * (2 * Real.pi * ‖ξ‖)) :=
    hi.mul_bdd (c := Real.pi) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun ξ => hbb _)
  let dd (e : ℤ × ℤ × ℤ × ℤ) : ℝ := √(((e.1 : ℝ) + e.2.1 * √33) / 6)
  obtain ⟨hi₂, he₂⟩ := int_list (μ := volume) wts (fun e ξ => (e.2.2.1 : ℝ) *
    (spec b ξ * bes (dd e * (2 * Real.pi * ‖ξ‖)))) fun e => (hint _).const_mul _
  have h₀ : cls b (true, (0, 0, 0, 0), (0, 0, 0, 0)) = 4 * (Real.pi * volume.real B) := by
    have : ∫ u, b u ^ 2 = volume.real B := by
      have : (fun u => b u ^ 2) = B.indicator fun _ => 1 := by
        ext u
        by_cases hu : u ∈ B <;> simp [hb, hu]
      rw [this, integral_indicator hm]
      simp
    rw [cls, ite_eq_left rfl, ← this, ← he, ← integral_const_mul Real.pi]
    congr 2
    ext ξ
    simp [bes, mul_comm]
  have hw : (wts.map fun e => (e.2.2.1 : ℝ) *
      cls b (true, (e.1, e.2.1, 0, 0), (0, 0, 0, 0))).sum = 4 * ∫ ξ, (wts.map fun e =>
        (e.2.2.1 : ℝ) * (spec b ξ * bes (dd e * (2 * Real.pi * ‖ξ‖)))).sum := by
    rw [he₂, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [cls, ite_true, integral_const_mul, dd]
    ring
  have hlow : (1000000 - 1109067) * Real.pi * ∫ ξ, spec b ξ ≤ ∫ ξ, (wts.map fun e =>
        (e.2.2.1 : ℝ) * (spec b ξ * bes (dd e * (2 * Real.pi * ‖ξ‖)))).sum := by
    rw [← integral_const_mul]
    refine integral_mono (hi.const_mul _) hi₂ fun ξ => ?_
    have h := mul_le_mul_of_nonneg_left (weight_lower (t := 2 * Real.pi * ‖ξ‖) (by positivity))
      (show 0 ≤ spec b ξ from sq_nonneg _)
    have hs : (wts.map fun e => (e.2.2.1 : ℝ) * (spec b ξ * bes (dd e * (2 * Real.pi * ‖ξ‖)))).sum =
        spec b ξ * (wts.map fun e => (e.2.2.1 : ℝ) * bes (dd e * (2 * Real.pi * ‖ξ‖))).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun e _ => by ring
    simp only [hs]
    simp only [dd]
    linarith
  have hB2 : ∫ ξ, spec b ξ = volume.real B := by
    have h := h₀
    rw [cls, ite_eq_left rfl] at h
    have hπ := Real.pi_pos
    have h' : ∫ ξ, spec b ξ * bes (√((((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * √33) / 6) *
        (2 * Real.pi * ‖ξ‖)) = Real.pi * ∫ ξ, spec b ξ := by
      rw [← integral_const_mul]
      congr 1
      ext ξ
      simp [bes, mul_comm]
    have h'' := mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) h
    rw [h'] at h''
    exact mul_left_cancel₀ hπ.ne' h''
  rw [h₀, hw] at h₃
  rw [hB2] at hlow
  have hπ := Real.pi_pos
  have h₄ : Real.pi * volume.real B ≤ Real.pi * (1 / 4 * (Real.pi * (R + C) ^ 2)) := by
    nlinarith [h₃, hlow]
  exact le_of_mul_le_mul_left h₄ hπ

/-- The transfer from bounded subsets of `ℂ` to the upper density in the plane. -/
private theorem limsup_le {C : ℝ} (hC : 0 ≤ C) (H : ∀ (B : Set ℂ) (R : ℝ), 0 ≤ R →
    MeasurableSet B → B ⊆ Metric.ball 0 R → (∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≠ 1) →
      volume.real B ≤ 1 / 4 * (Real.pi * (R + C) ^ 2)) :
    unitDistanceAvoidingDensityAtMostQuarter := by
  intro A hA hdist
  let e := Complex.orthonormalBasisOneI.repr
  have he : MeasurePreserving e volume volume := e.measurePreserving
  have hball (R : ℝ) : e ⁻¹' Metric.ball 0 R = Metric.ball 0 R := by
    ext x
    simp
  have hvol (R : ℝ) : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) =
      volume (Metric.ball (0 : ℂ) R) := by
    rw [← hball, he.measure_preimage measurableSet_ball.nullMeasurableSet]
  have hle : ∀ᶠ R : ℝ in Filter.atTop, volume (A ∩ Metric.ball 0 R) /
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) ≤
        ENNReal.ofReal (1 / 4 * ((R + C) / R) ^ 2) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hm : MeasurableSet (A ∩ Metric.ball 0 R) := hA.inter measurableSet_ball
    have hb := H (e ⁻¹' (A ∩ Metric.ball 0 R)) R hR.le (he.measurable hm)
      (by rw [Set.preimage_inter, hball]; exact Set.inter_subset_right) fun x hx y hy h =>
        hdist _ hx.1 _ hy.1 (by rw [e.dist_map, dist_eq_norm, h])
    have hπ := Real.pi_pos
    have hball' : volume (Metric.ball (0 : ℂ) R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
      rw [Complex.volume_ball, ENNReal.ofReal_mul hπ.le, ENNReal.ofReal_pow hR.le, mul_comm]
      congr 1
      exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
    have hfin : volume (e ⁻¹' (A ∩ Metric.ball 0 R)) ≠ ⊤ := by
      refine ((measure_mono ?_).trans_lt (measure_ball_lt_top (x := (0 : ℂ)) (r := R))).ne
      rw [Set.preimage_inter, hball]
      exact Set.inter_subset_right
    rw [hvol, hball', ← he.measure_preimage hm.nullMeasurableSet, ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 (hb.trans_eq ?_))
    field_simp
  have hlim : Filter.Tendsto (fun R : ℝ => ENNReal.ofReal (1 / 4 * ((R + C) / R) ^ 2))
      Filter.atTop (nhds (1 / 4)) := by
    have h₁ : Filter.Tendsto (fun R : ℝ => 1 + C / R) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (Filter.Tendsto.const_div_atTop Filter.tendsto_id C)
    have h₂ := ENNReal.tendsto_ofReal ((h₁.pow 2).const_mul (1 / 4))
    have h₃ : ENNReal.ofReal (1 / 4 * (1 + 0) ^ 2) = 1 / 4 := by
      rw [add_zero, one_pow, mul_one, ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [h₃] at h₂
    refine h₂.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    rw [add_div, div_self hR.ne']
  exact (Filter.limsup_le_limsup hle).trans_eq hlim.limsup_eq

/--
Resolved true: Ambrus, Csiszárik, Matolcsi, Varga and Zsámboki proved (Theorem 1) that every
Lebesgue-measurable planar set avoiding unit distances has upper density at most `0.2470 < 1/4`,
Erdős's conjecture; erdosproblems.com/232 lists the problem as proved. Source: T. F. Bloom, Erdős
Problems, Problem #232, https://www.erdosproblems.com/232 (status PROVED); resolution: G. Ambrus, A.
Csiszárik, M. Matolcsi, D. Varga and P. Zsámboki, The density of planar sets avoiding unit
distances, Math. Program. 207 (2024), 303-327, arXiv:2207.14179, Theorem 1: any Lebesgue measurable,
1-avoiding planar set has upper density at most 0.2470 < 1/4, with the upper density limsup_{R → ∞}
λ(A ∩ B(x, R)) / λ(B(x, R)) of §1, https://doi.org/10.1007/s10107-023-02012-9.
-/
public theorem unitDistanceAvoidingDensityAtMostQuarter_holds :
    unitDistanceAvoidingDensityAtMostQuarter
    := by
  obtain ⟨C, hC, H⟩ := main_bound
  exact limsup_le hC H

/-- Completion corollary: the density bound `1 / 4` also holds for every Lebesgue-measurable
(`NullMeasurableSet A volume`) planar set avoiding unit distances. -/
public theorem unitDistanceAvoidingDensityAtMostQuarter_nullMeasurable
    (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : NullMeasurableSet A volume)
    (h1 : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) :
    Filter.limsup (fun R : ℝ =>
      volume (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) /
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
      Filter.atTop ≤ (1 / 4 : ENNReal) := by
  obtain ⟨B, hBA, hBm, hBae⟩ := hA.exists_measurable_subset_ae_eq
  have hB1 : ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1 := fun x hx y hy => h1 x (hBA hx) y (hBA hy)
  have hAB : volume (A \ B) = 0 := by
    refine measure_mono_null ?_ (Filter.EventuallyEqSet.symm hBae)
    rintro x ⟨hxA, hxB⟩ h
    exact hxB (h.1 hxA)
  have heq : ∀ R : ℝ,
      volume (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) =
        volume (B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) := fun R => by
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_left _ hBA))
    calc volume (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
        ≤ volume ((B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) ∪ (A \ B)) :=
          measure_mono fun x hx => by
            by_cases h : x ∈ B
            · exact Or.inl ⟨h, hx.2⟩
            · exact Or.inr ⟨hx.1, h⟩
      _ ≤ volume (B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) + volume (A \ B) :=
          measure_union_le _ _
      _ = volume (B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) := by rw [hAB, add_zero]
  simpa only [heq] using unitDistanceAvoidingDensityAtMostQuarter_holds B hBm hB1

end MathlibExt.Geometry.UnitDistanceAvoidingDensityErdosProblem232Wanted
