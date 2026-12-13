/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The discrete cosine moment problem

Averaging the finite Toeplitz quadratic forms gives nonnegative Fejér densities. Their masses
are fixed and every cosine moment tends to the prescribed value.
-/

public noncomputable section
namespace Real.CosineMoments
open MeasureTheory Matrix Finset Set Filter
open scoped Topology ENNReal NNReal BigOperators

private abbrev lag (i j : ℕ) := (i - j) + (j - i)
private abbrev T (y : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ y (lag i j)
private def wave (k : ℕ) (x : ℝ) := cos (k * x)
private def test (k : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (wave k) (by unfold wave; fun_prop) 1
    (fun x ↦ by simpa [wave, Real.norm_eq_abs] using abs_cos_le_one (k * x))
private lemma wave_lag (i j : ℕ) (t : ℝ) :
    wave (lag i j) t = cos (i * t) * cos (j * t) + sin (i * t) * sin (j * t) := by
  rw [← cos_sub]; rcases le_total j i with le|le
  · simp only [wave, lag, Nat.sub_eq_zero_of_le le, add_zero, Nat.cast_sub le, sub_mul]
  · simp only [wave, lag, Nat.sub_eq_zero_of_le le, zero_add, Nat.cast_sub le, sub_mul]
    rw [← cos_neg, neg_sub]
private lemma quad (y : ℕ → ℝ) {N : ℕ} (v : Fin N → ℝ) :
    star v ⬝ᵥ (T y N *ᵥ v) = ∑ i : Fin N, ∑ j : Fin N, v i * y (lag i j) * v j := by
  simp [dotProduct, mulVec, T, mul_sum, mul_assoc]

private lemma from_measure (y : ℕ → ℝ) (μ : FiniteMeasure ℝ)
    (mom : ∀ k, ∫ t, wave k t ∂(μ : Measure ℝ) = y k) (N : ℕ) : (T y N).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]; constructor
  · apply IsHermitian.ext; intro i j; simp [T, lag, add_comm]
  · intro v; rw [quad]
    let f (i j : Fin N) (t : ℝ) := v i * wave (lag i j) t * v j
    have integ (i j : Fin N) : Integrable (f i j) (μ : Measure ℝ) :=
      (((test (lag i j)).integrable (μ := (μ : Measure ℝ))).const_mul (v i)).mul_const (v j)
    have eq (i j : Fin N) : v i * y (lag i j) * v j = ∫ t, f i j t ∂(μ : Measure ℝ) := by
      dsimp [f]; rw [integral_mul_const, integral_const_mul, mom]
    have inner (i : Fin N) := integral_finsetSum univ (fun j _ ↦ integ i j)
    simp_rw [eq, ← inner]
    rw [← integral_finsetSum univ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ integ i j))]
    apply integral_nonneg; intro t
    have gram : ∑ i, ∑ j, f i j t =
        (∑ i, v i * cos (i * t)) ^ 2 + (∑ i, v i * sin (i * t)) ^ 2 := by
      simp only [f, wave_lag, pow_two, sum_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    change 0 ≤ ∑ i, ∑ j, f i j t
    rw [gram]; positivity

private def pairSum (u : ℕ → ℝ) (N : ℕ) := ∑ i ∈ range N, ∑ j ∈ range N, u (lag i j)
private lemma pair_step (u : ℕ → ℝ) (N : ℕ) : pairSum u (N + 1) =
    pairSum u N + 2 * (∑ j ∈ range N, u (j + 1)) + u 0 := by
  have row : (∑ i ∈ range N, u (lag N i)) = ∑ i ∈ range N, u (i + 1) := by
    rw [← sum_range_reflect (fun i ↦ u (i + 1)) N]; apply sum_congr rfl; intro i hi
    congr 1; dsimp [lag]; have := mem_range.mp hi; omega
  have col : (∑ i ∈ range N, u (lag i N)) = ∑ i ∈ range N, u (i + 1) := by
    simpa only [lag, add_comm (N - _)] using row
  rw [pairSum, sum_range_succ]; simp_rw [sum_range_succ]; rw [sum_add_distrib, row, col]
  change pairSum u N + _ + (_ + u (lag N N)) = _; simp only [lag, Nat.sub_self, add_zero]; ring

private lemma pair_count (u : ℕ → ℝ) (N : ℕ) : pairSum u N =
    N * u 0 + 2*∑ j ∈ range N, (N - (j + 1) : ℝ) * u (j + 1) := by
  induction N with
  | zero => simp [pairSum]
  | succ N ih =>
    rw [pair_step, ih, sum_range_succ (fun j ↦ ((N + 1 : ℕ) - (j + 1) : ℝ) * u (j + 1))]
    push_cast; simp only [sub_self, zero_mul, add_zero]
    have e : ∑ j ∈ range N, ((N : ℝ) + 1 - (j + 1)) * u (j + 1) =
        (∑ j ∈ range N, ((N : ℝ) - (j + 1)) * u (j + 1)) + ∑ j ∈ range N, u (j + 1) := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
    rw [e]; ring

private def H (y : ℕ → ℝ) (N : ℕ) (t : ℝ) := pairSum (fun k ↦ y k * wave k t) N / (N * π)
private lemma H_cont (y : ℕ → ℝ) (N : ℕ) : Continuous (H y N) := by unfold H pairSum wave; fun_prop
private lemma H_nonneg {y : ℕ → ℝ} {N : ℕ} (psd : (T y N).PosSemidef) (t : ℝ) : 0 ≤ H y N t := by
  apply div_nonneg _ (by positivity)
  rw [pairSum, ← Fin.sum_univ_eq_sum_range]; simp_rw [← Fin.sum_univ_eq_sum_range]
  have c := psd.dotProduct_mulVec_nonneg (fun i ↦ cos (i * t)); rw [quad] at c
  have s := psd.dotProduct_mulVec_nonneg (fun i ↦ sin (i * t)); rw [quad] at s
  apply le_trans (add_nonneg c s) (le_of_eq ?_); rw [← sum_add_distrib]
  apply sum_congr rfl; intro i _; rw [← sum_add_distrib]; apply sum_congr rfl; intro j _
  rw [wave_lag]; ring

private lemma integral_cos_freq (k : ℕ) :
    (∫ t in (0 : ℝ)..π, wave k t) = if k = 0 then π else 0 := by
  split_ifs with e
  · simp [wave, e]
  · have kp : (k : ℝ) ≠ 0 := by exact_mod_cast e
    have d (t : ℝ) : HasDerivAt (fun x : ℝ ↦ sin (k * x) / k) (wave k t) t := by
      convert (((hasDerivAt_id' t).const_mul (k : ℝ)).sin.div_const (k : ℝ)) using 1
      simp [wave, kp]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ d t)
      ((test k).continuous.intervalIntegrable ..)]
    simp [sin_nat_mul_pi]
private lemma ortho (k l : ℕ) : (∫ t in (0 : ℝ)..π, wave k t * wave l t) =
    if k = l then (if k = 0 then π else π / 2) else 0 := by
  have ident (t : ℝ) : wave k t * wave l t = (wave (k + l) t + wave (lag k l) t) / 2 := by
    rw [wave_lag]; simp [wave, Nat.cast_add, add_mul, cos_add]
  simp_rw [ident]; rw [intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add (f := wave (k + l)) (g := wave (lag k l))
    ((test (k + l)).continuous.intervalIntegrable ..)
    ((test (lag k l)).continuous.intervalIntegrable ..)]
  simp_rw [integral_cos_freq]; dsimp only [lag]; split_ifs <;> first | omega | ring

private lemma H_moment (y : ℕ → ℝ) {N : ℕ} (hp : 0 < N) (k : ℕ) (hk : k < N) :
    (∫ t in (0 : ℝ)..π, H y N t * wave k t) = (1 - k / (N : ℝ)) * y k := by
  have nz : (N : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have factor (t) : H y N t * wave k t = ((N * y 0) * (wave 0 t * wave k t) + 2*
      ∑ j ∈ range N,
        (((N : ℝ) - (j + 1)) * y (j + 1)) * (wave (j + 1) t * wave k t)) / (N * π) := by
    dsimp only [H]; rw [pair_count, div_mul_eq_mul_div]
    apply congrArg (· / ((N : ℝ) * π)); rw [add_mul, mul_assoc 2, sum_mul]; congr 1
    · ring
    · congr 1; apply sum_congr rfl; intro j _; ring
  simp_rw [factor]
  have cwave (l) : Continuous (fun t ↦ wave l t * wave k t) :=
    (test l).continuous.mul (test k).continuous
  let A (t : ℝ) := (N * y 0) * (wave 0 t * wave k t)
  let B (t : ℝ) := 2*∑ j ∈ range N, (((N : ℝ) - (j + 1)) * y (j + 1)) * (wave (j + 1) t * wave k t)
  have ca : Continuous A := continuous_const.mul (cwave 0)
  have cb : Continuous B := continuous_const.mul
    (continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (cwave (j + 1))))
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (f := A) (g := B)
    (ca.intervalIntegrable ..) (cb.intervalIntegrable ..)]
  dsimp only [A, B]; rw [
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum]
  swap
  · intro i _; exact (continuous_const.mul (cwave (i + 1))).intervalIntegrable ..
  simp_rw [intervalIntegral.integral_const_mul, ortho]
  cases k with
  | zero => simp; field_simp
  | succ k => simp [mul_ite, mem_range.mpr (by omega : k < N)]; field_simp

private abbrev K := Icc (0 : ℝ) π

private lemma exists_approx (y : ℕ → ℝ) (n : ℕ) (psd : (T y (n + 1)).PosSemidef) :
    ∃ μ : FiniteMeasure ℝ, μ.mass ≤ (y 0).toNNReal ∧ μ Kᶜ = 0 ∧
      ∀ k ≤ n, (∫ t, wave k t ∂(μ : Measure ℝ)) = (1 - k / ((n : ℝ) + 1)) * y k := by
  let N := n + 1
  let g := H y N
  let base := volume.restrict K
  let ρ (t : ℝ) := ENNReal.ofReal (g t)
  let ν := base.withDensity ρ
  have gn (t) : 0 ≤ g t := H_nonneg psd t
  have gc : Continuous g := H_cont ..
  have gm : Measurable ρ := ENNReal.measurable_ofReal.comp gc.measurable
  have gi : Integrable g base := gc.continuousOn.integrableOn_compact isCompact_Icc
  have m0 : ∫ t, g t ∂base = y 0 := by
    have e := H_moment y (N := N) (Nat.succ_pos n) 0 (Nat.succ_pos n)
    rw [intervalIntegral.integral_of_le pi_pos.le, ← integral_Icc_eq_integral_Ioc] at e
    simpa [g, base, K, wave] using e
  have mass : ν univ = ENNReal.ofReal (y 0) := by
    rw [show ν univ = ∫⁻ t, ρ t ∂base by simp [ν, withDensity_apply, MeasurableSet.univ],
      ← m0, ofReal_integral_eq_lintegral_ofReal gi (Eventually.of_forall gn)]
  let μ : FiniteMeasure ℝ := ⟨ν,⟨mass.trans_lt ENNReal.ofReal_lt_top⟩⟩
  have support : base Kᶜ = 0 := by simp [base, Measure.restrict_apply, measurableSet_Icc.compl]
  refine ⟨μ, ?_, ?_, ?_⟩
  · change (ν univ).toNNReal ≤ _; rw [mass]; exact le_rfl
  · change (base.withDensity ρ Kᶜ).toNNReal = 0
    rw [(withDensity_absolutelyContinuous base ρ) support]; rfl
  · intro k hk
    have m := H_moment y (N := N) (Nat.succ_pos n) k (by omega)
    rw [intervalIntegral.integral_of_le pi_pos.le, ← integral_Icc_eq_integral_Ioc] at m
    change (∫ t, wave k t ∂base.withDensity ρ) = _
    rw [integral_withDensity_eq_integral_toReal_smul gm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa only [ρ, ENNReal.toReal_ofReal (gn _), smul_eq_mul, g, base, K, N, Nat.cast_add,
      Nat.cast_one] using m

/-- **The cosine moment problem for positive semidefinite Toeplitz matrices.** A real sequence
$(y_k)_{k\ge0}$ is represented by a finite nonnegative Borel measure on $[0,\pi]$, with
$y_k=\int\cos(k\theta)\,d\mu(\theta)$ for every $k$, if and only if for every $d\ge0$ the
matrix $(y_{|i-j|})_{0\le i,j\le d}$ is positive semidefinite. The measure may have mass
zero; no normalization of $y_0$ is imposed.

Source: S. Foucart and J. B. Lasserre, *Computation of Chebyshev Polynomials for Union of
Intervals*, Comput. Methods Funct. Theory 19 (2019), no. 4, 625–641,
[DOI](https://doi.org/10.1007/s40315-019-00285-w), read in
[arXiv:1903.04335v1](https://arxiv.org/pdf/1903.04335v1), Proposition 3, (28)–(30), p. 7.
They refer to [6], §3, for a related approach (as attributed there, not read separately). -/
theorem toeplitz_posSemidef_iff_cosine_moments (y : ℕ → ℝ) :
    (∀ d : ℕ, Matrix.PosSemidef (n := Fin (d + 1))
      (fun i j ↦ y ((i.val - j.val) + (j.val - i.val)))) ↔ ∃ μ : FiniteMeasure ℝ,
      μ (Icc (0 : ℝ) π)ᶜ = 0 ∧ ∀ k : ℕ, (∫ θ, cos (k * θ) ∂(μ : Measure ℝ)) = y k := by
  constructor
  · intro psd
    choose μ bounded support moments using fun n ↦ exists_approx y n (psd n)
    let A := {ν : FiniteMeasure ℝ | ν.mass ≤ (y 0).toNNReal ∧ ν Kᶜ = 0}
    have compact : IsCompact A := isCompact_setOfPred_finiteMeasure_le_of_isCompact _ isCompact_Icc
    obtain ⟨ν, hν, pt⟩ := compact.exists_mapClusterPt (f := atTop) (u := μ)
      (le_principal_iff.mpr (show ∀ᶠ d : ℕ in atTop, μ d ∈ A from
        Eventually.of_forall fun d ↦ ⟨bounded d, support d⟩))
    refine ⟨ν, hν.2, fun k ↦ ?_⟩
    let I (ν : FiniteMeasure ℝ) := ∫ t, wave k t ∂(ν : Measure ℝ)
    have continuousI : Continuous I :=
      FiniteMeasure.continuous_integral_boundedContinuousFunction (test k)
    have lim : Tendsto (I ∘ μ) atTop (𝓝 (y k)) := by
      have den := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) k).comp (tendsto_add_atTop_nat 1)
      have target : Tendsto (fun d : ℕ ↦ (1 - (k : ℝ) / ((d : ℝ) + 1)) * y k) atTop (𝓝 (y k)) := by
        simpa [Function.comp_def] using (tendsto_const_nhds.sub den (a := (1 : ℝ))).mul_const (y k)
      apply target.congr'; filter_upwards [eventually_ge_atTop k] with d hd
      exact (moments d k hd).symm
    have along : Tendsto I (Filter.map μ atTop) (𝓝 (y k)) := (tendsto_map'_iff).mpr lim
    let F := 𝓝 ν ⊓ Filter.map μ atTop
    let _ : F.NeBot := pt
    exact tendsto_nhds_unique
      (continuousI.continuousAt.tendsto.mono_left (show F ≤ 𝓝 ν from inf_le_left))
      (along.mono_left (show F ≤ Filter.map μ atTop from inf_le_right))
  · rintro ⟨μ, _, mom⟩ d; exact from_measure y μ mom (d + 1)

end Real.CosineMoments
