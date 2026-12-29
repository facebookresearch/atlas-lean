/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CLRRegressionBias
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paired covariance of fixed-design CLR regression estimates

Centering the combined errors within each sample induces dependence between taxa even when the
raw errors are uncorrelated. We derive both entries in the covariance display following (5) of
LinDA. The error law represents conditioning on the design. Its second-moment hypotheses are
explicit; they do not follow here from any model for the read counts.

Source: H. Zhou, K. He, J. Chen and X. Zhang, *LinDA: linear models for differential abundance
analysis of microbiome compositional data*, Genome Biology 23, 95 (2022), Methods, “OLS
estimation,” equations (4)–(5) and the covariance display immediately following (5).
<https://doi.org/10.1186/s13059-022-02655-5>
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Omics.CLRRegressionCovariance

open Finset Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Omics.Normalization MathlibExt.Probability.Statistics.LinearModel
open Domains.Biology.Omics.CLRRegression Domains.Biology.Omics.CLRRegressionBias
open scoped BigOperators

variable {T S K Ω : Type*} [Fintype T] [DecidableEq T] [DecidableEq S]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [DecidableEq T] [DecidableEq S] [IsProbabilityMeasure μ] in
private theorem memLp_meanError (η : Ω → S → T → ℝ)
    (hL2 : ∀ s a, MemLp (fun ω ↦ η ω s a) 2 μ) (s : S) :
    MemLp (fun ω ↦ 𝔼 a, η ω s a) 2 μ := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact (memLp_finsetSum _ (fun a _ ↦ hL2 s a)).const_mul _

/-- Let `η` be the square-integrable combined model and observation errors indexed by sample
and taxon. Under a fixed-design probability law, assume distinct sample–taxon coordinates have
zero covariance and the variance `v a` of taxon `a` is the same at every sample. Write `m` for
the number of taxa. Subtract the arithmetic mean over taxa at each sample. The covariance of
the resulting errors at samples `s` and `t` vanishes for `s ≠ t`; at the same sample, the
covariance for taxa `i` and `j` is

$$
\mathbf 1_{i=j}v_i - (v_i+v_j)/m + \sum_a v_a/m^2.
$$

Source: Zhou et al., *LinDA* (2022), Methods, Eq. (4) and the unnumbered covariance display
following Eq. (5). This is the centered-error covariance calculation underlying that display. -/
theorem covariance_centeredError (η : Ω → S → T → ℝ) (v : T → ℝ)
    (hL2 : ∀ s a, MemLp (fun ω ↦ η ω s a) 2 μ)
    (hcov : ∀ s t a b, cov[fun ω ↦ η ω s a, fun ω ↦ η ω t b; μ] =
      if s = t ∧ a = b then v a else 0) (s t : S) (i j : T) :
    let m := (Fintype.card T : ℝ)
    cov[fun ω ↦ η ω s i - (𝔼 a, η ω s a), fun ω ↦ η ω t j - (𝔼 a, η ω t a); μ] =
      if s = t then (if i = j then v i else 0) - (v i + v j) / m + (∑ a, v a) / m ^ 2 else 0 := by
  intro m
  have hOneSum (a : T) : cov[fun ω ↦ η ω s a, fun ω ↦ ∑ b, η ω t b; μ] =
      if s = t then v a else 0 := by
    rw [covariance_fun_sum_right (X := fun b ω ↦ η ω t b) (hL2 t) (hL2 s a)]
    by_cases hst : s = t <;> simp [hcov, hst, Finset.sum_ite_eq]
  have hSumOne (b : T) : cov[fun ω ↦ ∑ a, η ω s a, fun ω ↦ η ω t b; μ] =
      if s = t then v b else 0 := by
    rw [covariance_fun_sum_left (X := fun a ω ↦ η ω s a) (hL2 s) (hL2 t b)]
    by_cases hst : s = t <;> simp [hcov, hst, Finset.sum_ite_eq']
  have hSumSum : cov[fun ω ↦ ∑ a, η ω s a, fun ω ↦ ∑ b, η ω t b; μ] =
      if s = t then ∑ a, v a else 0 := by
    rw [covariance_fun_sum_fun_sum (X := fun a ω ↦ η ω s a) (Y := fun b ω ↦ η ω t b)
      (hL2 s) (hL2 t)]
    by_cases hst : s = t <;> simp [hcov, hst, Finset.sum_ite_eq]
  rw [covariance_fun_sub_fun_sub (hL2 s i) (memLp_meanError η hL2 s)
      (hL2 t j) (memLp_meanError η hL2 t)]
  simp only [Fintype.expect_eq_sum_div_card, covariance_fun_div_left, covariance_fun_div_right,
    hcov, hOneSum, hSumOne, hSumSum]
  by_cases hst : s = t <;> simp only [hst, true_and, false_and, ↓reduceIte, zero_div] <;> ring

omit [IsProbabilityMeasure μ] in
private theorem covariance_congr_ae {A A' B B' : Ω → ℝ}
    (hA : A =ᵐ[μ] A') (hB : B =ᵐ[μ] B') : cov[A, B; μ] = cov[A', B'; μ] := by
  unfold covariance
  rw [integral_congr_ae hA, integral_congr_ae hB]
  apply integral_congr_ae
  filter_upwards [hA, hB] with ω ha hb
  rw [ha, hb]

variable [Fintype S] [Nonempty S] [Fintype K] [DecidableEq K]

private theorem sum_sq_olsMatrix (Z : Matrix S K ℝ) (hZ : IsUnit (Zᵀ * Z)) (k : K) :
    let n := (Fintype.card S : ℝ)
    ∑ s, olsMatrix Z k s ^ 2 = (n⁻¹ • (Zᵀ * Z))⁻¹ k k / n := by
  intro n
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv : (n⁻¹ • (Zᵀ * Z))⁻¹ = n • (Zᵀ * Z)⁻¹ := by
    simpa [Units.smul_def] using Matrix.inv_smul' (Zᵀ * Z) (Units.mk0 n⁻¹ (inv_ne_zero hn))
      ((Matrix.isUnit_iff_isUnit_det _).mp hZ)
  have hrow := congrArg (fun A : Matrix K K ℝ ↦ A k k) (olsMatrix_mul_transpose hZ)
  change (olsMatrix Z * (olsMatrix Z)ᵀ) k k = (Zᵀ * Z)⁻¹ k k at hrow
  rw [hinv, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hn]
  simpa only [Matrix.mul_apply, transpose_apply, pow_two] using hrow

/-- Fix a finite real design `Z` with invertible Gram matrix and a nonempty set of samples.
Assume that almost surely every sample satisfies `FitsAbundances` with its design row, positive
absolute and observed abundances, and combined error `η = δ + e`. Assume all raw errors are
square-integrable under the fixed-design probability law, distinct sample–taxon coordinates
are uncorrelated, and each taxon's raw error variance `v` is common across samples.

Let `m` and `n` be the number of taxa and samples. For a column `k` (the exposure column in
LinDA), write `ρ` for the `(k,k)` entry of the inverse of `(1/n) Zᵀ Z`. Fit the observed CLR
response for each taxon on the same design. For distinct taxa `i` and `j`, the covariance of
their fitted coefficients at `k` is `(ρ/n) / m * (-(v i + v j) + (∑ a, v a) / m)`.
The variance for taxon `i` is `(ρ/n) / m * ((m - 2) * v i + (∑ a, v a) / m)`.
No mean-zero or Gaussian assumption is needed.

Source: Zhou et al., *LinDA* (2022), Methods, “OLS estimation,” Eq. (5), the unnumbered
conditional variance and covariance display after it, and the definition of `ρ` that follows. -/
theorem clrCoefficient_covariance_and_variance {Z : Matrix S K ℝ}
    {X Y : Ω → S → PosComposition T} {θ : T → K → ℝ} {δ e : Ω → S → T → ℝ}
    (hZ : IsUnit (Zᵀ * Z))
    (h : ∀ᵐ ω ∂μ, ∀ s, FitsAbundances (X ω s) (Y ω s) (Z s) θ (δ ω s) (e ω s))
    (v : T → ℝ) (hL2 : ∀ s a, MemLp (fun ω ↦ δ ω s a + e ω s a) 2 μ)
    (hcov : ∀ s t a b, cov[fun ω ↦ δ ω s a + e ω s a, fun ω ↦ δ ω t b + e ω t b; μ] =
      if s = t ∧ a = b then v a else 0) (i j : T) (k : K) :
    let m := (Fintype.card T : ℝ)
    let n := (Fintype.card S : ℝ)
    let ρ := (n⁻¹ • (Zᵀ * Z))⁻¹ k k
    let a := fun a ω ↦ olsEstimator Z (fun s ↦ clr (Y ω s) a) k
    (i ≠ j → cov[a i, a j; μ] = (ρ / n) / m * (-(v i + v j) + (∑ a, v a) / m)) ∧
      Var[a i; μ] = (ρ / n) / m * ((m - 2) * v i + (∑ a, v a) / m) := by
  intro m n ρ a
  let η : Ω → S → T → ℝ := fun ω s l ↦ δ ω s l + e ω s l
  let r : Ω → S → T → ℝ := fun ω s l ↦ η ω s l - (𝔼 q, η ω s q)
  let b : T → K → ℝ := fun l q ↦ θ l q - (𝔼 u, θ u q)
  let w : S → ℝ := olsMatrix Z k
  let p : T → Ω → ℝ := fun l ω ↦ ∑ s, w s * r ω s l
  have hFit (l : T) : a l =ᵐ[μ] (fun ω ↦ b l k + p l ω) := by
    filter_upwards [h] with ω hw
    have hr : (fun s ↦ clr (Y ω s) l) = Z *ᵥ b l + (fun s ↦ r ω s l) := by
      funext s
      exact clr_eq_centered_regression _ _ _ _ _ _ (hw s).2 (hw s).1 l
    change olsEstimator Z (fun s ↦ clr (Y ω s) l) k = b l k + p l ω
    rw [hr, olsEstimator_add hZ]
    rfl
  have hTerm (l : T) (s : S) : MemLp (fun ω ↦ w s * r ω s l) 2 μ :=
    ((hL2 s l).sub (memLp_meanError η hL2 s)).const_mul _
  have hPL2 (l : T) : MemLp (p l) 2 μ := memLp_finsetSum _ fun s _ ↦ hTerm l s
  let C : T → T → ℝ := fun l q ↦
    (if l = q then v l else 0) - (v l + v q) / m + (∑ u, v u) / m ^ 2
  have hR (s t : S) (l q : T) : cov[fun ω ↦ r ω s l, fun ω ↦ r ω t q; μ] =
      if s = t then C l q else 0 := covariance_centeredError η v hL2 hcov s t l q
  have hProjected (l q : T) : cov[a l, a q; μ] = (ρ / n) * C l q := by
    rw [covariance_congr_ae (hFit l) (hFit q),
      covariance_const_add_left ((hPL2 l).integrable (by norm_num)),
      covariance_const_add_right ((hPL2 q).integrable (by norm_num))]
    change cov[fun ω ↦ ∑ s, w s * r ω s l, fun ω ↦ ∑ t, w t * r ω t q; μ] = _
    rw [covariance_fun_sum_fun_sum (X := fun s ω ↦ w s * r ω s l)
      (Y := fun t ω ↦ w t * r ω t q) (hTerm l) (hTerm q)]
    have hrow : ∑ s, w s ^ 2 = ρ / n := sum_sq_olsMatrix Z hZ k
    rw [← hrow, Finset.sum_mul]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hR, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, pow_two]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hFitL2 : MemLp (fun ω ↦ b i k + p i ω) 2 μ := (memLp_const _).add (hPL2 i)
  have hSelf : cov[a i, a i; μ] = Var[a i; μ] := by
    rw [covariance_congr_ae (hFit i) (hFit i), variance_congr (hFit i)]
    exact covariance_self hFitL2.aemeasurable
  have : Nonempty T := ⟨i⟩
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro hij
    have hc : C i j = (-(v i + v j) + (∑ u, v u) / m) / m := by
      simp only [C, ite_eq_right hij]
      field_simp [hm]
      ring
    rw [hProjected, hc]
    ring
  · have hc : C i i = ((m - 2) * v i + (∑ u, v u) / m) / m := by
      simp only [C, ↓reduceIte]
      field_simp [hm]
      ring
    rw [← hSelf, hProjected, hc]
    ring

end Domains.Biology.Omics.CLRRegressionCovariance
