/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Terminal
public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Partitions
import MathlibExt.Probability.Distributions.GammaLIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The gamma integral for the sample weights

Assume `IsGeneralizedLogistic Λ ρ T`. Let `M` be measurable and equal to `martingaleLimit ρ`
almost surely under the intrinsic step law. For positive sample size and scale, the
terminal weight is the integral of the mean density over the positive half-line.
When the last population is prefix-free, this density at a positive argument factors
using the partition score and derivatives of the Laplace transform.
-/

public section

open MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching.Splitting

variable {m r : ℕ} {c v : ℝ}

/-- The gamma integral for normalizing a product of `m > 0` weights with positive total `s`,
obtained from `lintegral_rpow_mul_exp_neg_mul_Ioi` at integer shape `m`. -/
lemma gamma_power (hm : 0 < m) {s : ℝ} (hs : 0 < s) :
    (∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (v ^ (m - 1) * Real.exp (-(s * v)))) =
      ENNReal.ofReal (((m - 1).factorial : ℝ) / s ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have he := lintegral_rpow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < k + 1 by positivity) hs
  rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast] at he
  rw [← lintegral_indicator measurableSet_Ioi]
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro v
  by_cases hv : 0 < v <;> simp [Set.indicator, hv, Nat.cast_succ, Real.rpow_natCast]

private noncomputable def density (m : ℕ) (c v : ℝ) :=
  ENNReal.ofReal (c ^ m * (v ^ (m - 1) / (m - 1).factorial))

private noncomputable def tilted (k : ℕ) (u w : ℝ) := w ^ k * Real.exp (-u * w)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def kernel (x : Fin m → ι) (u : ℝ) (w : ι → ℝ) : ℝ :=
  ∏ a, tilted (univ.filter (fun i ↦ x i = a)).card u (w a)

private lemma kernel_eq (x : Fin m → ι) (w : ι → ℝ) (c v : ℝ) :
    kernel x (c * v) w = (∏ i, w (x i)) * Real.exp (-(c * (∑ a, w a) * v)) := by
  unfold kernel tilted
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  have he : ∏ a, w a ^ (univ.filter (fun i ↦ x i = a)).card = ∏ i, w (x i) := by
    rw [← prod_fiberwise univ x (fun i ↦ w (x i))]
    refine prod_congr rfl fun a _ ↦ ?_
    rw [← prod_const]
    exact prod_congr rfl fun i hi ↦ congrArg w (mem_filter.mp hi).2.symm
  rw [he, neg_mul, mul_right_comm c v]

private lemma gamma_sample (hm : 0 < m) (hc : 0 < c) (x : Fin m → ι)
    {w : ι → ℝ} (hw : ∀ a, 0 < w a) :
    ENNReal.ofReal (∏ i, w (x i) / ∑ a, w a) =
      ∫⁻ v in Set.Ioi (0 : ℝ), density m c v * ENNReal.ofReal (kernel x (c * v) w) := by
  have : Nonempty ι := ⟨x ⟨0, hm⟩⟩
  have hs := sum_pos (s := univ) (fun a _ ↦ hw a) univ_nonempty
  let K := c ^ m * (∏ i, w (x i)) / (m - 1).factorial
  have hp := prod_nonneg (s := univ) (fun i _ ↦ (hw (x i)).le)
  have hk : 0 ≤ K := by unfold K; positivity
  have he : (∏ i, w (x i) / ∑ a, w a) = K * ((m - 1).factorial / (c * ∑ a, w a) ^ m) := by
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow]
    unfold K
    field_simp
  rw [he, ENNReal.ofReal_mul hk, ← gamma_power hm (mul_pos hc hs),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : 0 < v := hv
  rw [density, kernel_eq, ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (by positivity)]
  unfold K
  congr 1
  ring

local notation "Pop" => Finset (List ℕ)
local notation "Part" m => Finpartition (Finset.univ : Finset (Fin m))
variable (X : Fin (r + 1) → Pop) (γ : Fin (r + 1) → Part m)
local notation "A" => X (Fin.last r)

open Classical in
private noncomputable def mixture (c v : ℝ) (w : A → ℝ) :=
  density m c v * ∑ x : Fin m → A, if treeEvent X γ (fun i ↦ (x i).val) then
    ENNReal.ofReal (kernel x (c * v) w) else 0

private lemma mixture_mass (hm : 0 < m) (hc : 0 < c) {w : A → ℝ} (hw : ∀ a, 0 < w a) :
    normalizedWeight X γ w = ∫⁻ v in Set.Ioi (0 : ℝ), mixture X γ c v w := by
  classical
  unfold normalizedWeight treeWeight mixture
  rw [ENNReal.ofReal_sum_of_nonneg]
  · simp_rw [mul_sum]
    rw [lintegral_finsetSum]
    · refine sum_congr rfl fun x _ ↦ ?_
      by_cases he : treeEvent X γ (fun i ↦ (x i).val)
      · simpa only [he, ↓reduceIte] using gamma_sample hm hc x hw
      · simp [he]
    · intro x _
      by_cases he : treeEvent X γ (fun i ↦ (x i).val) <;>
        simp only [he, ↓reduceIte, density, kernel, tilted] <;> fun_prop
  · intro x _
    split
    · exact prod_nonneg fun _ _ ↦ div_nonneg (hw _).le (sum_nonneg fun _ _ ↦ (hw _).le)
    · exact le_rfl


variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
variable (h : IsGeneralizedLogistic Λ ρ T) {M : Steps → ℝ}
local notation "L" => (fun _ : ℕ ↦ ρ)
local notation "P" => stepLaw L

private lemma measurable_mixture (c : ℝ) (hM : Measurable M) :
    Measurable (fun p : ℝ × (A → Steps) ↦ mixture X γ c p.1 (fun a ↦ M (p.2 a))) := by
  classical
  unfold mixture
  refine Measurable.mul (by unfold density; fun_prop) (measurable_fun_sum _ fun x _ ↦ ?_)
  by_cases he : treeEvent X γ (fun i ↦ (x i).val) <;>
    simp only [he, ↓reduceIte, kernel, tilted] <;> fun_prop

/-- Expected density at a fixed argument of the gamma integral for the terminal weights.
The scaling factor `c` multiplies each of the independent family masses. -/
noncomputable def meanDensity (ρ : ℕ → ℝ≥0) (M : Steps → ℝ)
    (X : Fin (r + 1) → Pop) (γ : Fin (r + 1) → Part m) (c v : ℝ) :=
  ∫⁻ ω, mixture X γ c v (fun a ↦ M (ω a))
    ∂Measure.pi (fun _ : X (Fin.last r) ↦ stepLaw (fun _ ↦ ρ))

/-- For measurable `M` and any scale `c`, the mean density is measurable in its argument. -/
lemma measurable_meanDensity (hM : Measurable M) (c : ℝ) :
    Measurable (meanDensity ρ M X γ c) :=
  (measurable_mixture X γ c hM).lintegral_prod_right'

include h

/-- Assume `IsGeneralizedLogistic Λ ρ T` and a measurable `M` equal to `martingaleLimit ρ`
almost surely under the intrinsic step law. For `m > 0` and `c > 0`, the terminal weight
is the integral of the mean density over positive arguments. -/
theorem terminalWeight_eq (hM : Measurable M) (he : M =ᵐ[P] martingaleLimit ρ)
    (hm : 0 < m) (hc : 0 < c) :
    terminalWeight ρ M X γ = ∫⁻ v in Set.Ioi (0 : ℝ), meanDensity ρ M X γ c v := by
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := Measure.pi (fun _ : A ↦ P))
    (f := fun v ω ↦ mixture X γ c v (fun a ↦ M (ω a)))
    (measurable_mixture X γ c hM).aemeasurable
  refine Eq.trans ?_ hswap.symm
  exact lintegral_congr_ae ((ae_copies (ι := A) h he).mono fun ω hw ↦
    mixture_mass X γ hm hc (fun a ↦ (hw a).1))

/-- Under `IsGeneralizedLogistic Λ ρ T`, the order-`k` derivative of the limit Laplace
transform at `v > 0`, multiplied by `(-1)^k`, is nonnegative. -/
lemma tilted_nonneg (hv : 0 < v) (k : ℕ) :
    0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k (laplaceLimit ρ) v := by
  rw [(laplace_deriv h hv k).2]
  exact integral_nonneg_of_ae (h.ae_tendsto_martingaleLimit.mono fun _ hw ↦
    mul_nonneg (pow_nonneg hw.1.le _) (Real.exp_pos _).le)

private lemma mean_kernel (he : M =ᵐ[P] martingaleLimit ρ) (hv : 0 < v) (x : Fin m → ι) :
    (∫⁻ ω, ENNReal.ofReal (kernel x v (fun a ↦ M (ω a))) ∂Measure.pi (fun _ : ι ↦ P)) =
      ∏ a, ENNReal.ofReal ((-1 : ℝ) ^ (univ.filter (fun i ↦ x i = a)).card *
        iteratedDeriv (univ.filter (fun i ↦ x i = a)).card (laplaceLimit ρ) v) := by
  let k := fun a ↦ (univ.filter (fun i ↦ x i = a)).card
  let f := fun a ω ↦ tilted (k a) v (M ω)
  have hf (a) : Integrable (f a) P ∧
      ∫ ω, f a ω ∂P = (-1 : ℝ) ^ k a * iteratedDeriv (k a) (laplaceLimit ρ) v := by
    have ha : f a =ᵐ[P] fun ω ↦ tilted (k a) v (martingaleLimit ρ ω) :=
      he.mono fun ω hw ↦ congrArg (tilted (k a) v) hw
    exact ⟨(laplace_deriv h hv (k a)).1.congr ha.symm,
      (integral_congr_ae ha).trans (laplace_deriv h hv (k a)).2.symm⟩
  have hi := Integrable.fintype_prod (μ := fun _ : ι ↦ P) (f := f) (fun a ↦ (hf a).1)
  have hp : 0 ≤ᵐ[Measure.pi (fun _ : ι ↦ P)] fun ω ↦ ∏ a, f a (ω a) :=
    (ae_copies (ι := ι) h he).mono fun ω hw ↦ prod_nonneg fun a _ ↦
      mul_nonneg (pow_nonneg (hw a).1.le _) (Real.exp_pos _).le
  refine Eq.trans (ofReal_integral_eq_lintegral_ofReal hi hp).symm ?_
  rw [integral_fintype_prod_eq_prod f]
  simp_rw [(hf _).2]
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ tilted_nonneg h hv _)

/-- Assume `IsGeneralizedLogistic Λ ρ T` and a measurable `M` equal to `martingaleLimit ρ`
almost surely under the intrinsic step law. For a prefix-free last population, `c > 0`,
and `v > 0`, the mean density factors into a scalar, the score, and one signed Laplace
derivative per final block, with the transform evaluated at `c * v`. -/
theorem meanDensity_eq (he : M =ᵐ[P] martingaleLimit ρ) (hM : Measurable M)
    (ha : IsAntichain (@List.IsPrefix ℕ) ↑(A)) (hc : 0 < c) (hv : 0 < v) :
    meanDensity ρ M X γ c v = ENNReal.ofReal (c ^ m * (v ^ (m - 1) / (m - 1).factorial)) *
      (score A X γ (ENNReal.ofReal (laplaceLimit ρ (c * v))) *
        ∏ b ∈ (γ (Fin.last r)).parts, ENNReal.ofReal ((-1 : ℝ) ^ b.card *
          iteratedDeriv b.card (laplaceLimit ρ) (c * v))) := by
  classical
  let f := fun b : Finset (Fin m) ↦ ENNReal.ofReal ((-1 : ℝ) ^ b.card *
    iteratedDeriv b.card (laplaceLimit ρ) (c * v))
  have h0 : f ∅ = ENNReal.ofReal (laplaceLimit ρ (c * v)) := by simp [f]
  unfold meanDensity mixture
  rw [lintegral_const_mul' _ _ (show density m c v ≠ ∞ from ENNReal.ofReal_ne_top)]
  refine congrArg (density m c v * ·) ?_
  rw [lintegral_finsetSum, score, sum_mul]
  · refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : treeEvent X γ (fun i ↦ (x i).val)
    · simp only [hx, ↓reduceIte]
      refine (mean_kernel h he (mul_pos hc hv) x).trans ?_
      rw [← h0]
      exact prod_blocks ha (hx (Fin.last r)) f
    · simp [hx]
  · intro x _
    by_cases hx : treeEvent X γ (fun i ↦ (x i).val) <;>
      simp only [hx, ↓reduceIte, kernel, tilted] <;> fun_prop

end ProbabilityTheory.SizeDependentBranching.Splitting
