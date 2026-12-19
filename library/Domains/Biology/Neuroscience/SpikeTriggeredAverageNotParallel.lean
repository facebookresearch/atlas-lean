/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.SpikeTriggeredAverageTendstoSpikeTriggeredAverage
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elliptical symmetry is necessary for consistency of the spike-triggered average

In a linear–nonlinear model a neuron responds to a stimulus `x ∈ ℝⁿ` with mean spike count
`g(k · x)` for a filter `k` and a nonnegative nonlinearity `g`. Paninski (2003) showed that the
spike-triggered average is consistent for the filter direction when the stimulus law is
elliptically symmetric, with `kᵀ Σ k > 0` and nonzero gain `E[g(k · x)(k · x)]`
(`tendsto_spikeTriggeredAverage`, in
`Domains.Biology.Neuroscience.SpikeTriggeredAverageTendstoSpikeTriggeredAverage`, which defines
`spikeTriggeredAverage`, `covMatrix`, `IsSpherical` and `IsElliptical`), and that for `n ≥ 2` this
is also necessary (Theorem 1, necessity; Appendix A.1, Eq. (9)): for every centered stimulus law
with finite second moments and positive definite covariance that is not elliptically symmetric,
some filter and nonnegative nonlinearity make the population spike-triggered average point away
from `Σ k`. This module proves that necessity statement,
`exists_spikeTriggeredAverage_not_parallel`, with the statement and docstring it had as a
`theorem_wanted`, from a more general theorem,
`exists_spikeTriggeredAverage_not_parallel_of_integrable`, which drops the centering (finite second
moments follow from positive definiteness) and takes the nonlinearity to have values in `[0, 1]`.
These are the only public declarations of the module; every other declaration is private.

## The proof (derived here)

The proof was derived here. It argues by contradiction. Suppose the population spike-triggered
average is parallel to `Σ k` for every filter `k` and every nonlinearity `g` with values in
`[0, 1]` that satisfies the integrability conditions. If
`∫ g(k · x) dν = 0` the weighted mean is `0`, which is parallel to `Σ k` as well. So, taking
positive and negative parts, `∫ g(k · x) • x dν = c • Σ k` for some `c` and every measurable `g`
with `|g| ≤ 1`.

For `a`, `b` with `aᵀ Σ b = 0` and `bᵀ Σ b = aᵀ Σ a > 0`, put `k_t = cos t • a + sin t • b`. Then
`k_tᵀ Σ k_t` is constant and the velocity `k_t'` satisfies `k_t'ᵀ Σ k_t = 0`. Differentiating
under the integral sign (the coordinates are integrable), the derivative of
`t ↦ ∫ cos (k_t · x) dν` is `-∫ sin (k_t · x) (k_t' · x) dν = -c k_t'ᵀ Σ k_t = 0`, and likewise for
`sin`. So the cosine and sine transforms of `ν` are constant along such a `Σ`-circle. For `n ≥ 2`
any two vectors of the same `Σ`-norm lie on a common `Σ`-circle (the case of opposite vectors needs
a `Σ`-orthogonal vector of the same `Σ`-norm, which exists in dimension at least `2`), so the
transforms depend on a vector `v` only through `vᵀ Σ v`. With `A Aᵀ = Σ` (the square root of the
positive definite matrix `Σ`), the characteristic function of the law of `A⁻¹ x` is therefore
invariant under every orthogonal matrix, so that law is spherically symmetric, and `ν` is its image
under `A`.

The proof uses only that `n ≥ 2`, that each coordinate `x_i` is integrable and that `covMatrix ν`
is symmetric and positive definite, which is why the general theorem needs neither the centering
nor the finiteness of the second moments of the statement. The nonlinearities it applies the
hypothesis of the contradiction to take values in `[0, 1]`.

Source: L. Paninski, "Convergence properties of three spike-triggered analysis techniques",
Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1 and Appendix A.1.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.SpikeTriggeredAverageWanted

open MeasureTheory Matrix

variable {n : ℕ}

private lemma integrable_smul_pi {ν : Measure (Fin n → ℝ)}
    (hxi : ∀ i, Integrable (fun x : Fin n → ℝ => x i) ν) {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable (fun x => f x • x) ν := by
  rw [integrable_pi_iff]
  intro i
  simpa using (hxi i).bdd_mul hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hM x)

private lemma measurable_dot (v : Fin n → ℝ) : Measurable fun x : Fin n → ℝ => v ⬝ᵥ x := by
  simp only [dotProduct]; fun_prop

/-- The hypothesis of the contradiction, for every bounded nonnegative measurable nonlinearity. -/
private lemma parallel_nonneg {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    (hxi : ∀ i, Integrable (fun x : Fin n → ℝ => x i) ν)
    (hneg : ∀ k : Fin n → ℝ, 0 < k ⬝ᵥ covMatrix ν *ᵥ k → ∀ g : ℝ → ℝ, Measurable g →
      (∀ s, 0 ≤ g s) → (∀ s, g s ≤ 1) →
      Integrable (fun x => g (k ⬝ᵥ x)) ν →
      Integrable (fun x => g (k ⬝ᵥ x) • x) ν → 0 < ∫ x, g (k ⬝ᵥ x) ∂ν →
      ∃ c : ℝ, (∫ x, g (k ⬝ᵥ x) ∂ν)⁻¹ • ∫ x, g (k ⬝ᵥ x) • x ∂ν = c • (covMatrix ν *ᵥ k))
    {k : Fin n → ℝ} (hk : 0 < k ⬝ᵥ covMatrix ν *ᵥ k) {g : ℝ → ℝ} (hg : Measurable g)
    (hg0 : ∀ s, 0 ≤ g s) (hM : ∀ s, |g s| ≤ 1) :
    ∃ c : ℝ, ∫ x, g (k ⬝ᵥ x) • x ∂ν = c • (covMatrix ν *ᵥ k) := by
  have hmk := measurable_dot k
  have hgk : Measurable fun x : Fin n → ℝ => g (k ⬝ᵥ x) := hg.comp hmk
  have hint1 : Integrable (fun x => g (k ⬝ᵥ x)) ν :=
    Integrable.of_bound hgk.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hM _)
  have hint2 : Integrable (fun x => g (k ⬝ᵥ x) • x) ν :=
    integrable_smul_pi hxi hgk (fun x => hM _)
  by_cases h0 : ∫ x, g (k ⬝ᵥ x) ∂ν = 0
  · refine ⟨0, ?_⟩
    have hae : (fun x => g (k ⬝ᵥ x)) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => hg0 _) hint1).1 h0
    have : (fun x => g (k ⬝ᵥ x) • x) =ᵐ[ν] 0 := hae.mono fun x hx => by simp [hx]
    rw [integral_congr_ae this]
    simp
  · have hpos : 0 < ∫ x, g (k ⬝ᵥ x) ∂ν :=
      lt_of_le_of_ne (integral_nonneg fun x => hg0 _) (Ne.symm h0)
    obtain ⟨c, hc⟩ := hneg k hk g hg hg0 (fun s => (le_abs_self _).trans (hM s)) hint1 hint2 hpos
    refine ⟨(∫ x, g (k ⬝ᵥ x) ∂ν) * c, ?_⟩
    rw [mul_smul, ← hc, smul_inv_smul₀ h0]

/-- The same for every bounded measurable nonlinearity. -/
private lemma parallel_bounded {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    (hxi : ∀ i, Integrable (fun x : Fin n → ℝ => x i) ν)
    (hneg : ∀ k : Fin n → ℝ, 0 < k ⬝ᵥ covMatrix ν *ᵥ k → ∀ g : ℝ → ℝ, Measurable g →
      (∀ s, 0 ≤ g s) → (∀ s, g s ≤ 1) →
      Integrable (fun x => g (k ⬝ᵥ x)) ν →
      Integrable (fun x => g (k ⬝ᵥ x) • x) ν → 0 < ∫ x, g (k ⬝ᵥ x) ∂ν →
      ∃ c : ℝ, (∫ x, g (k ⬝ᵥ x) ∂ν)⁻¹ • ∫ x, g (k ⬝ᵥ x) • x ∂ν = c • (covMatrix ν *ᵥ k))
    {k : Fin n → ℝ} (hk : 0 < k ⬝ᵥ covMatrix ν *ᵥ k) {g : ℝ → ℝ} (hg : Measurable g)
    (hM : ∀ s, |g s| ≤ 1) :
    ∃ c : ℝ, ∫ x, g (k ⬝ᵥ x) • x ∂ν = c • (covMatrix ν *ᵥ k) := by
  have hmk := measurable_dot k
  obtain ⟨c₁, h₁⟩ := parallel_nonneg hxi hneg hk (g := fun s => max (g s) 0)
    (hg.max measurable_const) (fun s => le_max_right _ _)
    (fun s => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (le_abs_self _) (hM s)) (le_trans (abs_nonneg _) (hM s)))
  obtain ⟨c₂, h₂⟩ := parallel_nonneg hxi hneg hk (g := fun s => max (-g s) 0)
    (hg.neg.max measurable_const) (fun s => le_max_right _ _)
    (fun s => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (neg_le_abs _) (hM s)) (le_trans (abs_nonneg _) (hM s)))
  refine ⟨c₁ - c₂, ?_⟩
  have hi : ∀ h : ℝ → ℝ, Measurable h → (∀ s, |h s| ≤ 1) →
      Integrable (fun x => h (k ⬝ᵥ x) • x) ν := fun h hh hb =>
    integrable_smul_pi hxi (hh.comp hmk) (fun x => hb _)
  have e : (fun x => g (k ⬝ᵥ x) • x) =
      fun x => (max (g (k ⬝ᵥ x)) 0) • x - (max (-g (k ⬝ᵥ x)) 0) • x := by
    funext x
    rw [← sub_smul]
    congr 1
    rcases le_total 0 (g (k ⬝ᵥ x)) with h | h
    · simp [h]
    · simp [h]
  rw [e, integral_sub, h₁, h₂, sub_smul]
  · exact hi _ (hg.max measurable_const) (fun s => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (le_abs_self _) (hM s)) (le_trans (abs_nonneg _) (hM s)))
  · exact hi _ (hg.neg.max measurable_const) (fun s => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (neg_le_abs _) (hM s)) (le_trans (abs_nonneg _) (hM s)))

/-- The dot product with a fixed vector, as a continuous linear map. -/
private noncomputable def dotCLM (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

private lemma dotCLM_apply (v x : Fin n → ℝ) : dotCLM v x = v ⬝ᵥ x := by
  simp [dotCLM, dotProduct]

/-- The vector on the path `t ↦ cos t • a + sin t • b`. -/
private noncomputable abbrev pathPt (a b : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  Real.cos t • a + Real.sin t • b

/-- Its velocity. -/
private noncomputable abbrev pathVel (a b : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  -Real.sin t • a + Real.cos t • b

/-- Differentiation under the integral sign along the path. -/
private lemma hasDerivAt_path_integral {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν]
    (hxi : ∀ i, Integrable (fun x : Fin n → ℝ => x i) ν)
    {φ φ' : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ'c : Continuous φ')
    (hφb : ∀ s, |φ s| ≤ 1) (hφ'b : ∀ s, |φ' s| ≤ 1) (a b : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun t => ∫ x, φ (pathPt a b t ⬝ᵥ x) ∂ν)
      (∫ x, φ' (pathPt a b t ⬝ᵥ x) * (pathVel a b t ⬝ᵥ x) ∂ν) t := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun s => (hφ s).continuousAt
  have hdot : ∀ v : Fin n → ℝ, Integrable (fun x : Fin n → ℝ => v ⬝ᵥ x) ν := fun v => by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun i _ => (hxi i).const_mul (v i)
  have hdm : ∀ v : Fin n → ℝ, Measurable fun x : Fin n → ℝ => v ⬝ᵥ x := measurable_dot
  have hpt : ∀ (t : ℝ) (x : Fin n → ℝ), pathPt a b t ⬝ᵥ x =
      Real.cos t * (a ⬝ᵥ x) + Real.sin t * (b ⬝ᵥ x) := fun t x => by
    simp [pathPt, add_dotProduct, smul_dotProduct]
  have hvel : ∀ (t : ℝ) (x : Fin n → ℝ), pathVel a b t ⬝ᵥ x =
      -Real.sin t * (a ⬝ᵥ x) + Real.cos t * (b ⬝ᵥ x) := fun t x => by
    simp [pathVel, add_dotProduct, smul_dotProduct]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (𝕜 := ℝ)
    (F := fun t x => φ (pathPt a b t ⬝ᵥ x))
    (F' := fun t x => φ' (pathPt a b t ⬝ᵥ x) * (pathVel a b t ⬝ᵥ x))
    (bound := fun x => |a ⬝ᵥ x| + |b ⬝ᵥ x|) (x₀ := t) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => by
      have : Measurable fun x : Fin n → ℝ => φ (pathPt a b t ⬝ᵥ x) := hφc.measurable.comp (hdm _)
      exact this.aestronglyMeasurable)
    (Integrable.of_bound (by
      have : Measurable fun x : Fin n → ℝ => φ (pathPt a b t ⬝ᵥ x) := hφc.measurable.comp (hdm _)
      exact this.aestronglyMeasurable) 1 (ae_of_all _ fun x => by
        simpa [Real.norm_eq_abs] using hφb _))
    (by
      have : Measurable fun x : Fin n → ℝ => φ' (pathPt a b t ⬝ᵥ x) * (pathVel a b t ⬝ᵥ x) :=
        (hφ'c.measurable.comp (hdm _)).mul (hdm _)
      exact this.aestronglyMeasurable)
    (ae_of_all _ fun x u _ => by
      rw [Real.norm_eq_abs, abs_mul, hvel]
      calc |φ' (pathPt a b u ⬝ᵥ x)| * |-Real.sin u * (a ⬝ᵥ x) + Real.cos u * (b ⬝ᵥ x)|
          ≤ 1 * (|a ⬝ᵥ x| + |b ⬝ᵥ x|) := by
            refine mul_le_mul (hφ'b _) ?_ (abs_nonneg _) zero_le_one
            calc |-Real.sin u * (a ⬝ᵥ x) + Real.cos u * (b ⬝ᵥ x)|
                ≤ |-Real.sin u * (a ⬝ᵥ x)| + |Real.cos u * (b ⬝ᵥ x)| := abs_add_le _ _
              _ = |Real.sin u| * |a ⬝ᵥ x| + |Real.cos u| * |b ⬝ᵥ x| := by
                rw [abs_mul, abs_mul, abs_neg]
              _ ≤ 1 * |a ⬝ᵥ x| + 1 * |b ⬝ᵥ x| := by
                gcongr
                · exact Real.abs_sin_le_one u
                · exact Real.abs_cos_le_one u
              _ = |a ⬝ᵥ x| + |b ⬝ᵥ x| := by ring
        _ = |a ⬝ᵥ x| + |b ⬝ᵥ x| := one_mul _)
    (((hdot a).abs).add ((hdot b).abs))
    (ae_of_all _ fun x u _ => by
      have h1 : HasDerivAt (fun u => pathPt a b u ⬝ᵥ x) (pathVel a b u ⬝ᵥ x) u := by
        have e : (fun u => pathPt a b u ⬝ᵥ x) =
            fun u => Real.cos u * (a ⬝ᵥ x) + Real.sin u * (b ⬝ᵥ x) := funext fun u => hpt u x
        rw [e, hvel]
        exact ((Real.hasDerivAt_cos u).mul_const _).add ((Real.hasDerivAt_sin u).mul_const _)
          |>.congr_deriv (by ring)
      exact (hφ (pathPt a b u ⬝ᵥ x)).comp u h1)
  exact key.2

private lemma covMatrix_transpose (ν : Measure (Fin n → ℝ)) : (covMatrix ν)ᵀ = covMatrix ν := by
  ext i j
  simp [covMatrix, mul_comm]

private lemma quad_symm {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (a b : Fin n → ℝ) :
    a ⬝ᵥ S *ᵥ b = b ⬝ᵥ S *ᵥ a := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]

/-- The quadratic form is constant along the path of a `Σ`-orthogonal pair of equal norm. -/
private lemma quad_path {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) {a b : Fin n → ℝ}
    (hbb : b ⬝ᵥ S *ᵥ b = a ⬝ᵥ S *ᵥ a) (hab : a ⬝ᵥ S *ᵥ b = 0) (t : ℝ) :
    pathPt a b t ⬝ᵥ S *ᵥ pathPt a b t = a ⬝ᵥ S *ᵥ a ∧
      pathVel a b t ⬝ᵥ S *ᵥ pathPt a b t = 0 := by
  have hba : b ⬝ᵥ S *ᵥ a = 0 := by rw [quad_symm hS, hab]
  have h1 := Real.sin_sq_add_cos_sq t
  constructor
  · simp only [pathPt, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hab, hba, hbb]
    linear_combination (a ⬝ᵥ S *ᵥ a) * h1
  · simp only [pathPt, pathVel, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hab, hba, hbb, neg_mul]
    ring

/-- Along a `Σ`-circle, the integral of a bounded smooth `φ` with bounded derivative is constant.
-/
private lemma path_integral_const {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    (hxi : ∀ i, Integrable (fun x : Fin n → ℝ => x i) ν)
    (hneg : ∀ k : Fin n → ℝ, 0 < k ⬝ᵥ covMatrix ν *ᵥ k → ∀ g : ℝ → ℝ, Measurable g →
      (∀ s, 0 ≤ g s) → (∀ s, g s ≤ 1) →
      Integrable (fun x => g (k ⬝ᵥ x)) ν →
      Integrable (fun x => g (k ⬝ᵥ x) • x) ν → 0 < ∫ x, g (k ⬝ᵥ x) ∂ν →
      ∃ c : ℝ, (∫ x, g (k ⬝ᵥ x) ∂ν)⁻¹ • ∫ x, g (k ⬝ᵥ x) • x ∂ν = c • (covMatrix ν *ᵥ k))
    {a b : Fin n → ℝ} (hr : 0 < a ⬝ᵥ covMatrix ν *ᵥ a)
    (hbb : b ⬝ᵥ covMatrix ν *ᵥ b = a ⬝ᵥ covMatrix ν *ᵥ a) (hab : a ⬝ᵥ covMatrix ν *ᵥ b = 0)
    {φ φ' : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ'c : Continuous φ')
    (hφb : ∀ s, |φ s| ≤ 1) (hφ'b : ∀ s, |φ' s| ≤ 1) (t : ℝ) :
    ∫ x, φ (pathPt a b t ⬝ᵥ x) ∂ν = ∫ x, φ (a ⬝ᵥ x) ∂ν := by
  have hS := covMatrix_transpose ν
  have hD : ∀ t, HasDerivAt (fun t => ∫ x, φ (pathPt a b t ⬝ᵥ x) ∂ν) 0 t := fun t => by
    have h := hasDerivAt_path_integral hxi hφ hφ'c hφb hφ'b a b t
    convert h using 1
    obtain ⟨hq, hv⟩ := quad_path hS hbb hab t
    have hk : 0 < pathPt a b t ⬝ᵥ covMatrix ν *ᵥ pathPt a b t := by rw [hq]; exact hr
    obtain ⟨c, hc⟩ := parallel_bounded hxi hneg hk (g := φ') hφ'c.measurable hφ'b
    have hint : Integrable (fun x => φ' (pathPt a b t ⬝ᵥ x) • x) ν := by
      refine integrable_smul_pi hxi ?_ (M := 1) (fun x => hφ'b _)
      exact hφ'c.measurable.comp (measurable_dot _)
    have e : ∫ x, φ' (pathPt a b t ⬝ᵥ x) * (pathVel a b t ⬝ᵥ x) ∂ν =
        pathVel a b t ⬝ᵥ ∫ x, φ' (pathPt a b t ⬝ᵥ x) • x ∂ν := by
      have := (dotCLM (pathVel a b t)).integral_comp_comm hint
      simp only [dotCLM_apply, dotProduct_smul, smul_eq_mul] at this
      exact this
    rw [e, hc, dotProduct_smul, hv, smul_zero]
  have hc := is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt)
    (fun t => (hD t).deriv) t 0
  simpa [pathPt] using hc

/-- In dimension `≥ 2`, a nonzero vector has a `S`-orthogonal vector of the same `S`-norm. -/
private lemma exists_orth {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S)
    (hPD : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S *ᵥ v) (hn : 2 ≤ n) {s : Fin n → ℝ} (hs : s ≠ 0) :
    ∃ m : Fin n → ℝ, s ⬝ᵥ S *ᵥ m = 0 ∧ m ⬝ᵥ S *ᵥ m = s ⬝ᵥ S *ᵥ s := by
  set σ : Fin n → ℝ := S *ᵥ s with hσ
  have hσ0 : σ ≠ 0 := fun h => by
    have := hPD s hs
    rw [← hσ, h] at this
    simp at this
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hσ0 (funext h)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨i, hij⟩ := exists_ne j
  set v : Fin n → ℝ := σ j • Pi.single i 1 - σ i • Pi.single j 1 with hv
  have hvi : v i = σ j := by simp [hv, hij]
  have hv0 : v ≠ 0 := fun h => by
    have := congrFun h i
    rw [hvi] at this
    exact hj this
  have hsv : s ⬝ᵥ S *ᵥ v = 0 := by
    rw [quad_symm hS, ← hσ]
    simp [hv, sub_dotProduct, smul_dotProduct, mul_comm]
  have hQ := hPD v hv0
  refine ⟨Real.sqrt ((s ⬝ᵥ S *ᵥ s) / (v ⬝ᵥ S *ᵥ v)) • v, ?_, ?_⟩
  · simp [mulVec_smul, dotProduct_smul, hsv]
  · simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt (div_nonneg (hPD s hs).le hQ.le)]
    field_simp
    rfl

/-- Two vectors of the same `S`-norm differ by a rotation in a `S`-orthogonal plane. -/
private lemma exists_rotation {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S)
    (hPD : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S *ᵥ v) (hn : 2 ≤ n) {s t : Fin n → ℝ}
    (hs : s ≠ 0) (hst : t ⬝ᵥ S *ᵥ t = s ⬝ᵥ S *ᵥ s) :
    ∃ (w : Fin n → ℝ) (α : ℝ), s ⬝ᵥ S *ᵥ w = 0 ∧ w ⬝ᵥ S *ᵥ w = s ⬝ᵥ S *ᵥ s ∧
      t = Real.cos α • s + Real.sin α • w := by
  set r := s ⬝ᵥ S *ᵥ s with hr
  have hr0 : 0 < r := hPD s hs
  set p := s ⬝ᵥ S *ᵥ t with hp
  have hts : t ⬝ᵥ S *ᵥ s = p := by rw [quad_symm hS]
  set w₀ : Fin n → ℝ := t - (p / r) • s with hw₀
  have hQw₀ : w₀ ⬝ᵥ S *ᵥ w₀ = r - p ^ 2 / r := by
    simp only [hw₀, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hts, ← hp, hst, ← hr]
    field_simp
    ring
  have hsw₀ : s ⬝ᵥ S *ᵥ w₀ = 0 := by
    simp only [hw₀, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← hp, ← hr]
    field_simp
    ring
  by_cases h0 : w₀ = 0
  · have ht : t = (p / r) • s := by simpa [hw₀, sub_eq_zero] using h0
    have hc : (p / r) ^ 2 = 1 := by
      have : t ⬝ᵥ S *ᵥ t = (p / r) ^ 2 * r := by
        rw [ht]
        simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hr]
        ring
      rw [hst] at this
      have h1 : (p / r) ^ 2 * r = 1 * r := by linarith
      exact mul_right_cancel₀ hr0.ne' h1
    obtain ⟨m, hm1, hm2⟩ := exists_orth hS hPD hn hs
    rcases mul_eq_zero.1 (show (p / r - 1) * (p / r + 1) = 0 by nlinarith [hc]) with h | h
    · have h' : p / r = 1 := by linarith
      exact ⟨m, 0, hm1, hm2, by simp [ht, h']⟩
    · have h' : p / r = -1 := by linarith
      exact ⟨m, Real.pi, hm1, hm2, by simp [ht, h']⟩
  · have hQpos : 0 < w₀ ⬝ᵥ S *ᵥ w₀ := hPD w₀ h0
    rw [hQw₀] at hQpos
    have hp2 : p ^ 2 < r ^ 2 := by
      have : p ^ 2 / r < r := by linarith
      rw [div_lt_iff₀ hr0] at this
      nlinarith
    have hlt : (p / r) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (pow_pos hr0 2)]
      exact hp2
    have hne2 : r ^ 2 - p ^ 2 ≠ 0 := by linarith
    have hb1 : -1 ≤ p / r := by nlinarith [sq_nonneg (p / r + 1)]
    have hb2 : p / r ≤ 1 := by nlinarith [sq_nonneg (p / r - 1)]
    have hcos : Real.cos (Real.arccos (p / r)) = p / r := Real.cos_arccos hb1 hb2
    have hsin : Real.sin (Real.arccos (p / r)) = Real.sqrt (1 - (p / r) ^ 2) :=
      Real.sin_arccos _
    have hσ : 0 < Real.sqrt (1 - (p / r) ^ 2) := Real.sqrt_pos.2 (by linarith)
    have hσ2 : Real.sqrt (1 - (p / r) ^ 2) ^ 2 = 1 - (p / r) ^ 2 :=
      Real.sq_sqrt (by linarith)
    refine ⟨(Real.sqrt (1 - (p / r) ^ 2))⁻¹ • w₀, Real.arccos (p / r), ?_, ?_, ?_⟩
    · simp [mulVec_smul, dotProduct_smul, hsw₀]
    · simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hQw₀]
      rw [← mul_assoc, ← mul_inv, ← sq, hσ2]
      have hne : (1 - (p / r) ^ 2) ≠ 0 := by linarith
      field_simp
    · rw [hcos, hsin, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, hw₀]
      simp

private lemma posDef_apply {S : Matrix (Fin n) (Fin n) ℝ} (h : S.PosDef) {v : Fin n → ℝ}
    (hv : v ≠ 0) : 0 < v ⬝ᵥ S *ᵥ v := by
  simpa using h.dotProduct_mulVec_pos hv

/-- The integral of a bounded smooth `φ` against `v ⬝ᵥ x` depends on `v` only through its
`Σ`-norm. -/
private lemma integral_quad_invariant {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    (hxi : ∀ i, Integrable (fun x : Fin n → ℝ => x i) ν)
    (hneg : ∀ k : Fin n → ℝ, 0 < k ⬝ᵥ covMatrix ν *ᵥ k → ∀ g : ℝ → ℝ, Measurable g →
      (∀ s, 0 ≤ g s) → (∀ s, g s ≤ 1) →
      Integrable (fun x => g (k ⬝ᵥ x)) ν →
      Integrable (fun x => g (k ⬝ᵥ x) • x) ν → 0 < ∫ x, g (k ⬝ᵥ x) ∂ν →
      ∃ c : ℝ, (∫ x, g (k ⬝ᵥ x) ∂ν)⁻¹ • ∫ x, g (k ⬝ᵥ x) • x ∂ν = c • (covMatrix ν *ᵥ k))
    (hn : 2 ≤ n) (hpd : (covMatrix ν).PosDef) {s t : Fin n → ℝ}
    (hst : t ⬝ᵥ covMatrix ν *ᵥ t = s ⬝ᵥ covMatrix ν *ᵥ s)
    {φ φ' : ℝ → ℝ} (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ'c : Continuous φ')
    (hφb : ∀ u, |φ u| ≤ 1) (hφ'b : ∀ u, |φ' u| ≤ 1) :
    ∫ x, φ (t ⬝ᵥ x) ∂ν = ∫ x, φ (s ⬝ᵥ x) ∂ν := by
  by_cases hs : s = 0
  · have ht : t = 0 := by
      by_contra ht
      have := posDef_apply hpd ht
      rw [hst, hs] at this
      simp at this
    rw [hs, ht]
  · obtain ⟨w, α, hsw, hww, ht⟩ := exists_rotation (covMatrix_transpose ν)
      (fun v hv => posDef_apply hpd hv) hn hs hst
    have := path_integral_const hxi hneg (a := s) (b := w) (posDef_apply hpd hs) hww hsw hφ hφ'c
      hφb hφ'b α
    rw [ht]
    exact this

private lemma exists_factor {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A.det ∧ A * Aᵀ = S := by
  open scoped MatrixOrder in
  have h0 : 0 ≤ S := hS.posSemidef.nonneg
  open scoped MatrixOrder in
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S h0
  open scoped MatrixOrder in
  have hH : (CFC.sqrt S)ᴴ = CFC.sqrt S := (CFC.sqrt_nonneg S).posSemidef.isHermitian
  have hT : (CFC.sqrt S)ᵀ = CFC.sqrt S := by simpa using hH
  refine ⟨CFC.sqrt S, ?_, by rw [hT, hsq]⟩
  have hd : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by rw [← det_mul, hsq]
  have : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  rw [← hd] at this
  exact isUnit_of_mul_isUnit_left this

private lemma apply_eq_dot (L : StrongDual ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    L v = (fun i => L (Pi.single i 1)) ⬝ᵥ v := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (v i) : Fin n → ℝ) = v i • Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- Matrix algebra for the whitening: the quadratic form of `S = A Aᵀ` at `t ᵥ* M`. -/
private lemma quad_vecMul {A M : Matrix (Fin n) (Fin n) ℝ} (t : Fin n → ℝ) :
    (t ᵥ* M) ⬝ᵥ (A * Aᵀ) *ᵥ (t ᵥ* M) = (t ᵥ* (M * A)) ⬝ᵥ (t ᵥ* (M * A)) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, vecMul_vecMul]

private lemma dot_vecMul_orth {O : Matrix (Fin n) (Fin n) ℝ} (hO : O * Oᵀ = 1) (t : Fin n → ℝ) :
    (t ᵥ* O) ⬝ᵥ (t ᵥ* O) = t ⬝ᵥ t := by
  have h1 : t ᵥ* O = Oᵀ *ᵥ t := (mulVec_transpose O t).symm
  calc (t ᵥ* O) ⬝ᵥ (t ᵥ* O) = (t ᵥ* O) ⬝ᵥ (Oᵀ *ᵥ t) := by rw [← h1]
    _ = ((t ᵥ* O) ᵥ* Oᵀ) ⬝ᵥ t := by rw [dotProduct_mulVec]
    _ = t ⬝ᵥ t := by rw [vecMul_vecMul, hO, vecMul_one]

private lemma measurable_mulVec (M : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun x : Fin n → ℝ => M *ᵥ x :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable

/-- The characteristic function of a linear image, as an integral over the original law. -/
private lemma charFunDual_map_mulVec (ν : Measure (Fin n → ℝ))
    (M : Matrix (Fin n) (Fin n) ℝ) (L : StrongDual ℝ (Fin n → ℝ)) :
    charFunDual (ν.map fun x => M *ᵥ x) L =
      ∫ x, Complex.exp ((((fun i => L (Pi.single i 1)) ᵥ* M) ⬝ᵥ x : ℝ) * Complex.I) ∂ν := by
  rw [charFunDual_apply, integral_map (measurable_mulVec M).aemeasurable (by
    have : Continuous fun y : Fin n → ℝ => Complex.exp ((L y : ℝ) * Complex.I) := by fun_prop
    exact this.aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [apply_eq_dot, dotProduct_mulVec]

private lemma integral_exp_dot (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (u : Fin n → ℝ) :
    ∫ x, Complex.exp (((u ⬝ᵥ x : ℝ) : ℂ) * Complex.I) ∂ν =
      ((∫ x, Real.cos (u ⬝ᵥ x) ∂ν : ℝ) : ℂ) + ((∫ x, Real.sin (u ⬝ᵥ x) ∂ν : ℝ) : ℂ) *
        Complex.I := by
  have hc : Integrable (fun x : Fin n → ℝ => Real.cos (u ⬝ᵥ x)) ν :=
    Integrable.of_bound
      (Real.continuous_cos.measurable.comp (measurable_dot u)).aestronglyMeasurable
      1 (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hs : Integrable (fun x : Fin n → ℝ => Real.sin (u ⬝ᵥ x)) ν :=
    Integrable.of_bound
      (Real.continuous_sin.measurable.comp (measurable_dot u)).aestronglyMeasurable
      1 (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
  have e : ∀ x : Fin n → ℝ, Complex.exp (((u ⬝ᵥ x : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (u ⬝ᵥ x) : ℝ) : ℂ) + ((Real.sin (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I := fun x => by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp_rw [e]
  have h1 : Integrable (fun x : Fin n → ℝ => ((Real.cos (u ⬝ᵥ x) : ℝ) : ℂ)) ν := hc.ofReal
  have h2 : Integrable (fun x : Fin n → ℝ => ((Real.sin (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I) ν :=
    hs.ofReal.mul_const Complex.I
  rw [integral_add h1 h2]
  congr 1
  · exact integral_ofReal
  · rw [integral_mul_const]
    congr 1
    exact integral_ofReal

/-- A law whose cosine and sine transforms depend on `v` only through `vᵀ Σ v` is elliptical. -/
private lemma isElliptical_of_quad_invariant {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    (hpd : (covMatrix ν).PosDef)
    (hcos : ∀ s t : Fin n → ℝ, t ⬝ᵥ covMatrix ν *ᵥ t = s ⬝ᵥ covMatrix ν *ᵥ s →
      ∫ x, Real.cos (t ⬝ᵥ x) ∂ν = ∫ x, Real.cos (s ⬝ᵥ x) ∂ν)
    (hsin : ∀ s t : Fin n → ℝ, t ⬝ᵥ covMatrix ν *ᵥ t = s ⬝ᵥ covMatrix ν *ᵥ s →
      ∫ x, Real.sin (t ⬝ᵥ x) ∂ν = ∫ x, Real.sin (s ⬝ᵥ x) ∂ν) :
    IsElliptical ν := by
  obtain ⟨A, hA, hAS⟩ := exists_factor hpd
  have hdet : A.det ≠ 0 := hA.ne_zero
  have hinvA : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet)
  have hAinv : A * A⁻¹ = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
  have hq : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ),
      (t ᵥ* M) ⬝ᵥ covMatrix ν *ᵥ (t ᵥ* M) = (t ᵥ* (M * A)) ⬝ᵥ (t ᵥ* (M * A)) := fun M t => by
    rw [← hAS]
    exact quad_vecMul t
  refine ⟨A, hA, ν.map fun x => A⁻¹ *ᵥ x, ?_, ?_⟩
  · intro O hO
    have hO' : O * Oᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hO
    rw [Measure.map_map (measurable_mulVec O) (measurable_mulVec A⁻¹)]
    have hcomp : (fun x : Fin n → ℝ => O *ᵥ x) ∘ (fun x => A⁻¹ *ᵥ x) =
        fun x => (O * A⁻¹) *ᵥ x := by
      funext x
      simp [mulVec_mulVec]
    rw [hcomp]
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_map_mulVec, charFunDual_map_mulVec, integral_exp_dot, integral_exp_dot]
    set τ : Fin n → ℝ := fun i => L (Pi.single i 1) with hτ
    have hQ : (τ ᵥ* (O * A⁻¹)) ⬝ᵥ covMatrix ν *ᵥ (τ ᵥ* (O * A⁻¹)) =
        (τ ᵥ* A⁻¹) ⬝ᵥ covMatrix ν *ᵥ (τ ᵥ* A⁻¹) := by
      rw [hq, hq, Matrix.mul_assoc, hinvA, Matrix.mul_one, vecMul_one, dot_vecMul_orth hO']
    rw [hcos _ _ hQ, hsin _ _ hQ]
  · rw [Measure.map_map (measurable_mulVec A) (measurable_mulVec A⁻¹)]
    have hcomp : (fun x : Fin n → ℝ => A *ᵥ x) ∘ (fun x => A⁻¹ *ᵥ x) = id := by
      funext x
      simp [mulVec_mulVec, hAinv]
    rw [hcomp, Measure.map_id]

/-- **Elliptical symmetry is necessary for consistency, without centering** (Paninski 2003,
Theorem 1, necessity; Appendix A.1, Eq. (9)). Let `n ≥ 2` and let `ν` be a probability law on
`ℝⁿ` with each coordinate `x_i` integrable, whose second-moment matrix
`Σ = covMatrix ν`, `Σ_ij = ∫ x_i x_j dν`, is positive definite, and which is not elliptically
symmetric. Then there are a filter `k` with `kᵀ Σ k > 0` and a measurable nonlinearity `g` with
values in `[0, 1]` and with `g(k · x)` and `g(k · x) x` integrable and `∫ g(k · x) dν > 0`, such
that the population spike-triggered average `(∫ g(k · x) dν)⁻¹ ∫ g(k · x) x dν` is not equal to
`c Σ k` for any real `c`.

No centering and no second-moment hypothesis is assumed: `Σ` is the uncentered second-moment
matrix `∫ x xᵀ dν`, and its entries are finite because `Σ` is positive definite (a non-integrable
`x_i²` would give `Σ_ii = 0`, and `x_i x_j` is dominated by `x_i² + x_j²`). So the law may have a
nonzero mean. Positive definiteness excludes, as in the version with the source's standing
assumptions (`exists_spikeTriggeredAverage_not_parallel`), laws supported on a proper subspace,
and `n ≥ 2` is needed since for `n = 1` every vector is a multiple of `Σ k ≠ 0`. The nonlinearity
of the source takes values in `[0, 1]` (Section 2, `f ∈ L_[0,1]`).

Source: L. Paninski, "Convergence properties of three spike-triggered analysis techniques",
Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1 and Appendix A.1, Eq. (9), for the
necessity statement with the source's standing assumptions; the generalization to laws that
need not be centered (finite second moments follow from `hpd`), and with `g ≤ 1`, is derived
here. -/
public theorem exists_spikeTriggeredAverage_not_parallel_of_integrable (hn : 2 ≤ n)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (hxi : ∀ i, Integrable (fun x => x i) ν) (hpd : (covMatrix ν).PosDef)
    (hell : ¬ IsElliptical ν) :
    ∃ k : Fin n → ℝ, 0 < k ⬝ᵥ covMatrix ν *ᵥ k ∧ ∃ g : ℝ → ℝ, Measurable g ∧ (∀ s, 0 ≤ g s) ∧
      (∀ s, g s ≤ 1) ∧ Integrable (fun x => g (k ⬝ᵥ x)) ν ∧
      Integrable (fun x => g (k ⬝ᵥ x) • x) ν ∧ 0 < ∫ x, g (k ⬝ᵥ x) ∂ν ∧
      ∀ c : ℝ, (∫ x, g (k ⬝ᵥ x) ∂ν)⁻¹ • ∫ x, g (k ⬝ᵥ x) • x ∂ν ≠ c • (covMatrix ν *ᵥ k) := by
  by_contra hcon
  apply hell
  have hneg : ∀ k : Fin n → ℝ, 0 < k ⬝ᵥ covMatrix ν *ᵥ k → ∀ g : ℝ → ℝ, Measurable g →
      (∀ s, 0 ≤ g s) → (∀ s, g s ≤ 1) →
      Integrable (fun x => g (k ⬝ᵥ x)) ν →
      Integrable (fun x => g (k ⬝ᵥ x) • x) ν → 0 < ∫ x, g (k ⬝ᵥ x) ∂ν →
      ∃ c : ℝ, (∫ x, g (k ⬝ᵥ x) ∂ν)⁻¹ • ∫ x, g (k ⬝ᵥ x) • x ∂ν = c • (covMatrix ν *ᵥ k) := by
    intro k hk g hg hg0 hg1 hi1 hi2 hpos
    by_contra hc
    push Not at hc
    exact hcon ⟨k, hk, g, hg, hg0, hg1, hi1, hi2, hpos, hc⟩
  refine isElliptical_of_quad_invariant hpd (fun s t hst => ?_) (fun s t hst => ?_)
  · exact integral_quad_invariant hxi hneg hn hpd hst (φ := Real.cos) (φ' := fun u => -Real.sin u)
      (fun u => Real.hasDerivAt_cos u) (by fun_prop) Real.abs_cos_le_one
      (fun u => by simpa using Real.abs_sin_le_one u)
  · exact integral_quad_invariant hxi hneg hn hpd hst (φ := Real.sin) (φ' := Real.cos)
      (fun u => Real.hasDerivAt_sin u) Real.continuous_cos Real.abs_sin_le_one
      Real.abs_cos_le_one

/-- **Elliptical symmetry is necessary for consistency** (Paninski 2003, Theorem 1, necessity;
Appendix A.1, Eq. (9)). Let `n ≥ 2` and let `ν` be a probability law on `ℝⁿ` that is centered
(`x_i` integrable with `∫ x_i dν = 0` for each `i`), has finite second moments (`x_i x_j`
integrable for all `i, j`), has positive definite second-moment matrix `Σ = covMatrix ν`, and is
not elliptically symmetric. Then there are a filter `k` with `kᵀ Σ k > 0` and a measurable
nonlinearity `g ≥ 0` with `g(k · x)` and `g(k · x) x` integrable and `∫ g(k · x) dν > 0`, such
that the population spike-triggered average `(∫ g(k · x) dν)⁻¹ ∫ g(k · x) x dν` (the almost sure
limit of `STA_N` under the strong law) is not equal to `c Σ k` for any real `c`.

This is the source's statement after whitening by `Σ^{-1/2}`, which turns "not radially
symmetric" into "not elliptically symmetric" and the direction `v` into `Σ k`. Both
restrictions are needed: for `n = 1` every vector is a multiple of `Σ k ≠ 0`, and a centered law
supported on a line in `ℝ²` is not elliptical but has its population average along `Σ k` for
every such `k` and `g`; positive definiteness of `Σ` excludes such laws.

It follows from `exists_spikeTriggeredAverage_not_parallel_of_integrable`, which assumes only the
integrability of each `x_i`: neither the centering in `hcent` nor `_hsq` is needed (`_hsq` follows
from `hpd`, since a non-integrable `x_i²` would give `covMatrix ν i i = 0`). Both are kept here as
the source's standing assumptions (zero mean and finite second moments), so that `covMatrix ν` is
the covariance of `ν`.

Source: L. Paninski, "Convergence properties of three spike-triggered analysis techniques",
Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1 and Appendix A.1, Eq. (9). -/
public theorem exists_spikeTriggeredAverage_not_parallel (hn : 2 ≤ n)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (hcent : ∀ i, Integrable (fun x => x i) ν ∧ ∫ x, x i ∂ν = 0)
    (_hsq : ∀ i j, Integrable (fun x => x i * x j) ν) (hpd : (covMatrix ν).PosDef)
    (hell : ¬ IsElliptical ν) :
    ∃ k : Fin n → ℝ, 0 < k ⬝ᵥ covMatrix ν *ᵥ k ∧ ∃ g : ℝ → ℝ, Measurable g ∧ (∀ s, 0 ≤ g s) ∧
      Integrable (fun x => g (k ⬝ᵥ x)) ν ∧ Integrable (fun x => g (k ⬝ᵥ x) • x) ν ∧
      0 < ∫ x, g (k ⬝ᵥ x) ∂ν ∧
      ∀ c : ℝ, (∫ x, g (k ⬝ᵥ x) ∂ν)⁻¹ • ∫ x, g (k ⬝ᵥ x) • x ∂ν ≠ c • (covMatrix ν *ᵥ k) := by
  obtain ⟨k, hk, g, hg, hg0, -, h⟩ :=
    exists_spikeTriggeredAverage_not_parallel_of_integrable hn ν (fun i => (hcent i).1) hpd hell
  exact ⟨k, hk, g, hg, hg0, h⟩

end WantedExt.Biology.Neuroscience.SpikeTriggeredAverageWanted
