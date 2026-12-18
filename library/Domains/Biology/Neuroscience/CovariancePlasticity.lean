/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.OjaRuleTendstoOja
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Domains.Biology.Neuroscience.OjaRuleExponentiallyStableOja


/-!
# Covariance plasticity and principal-component alignment

The input covariance, averaged drift, normalized dynamics, and their principal-component limits.

## Main results

* `WantedExt.Biology.CovariancePlasticityWanted.inputCovariance` defines the input covariance.
* `WantedExt.Biology.CovariancePlasticityWanted.covarianceDrift` defines the averaged drift.
* `WantedExt.Biology.CovariancePlasticityWanted.IsCovarianceOjaSolution` defines the dynamics.
* `WantedExt.Biology.CovariancePlasticityWanted.covariance_plasticity` identifies the drift and
  proves signed convergence and local exponential estimates after a positive time change.

Sources: T. J. Sejnowski, "Storing covariance with nonlinearly interacting neurons",
J. Math. Biol. 4 (1977), 303–321, https://doi.org/10.1007/BF00275079;
E. Oja, "A simplified neuron model as a principal component analyzer",
J. Math. Biol. 15 (1982), 267–273, https://doi.org/10.1007/BF00275687;
P. Dayan and L. F. Abbott, Theoretical Neuroscience (2001), Ch. 8, §8.2,
https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/.
-/

@[expose] public section

namespace WantedExt.Biology.CovariancePlasticityWanted

open MeasureTheory Matrix Filter Topology
open WantedExt.Biology.Neuroscience.OjaRuleWanted (ojaField IsOjaSolution IsTopEigenvector)

/-- The matrix of pairwise covariances of the input coordinates. -/
noncomputable def inputCovariance {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ProbabilityTheory.covariance (fun ω => u ω i) (fun ω => u ω j) μ

/-- The averaged covariance-rule drift `∫ ω, ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) • u ω ∂μ`: the
mean under `μ` of the input `u` times the mean-centered activity of the linear neuron with
weights `w`. -/
noncomputable def covarianceDrift {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  ∫ ω, ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) • u ω ∂μ

/-- `w` solves the Oja-normalized covariance rule `τ w'(t) = D (w t) - (w t ⬝ᵥ D (w t)) • w t`
at every time `t ≥ 0`, where `D = covarianceDrift μ u`. -/
def IsCovarianceOjaSolution {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (τ : ℝ) (w : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∃ d : Fin n → ℝ, HasDerivAt w d t ∧
    τ • d = covarianceDrift μ u (w t) -
      ((w t) ⬝ᵥ covarianceDrift μ u (w t)) • w t

private theorem time_change {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ) (hτ : 0 < τ)
    (hfield : ∀ z, covarianceDrift μ u z - (z ⬝ᵥ covarianceDrift μ u z) • z = ojaField C z)
    (w : ℝ → Fin n → ℝ) :
    IsCovarianceOjaSolution μ u τ w ↔ IsOjaSolution C (fun s => w (τ * s)) := by
  constructor
  · intro hw s hs
    obtain ⟨d, hd, he⟩ := hw (τ * s) (mul_nonneg hτ.le hs)
    rw [hfield] at he
    simpa only [Function.comp_def, mul_one, he] using
      hd.scomp s ((hasDerivAt_id s).const_mul τ)
  · intro hz t ht
    have hd := (hz (t / τ) (div_nonneg ht hτ.le)).scomp t
      ((hasDerivAt_id t).div_const τ)
    have hcancel (s : ℝ) : τ * (s / τ) = s := by
      rw [mul_comm, div_mul_cancel₀ _ hτ.ne']
    refine ⟨τ⁻¹ • ojaField C (w t), ?_, ?_⟩
    · simpa only [Function.comp_def, id_eq, hcancel, one_div] using hd
    · rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, hfield]

/-- **Covariance plasticity and principal-component alignment.** For a square-integrable
input on a probability space, its covariance matrix is symmetric positive semidefinite.
The mean of the linear neuron's activity is the weight dotted with the input mean.
Centering the postsynaptic activity alone or both activities gives the same averaged
drift, equal to the covariance matrix times the weight. Oja normalization gives `ojaField`;
for `τ > 0`, the change of time `t = τ * s` gives exactly `IsOjaSolution`.

If the covariance has a simple strictly positive top eigenvalue with unit eigenvector `c`,
every global trajectory with positive initial projection converges to `c`, and every one
with negative initial projection converges to `-c`. Both equilibria have uniform local
exponential decay, with physical-time factor `exp (-κ * t / τ)`. Distances use the product
sup norm, equivalent to the Euclidean norm in finite dimension. `MemLp u 2 μ` includes the
almost-everywhere strong measurability needed for these expectations; no existence or
uniqueness of trajectories is asserted.

Sources: T. J. Sejnowski, "Storing covariance with nonlinearly interacting neurons",
J. Math. Biol. 4 (1977), 303–321, https://doi.org/10.1007/BF00275079;
E. Oja, "A simplified neuron model as a principal component analyzer",
J. Math. Biol. 15 (1982), 267–273, https://doi.org/10.1007/BF00275687;
P. Dayan and L. F. Abbott, Theoretical Neuroscience (2001), Ch. 8, §8.2,
https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/. -/
public theorem covariance_plasticity {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → Fin n → ℝ)
    (hu : MemLp u 2 μ) :
    let m := ∫ ω, u ω ∂μ
    let C := inputCovariance μ u
    C = (fun i j => ∫ ω, (u ω i - m i) * (u ω j - m j) ∂μ) ∧
    C.IsSymm ∧ C.PosSemidef ∧
    (∀ w : Fin n → ℝ,
      (∫ ω, w ⬝ᵥ u ω ∂μ) = w ⬝ᵥ m ∧
      (∫ ω, ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) • (u ω - m) ∂μ) =
        covarianceDrift μ u w ∧
      covarianceDrift μ u w = C *ᵥ w ∧
      covarianceDrift μ u w - (w ⬝ᵥ covarianceDrift μ u w) • w = ojaField C w) ∧
    (∀ τ : ℝ, 0 < τ →
      (∀ w : ℝ → Fin n → ℝ,
        IsCovarianceOjaSolution μ u τ w ↔ IsOjaSolution C (fun s => w (τ * s))) ∧
      (∀ (lam : ℝ) (c : Fin n → ℝ), IsTopEigenvector C lam c →
        (∀ w : ℝ → Fin n → ℝ, IsCovarianceOjaSolution μ u τ w →
          (0 < w 0 ⬝ᵥ c → Tendsto w atTop (𝓝 c)) ∧
          (w 0 ⬝ᵥ c < 0 → Tendsto w atTop (𝓝 (-c)))) ∧
        (∃ δ > 0, ∃ K > 0, ∃ κ > 0,
          ∀ w : ℝ → Fin n → ℝ, IsCovarianceOjaSolution μ u τ w →
            (‖w 0 - c‖ < δ → ∀ t, 0 ≤ t →
              ‖w t - c‖ ≤ K * Real.exp (-κ * t / τ) * ‖w 0 - c‖) ∧
            (‖w 0 + c‖ < δ → ∀ t, 0 ≤ t →
              ‖w t + c‖ ≤ K * Real.exp (-κ * t / τ) * ‖w 0 + c‖))))
    := by
  let m := ∫ ω, u ω ∂μ
  let C := inputCovariance μ u
  have hi (i : Fin n) : Integrable (fun ω => u ω i) μ :=
    (hu.eval i).integrable (by simp)
  have hm (i : Fin n) : m i = ∫ ω, u ω i ∂μ := eval_integral hi i
  have hactivity (w : Fin n → ℝ) : MemLp (fun ω => w ⬝ᵥ u ω) 2 μ := by
    simpa only [dotProduct] using
      memLp_finsetSum Finset.univ (fun i _ => (hu.eval i).const_mul (w i))
  have hmean (w : Fin n → ℝ) : (∫ ω, w ⬝ᵥ u ω ∂μ) = w ⬝ᵥ m := by
    simp only [dotProduct]
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
    simp only [integral_const_mul, hm]
  have hcov (w : Fin n → ℝ) (Y : Ω → ℝ) (hY : MemLp Y 2 μ) :
      ProbabilityTheory.covariance (fun ω => w ⬝ᵥ u ω) Y μ =
        ∑ i, w i * ProbabilityTheory.covariance (fun ω => u ω i) Y μ := by
    simp only [dotProduct]
    rw [ProbabilityTheory.covariance_fun_sum_left
      (fun i => (hu.eval i).const_mul (w i)) hY]
    simp only [ProbabilityTheory.covariance_const_mul_left]
  have hcovcoord (w : Fin n → ℝ) (i : Fin n) :
      ProbabilityTheory.covariance (fun ω => w ⬝ᵥ u ω) (fun ω => u ω i) μ =
        (C *ᵥ w) i := by
    rw [hcov w _ (hu.eval i)]
    apply Finset.sum_congr rfl
    intro j _
    rw [ProbabilityTheory.covariance_comm]
    exact mul_comm _ _
  have hsym : C.IsSymm := by
    ext i j
    exact ProbabilityTheory.covariance_comm _ _
  have hpsd : C.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsym)
    intro w
    have hq : ProbabilityTheory.covariance (fun ω => w ⬝ᵥ u ω)
        (fun ω => w ⬝ᵥ u ω) μ = w ⬝ᵥ C *ᵥ w := by
      rw [hcov w _ (hactivity w)]
      apply Finset.sum_congr rfl
      intro i _
      rw [ProbabilityTheory.covariance_comm, hcovcoord]
    simpa only [star_trivial, ← hq, ProbabilityTheory.covariance] using
      (integral_nonneg (fun ω => mul_self_nonneg
        ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ)))
  have hraw (w : Fin n → ℝ) (i : Fin n) :
      (∫ ω, ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) * u ω i ∂μ) =
        ProbabilityTheory.covariance (fun ω => w ⬝ᵥ u ω) (fun ω => u ω i) μ := by
    simp_rw [sub_mul]
    have hprod : Integrable (fun ω => (w ⬝ᵥ u ω) * u ω i) μ :=
      (hactivity w).integrable_mul (hu.eval i)
    rw [integral_sub hprod ((hi i).const_mul _), integral_const_mul,
      ProbabilityTheory.covariance_eq_sub (hactivity w) (hu.eval i)]
    simp only [Pi.mul_apply]
  have hdrift (w : Fin n → ℝ) : covarianceDrift μ u w = C *ᵥ w := by
    have hint (i : Fin n) : Integrable
        (fun ω => ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) * u ω i) μ :=
      ((hactivity w).sub (memLp_const _)).integrable_mul (hu.eval i)
    funext i
    change (∫ ω, fun j => ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) * u ω j ∂μ) i = _
    rw [eval_integral hint, hraw, hcovcoord]
  have hcenter (w : Fin n → ℝ) :
      (∫ ω, ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) • (u ω - m) ∂μ) =
        covarianceDrift μ u w := by
    have hint (i : Fin n) : Integrable
        (fun ω => ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) * (u ω i - m i)) μ :=
      ((hactivity w).sub (memLp_const _)).integrable_mul
        ((hu.eval i).sub (memLp_const _))
    funext i
    change (∫ ω, fun j => ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) * (u ω j - m j) ∂μ) i = _
    rw [eval_integral hint, hdrift]
    simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hm,
      ProbabilityTheory.covariance] using hcovcoord w i
  have hfield (w : Fin n → ℝ) : covarianceDrift μ u w -
      (w ⬝ᵥ covarianceDrift μ u w) • w = ojaField C w := by
    rw [hdrift]
    rfl
  refine ⟨?_, hsym, hpsd, fun w => ⟨hmean w, hcenter w, hdrift w, hfield w⟩, ?_⟩
  · funext i j
    change C i j = ∫ ω, (u ω i - m i) * (u ω j - m j) ∂μ
    simp only [C, inputCovariance, ProbabilityTheory.covariance, hm]
  · intro τ hτ
    have hcancel (s : ℝ) : τ * (s / τ) = s := by
      rw [mul_comm, div_mul_cancel₀ _ hτ.ne']
    have hequiv := time_change μ u C τ hτ hfield
    refine ⟨hequiv, ?_⟩
    intro lam c hc
    refine ⟨?_, ?_⟩
    · intro w hw
      have hz := WantedExt.Biology.Neuroscience.OjaRuleWanted.tendsto_oja hpsd hc
        ((hequiv w).mp hw)
      constructor
      · intro hpos
        simpa only [Function.comp_def, id_eq, mul_zero, hcancel] using
          (hz.1 (by simpa using hpos)).comp ((tendsto_div_const_atTop_of_pos hτ).mpr tendsto_id)
      · intro hneg
        simpa only [Function.comp_def, id_eq, mul_zero, hcancel] using
          (hz.2 (by simpa using hneg)).comp ((tendsto_div_const_atTop_of_pos hτ).mpr tendsto_id)
    · obtain ⟨δ, hδ, K, hK, κ, hκ, hdecay⟩ :=
        Domains.Biology.Neuroscience.OjaRuleExponentiallyStableOja.exponentially_stable_oja
          hpsd hc
      refine ⟨δ, hδ, K, hK, κ, hκ, fun w hw => ?_⟩
      have hz := hdecay (fun s => w (τ * s)) ((hequiv w).mp hw)
      constructor
      · intro hinit t ht
        simpa only [mul_zero, hcancel, mul_div_assoc] using
          hz.1 (by simpa using hinit) (t / τ) (div_nonneg ht hτ.le)
      · intro hinit t ht
        simpa only [mul_zero, hcancel, mul_div_assoc] using
          hz.2 (by simpa using hinit) (t / τ) (div_nonneg ht hτ.le)

end WantedExt.Biology.CovariancePlasticityWanted
