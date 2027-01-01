/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Uniqueness

/-!
# Weak selection at two scales

Extract the laws of sampled empirical paths on a compact product. Uniform oscillation
estimates give continuous limit paths and transfer the convergence to each finite horizon.
The limiting generator identifies the law, and uniqueness by moments removes the choice
of subsequence.
-/

namespace WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
open Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- **Luo–Mattingly, weak-selection scaling limit (Theorem 4, Lemmas 12–13).**
For positive group and individual counts tending to infinity with `n/m → θ > 0`,
fixed `w > 0` (hence `w = O(1)`), nonnegative selection parameters, `s = sigma/n`,
`r = ρ/m`, and i.i.d. initial group fractions whose common laws converge weakly to `ν₀`,
the empirical process observed at time `n*t` converges weakly in J1 on every `[0,T]`
to the unique continuous Fleming–Viot law. That the limit law is carried by continuous paths is not
stated in the source. Its mutation operator is `x(1-x)(f''-sigma*f')`, its group fitness is `V(x)=x`
with strength `w*θ*ρ`, and its resampling rate is `2*w*θ`. The two `Q` integrals are written exactly
as covariances.

Finite dynamics are characterized by the full jump-generator martingale problem;
measurability, adaptation, and càdlàg paths are explicit standard process hypotheses.
`E` bundles the rescaled empirical paths and does not assume any limiting law.
Tests use `C²` on the closed interval; the generator's vanishing endpoint coefficient
makes the choice of extension outside the interval immaterial.

Source: Shishi Luo and Jonathan C. Mattingly, "Scaling limits of a model for selection
at two scales", arXiv:1507.00397 (2015), Theorem 4 and Lemmas 12–13,
https://doi.org/10.48550/arXiv.1507.00397. Published in Nonlinearity 30(4) (2017),
1682–1707, https://doi.org/10.1088/1361-6544/aa5499; locators refer to the preprint. -/
public theorem empiricalMeasure_flemingViot_limit
    (w θ sigma ρ : ℝ) (hw : 0 < w) (hθ : 0 < θ) (hσ : 0 ≤ sigma) (hρ : 0 ≤ ρ)
    (m n : ℕ → ℕ+)
    (hm : Tendsto (fun k => (m k : ℕ)) atTop atTop)
    (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 θ))
    (νinit : ℕ → State) (ν₀ : State) (hinit : Tendsto νinit atTop (𝓝 ν₀))
    (Ω : ℕ → Type*) [∀ k, MeasurableSpace (Ω k)]
    (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (ℱ : (k : ℕ) → Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω k)))
    (X : (k : ℕ) → ℝ≥0 → Ω k → Configuration (m k) (n k))
    (hadapted : ∀ k, StronglyAdapted (ℱ k) (X k))
    (hcadlag : ∀ k ω, IsCadlag (fun t => X k t ω))
    (hiid : ∀ k, iIndepFun (fun i ω => position (n k) (X k 0 ω i)) (P k : Measure (Ω k)))
    (hlaw : ∀ k i, HasLaw (fun ω => position (n k) (X k 0 ω i))
      (νinit k).toMeasure (P k : Measure (Ω k)))
    (hdynamics : ∀ k (F : Configuration (m k) (n k) → ℝ),
      Martingale (fun t ω => F (X k t ω) - F (X k 0 ω) -
        ∫ z in (0 : ℝ)..(t : ℝ),
          particleGenerator (m k) (n k) w (sigma / (n k : ℝ)) (ρ / (m k : ℝ)) F
            (X k (Real.toNNReal z) ω)) (ℱ k) (P k : Measure (Ω k)))
    (E : (k : ℕ) → (T : ℝ≥0) → Ω k → DPath T)
    (hE : ∀ k T ω (t : Set.Icc (0 : ℝ≥0) T),
      (E k T ω).val t =
        empirical (m k) (n k) (X k ((n k : ℝ≥0) * (t : ℝ≥0)) ω))
    (hEmeas : ∀ k T, AEMeasurable (E k T) (P k : Measure (Ω k))) :
    (∀ f x, mutation sigma f x =
      x * (1 - x) * (deriv (deriv f) x - sigma * deriv f x)) ∧
    ∃ μ : ProbabilityMeasure CPath,
      IsFlemingViotLaw w θ sigma ρ ν₀ μ ∧
      (∀ μ' : ProbabilityMeasure CPath, IsFlemingViotLaw w θ sigma ρ ν₀ μ' → μ' = μ) ∧
      ∀ T : ℝ≥0, AEMeasurable (restrictPath T) (μ : Measure CPath) ∧
        Tendsto (fun k => (P k).map (E k T)) atTop (𝓝 (μ.map (restrictPath T))) := by
  refine ⟨mutation_eq sigma, ?_⟩
  choose e he using fun k => exists_scaled (P := (P k : Measure (Ω k))) (w := w)
    (σ := sigma) (ρ := ρ) (hadapted k) (hcadlag k) (hdynamics k)
  let Z := fun k t ω => empirical (m k) (n k) ((e k).X t ω)
  have hsub (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
      ∃ μ : ProbabilityMeasure CPath, IsFlemingViotLaw w θ sigma ρ ν₀ μ ∧
        ∃ ψ : ℕ → ℕ, ∀ T, Tendsto (fun k => (P (φ (ψ k))).map (E (φ (ψ k)) T)) atTop
          (𝓝 (μ.map (restrictPath T))) := by
    obtain ⟨Q, ψ, hψ, hQ⟩ := CompactSpace.tendsto_subseq
      (fun k => (P (φ k)).map (sample (Z (φ k))))
    let v := φ ∘ ψ
    have hv : Tendsto v atTop atTop := hφ.comp hψ.tendsto_atTop
    have hm' := hm.comp hv
    have hn' := hn.comp hv
    have hr' := hratio.comp hv
    have hg : GridLimit (Ω := fun k => Ω (v k)) (fun k => P (v k)) (fun k => Z (v k)) Q := by
      refine ⟨fun k t => (measurable_of_countable (empirical _ _)).comp
        ((e (v k)).measurable_at t), ?_, hQ⟩
      intro L ε η hε hη
      exact state_modulus (Ω := fun k => Ω (v k)) (P := fun k => (P (v k) : Measure (Ω (v k))))
        (p := m ∘ v) (q := n ∘ v) (fun k => e (v k)) hw.le hσ hρ hm' hn' hr' L hε hη
    obtain ⟨R, hR, hreal⟩ := hg.realization
    have hl := hg.finiteLimit hR hreal
    have h₀ : ∀ᵐ p ∂(Q.map R : Measure CPath), p 0 = ν₀ := by
      refine initial_state (P := fun k => P (v k)) (m := m ∘ v) (n := n ∘ v)
        (fun k => e (v k)) hl hm' (hinit.comp hv) ?_ ?_
      · intro k
        simpa only [Function.comp_apply, he, Real.toNNReal_zero, mul_zero] using hiid (v k)
      · intro k i
        simpa only [Function.comp_apply, he, Real.toNNReal_zero, mul_zero] using hlaw (v k) i
    refine ⟨Q.map R, law_of_limit (P := fun k => P (v k)) (m := m ∘ v) (n := n ∘ v)
      (fun k => e (v k)) hl hw.le hθ.le hm' hn' hr' h₀, ψ, fun T => ?_⟩
    refine hg.paths hR hreal (Y := fun k => E (v k) T) (fun k => hEmeas (v k) T) ?_
    intro k ω t
    simp only [Z, he, Real.toNNReal_coe, hE]
  obtain ⟨μ, hμ, _⟩ := hsub id tendsto_id
  have hu (μ' : ProbabilityMeasure CPath) (h : IsFlemingViotLaw w θ sigma ρ ν₀ μ') :=
    law_unique hw.le hθ.le hσ hρ h hμ
  refine ⟨μ, hμ, hu, fun T => ⟨(continuous_restrictPath T).measurable.aemeasurable, ?_⟩⟩
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨μ', hμ', ψ, hψ⟩ := hsub φ hφ
  rw [hu μ' hμ'] at hψ
  exact ⟨ψ, hψ T⟩

end WantedExt.Biology.TwoScaleSelectionFlemingViotWanted
