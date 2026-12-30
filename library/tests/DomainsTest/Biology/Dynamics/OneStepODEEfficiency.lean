/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.OneStepODEEfficiency

/-!
# Initial-state marginal of the one-step ODE estimator

A two-candidate fit with one state and one dynamical parameter gives convergence of the
initial-state marginal for each update rule.
-/

namespace DomainsTest.Biology.Dynamics.OneStepODEEfficiency

open WantedExt.Biology.OneStepODEEfficiencyWanted MeasureTheory ProbabilityTheory Filter

example
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (timeLaw errorLaw : Measure ℝ)
    [IsProbabilityMeasure timeLaw] [IsProbabilityMeasure errorLaw]
    (T σ₂ : ℝ) (hT : 0 < T) (hσ₂ : 0 < σ₂)
    (H U : Set (Parameter 1 1)) (hH : IsCompact H) (hU : IsOpen U) (hHU : H ⊆ U)
    (η₀ : Parameter 1 1) (hη₀ : η₀ ∈ H)
    (F : State 1 → EuclideanSpace ℝ (Fin 1) → State 1)
    (x : Parameter 1 1 → ℝ → State 1)
    (hinitial : ∀ η ∈ U, x η 0 = WithLp.toLp 2 (fun i => η (Sum.inl i)))
    (hode : ∀ η ∈ U, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (x η) (F (x η t) (WithLp.toLp 2 (fun i => η (Sum.inr i))))
        (Set.Icc 0 T) t)
    (hC₃ : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 3 (fun η => x η t) U)
    (hjoint : ∀ k : ℕ, k ≤ 3 → ContinuousOn
      (fun q : Parameter 1 1 × ℝ => iteratedFDeriv ℝ k (fun η => x η q.2) q.1)
      (U ×ˢ Set.Icc 0 T))
    (times : ℕ → Ω → ℝ) (errors : Fin 1 × ℕ → Ω → ℝ)
    (htimes : ∀ j, HasLaw (times j) timeLaw P) (htimes_indep : iIndepFun times P)
    (hsupport : timeLaw (Set.Icc 0 T) = 1)
    (herrors : ∀ a, HasLaw (errors a) errorLaw P) (herrors_indep : iIndepFun errors P)
    (hnoise_time : IndepFun (fun ω a => errors a ω) (fun ω j => times j ω) P)
    (hmean : ∫ e : ℝ, e ∂errorLaw = 0) (hsecond : MemLp (fun e : ℝ => e) 2 errorLaw)
    (hvariance : variance (fun e : ℝ => e) errorLaw = σ₂)
    (hinfo : (information 1 1 x timeLaw σ₂ η₀).det ≠ 0)
    (grid : ℕ → Fin 2 → ℝ) (preliminary : ℕ → ℝ → Ω → Parameter 1 1)
    (hpre_meas : ∀ n k, AEMeasurable (preliminary n (grid n k)) P)
    (hroot : ∀ choices : ℕ → Fin 2, RootNConsistent 1 1 P η₀
      (fun n => preliminary n (grid n (choices n))))
    (hcandidate_meas : ∀ r n k,
      AEMeasurable (candidate 1 1 2 x η₀ times errors grid preliminary r n k) P)
    (choose : Bool → ℕ → Ω → Fin 2) (hchoose_meas : ∀ r n, AEMeasurable (choose r n) P)
    (hminimum : ∀ r n, ∀ᵐ ω ∂P, ∀ k : Fin 2,
      residualSumSquares 1 1 x η₀ times errors n ω
        (selected 1 1 2 x η₀ times errors grid preliminary choose r n ω) ≤
      residualSumSquares 1 1 x η₀ times errors n ω
        (candidate 1 1 2 x η₀ times errors grid preliminary r n k ω)) :
    let firstState : Parameter 1 1 → ℝ := fun v => v (Sum.inl 0)
    let target := multivariateGaussian 0 (information 1 1 x timeLaw σ₂ η₀)⁻¹
    (TendstoInDistribution
      (fun n ω => firstState (scaledError 1 1 η₀
        (selected 1 1 2 x η₀ times errors grid preliminary choose false) n ω))
      atTop firstState (fun _ => P) target) ∧
    (TendstoInDistribution
      (fun n ω => firstState (scaledError 1 1 η₀
        (selected 1 1 2 x η₀ times errors grid preliminary choose true) n ω))
      atTop firstState (fun _ => P) target) := by
  intro firstState target
  have h := tendstoInDistribution_dataDriven_oneStep 1 1 2 (by decide) (by decide)
    P timeLaw errorLaw T σ₂ hT hσ₂ H U hH hU hHU η₀ hη₀ F x hinitial hode hC₃ hjoint
    times errors htimes htimes_indep hsupport herrors herrors_indep hnoise_time hmean
    hsecond hvariance hinfo grid preliminary hpre_meas hroot hcandidate_meas choose hchoose_meas
    hminimum
  have hc : Continuous firstState := (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 0)).continuous
  exact ⟨(h false).continuous_comp hc, (h true).continuous_comp hc⟩

end DomainsTest.Biology.Dynamics.OneStepODEEfficiency
