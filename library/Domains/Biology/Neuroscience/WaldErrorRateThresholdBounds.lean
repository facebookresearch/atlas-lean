/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.WaldInequalities

/-!
# Wald error-rate threshold bounds

* `sprt_errorRate_threshold_bounds`
-/

@[expose] public section

namespace WantedExt.Biology.WaldErrorRateThresholdBoundsWanted

open MeasureTheory

open scoped ENNReal

section Helpers

variable {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
  [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
  (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁) (a b : ℝ)

private theorem accept_probabilities_add (M : Measure (ℕ → X)) [IsProbabilityMeasure M]
    (hab : a < b) (hFinite : ∀ᵐ ω ∂M, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤) :
    M.real (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b) +
      M.real (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) = 1 := by
  have hDisjoint : Disjoint (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b)
      (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) := by
    apply Set.disjoint_left.mpr
    rintro ω ⟨n, hn, hnBound⟩ ⟨m, hm, hmBound⟩
    have : m = n := WithTop.coe_injective (hm.symm.trans hn)
    subst m
    exact hab.not_ge (hnBound.trans hmBound)
  have hMeasurable : MeasurableSet (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) := by
    simp only [sprtAcceptZero, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun n => (observationFiltration X).le n _ ?_
    exact ((isStoppingTime_sprtTime P₀ P₁ h₁₀ h₀₁ a b).measurableSet_eq n).inter
      (adapted_llrSum P₀ P₁ h₁₀ h₀₁ n measurableSet_Iic)
  have hFull : sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b ∪ sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b
      =ᵐ[M] Set.univ := by
    filter_upwards [hFinite] with ω hω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    have hHit := hittingAfter_mem_set_of_ne_top
      (u := llrSum P₀ P₁ h₁₀ h₀₁) (s := Set.Iic a ∪ Set.Ici b) (n := 1) hω.ne
    change llrSum P₀ P₁ h₁₀ h₀₁ (sprtTime P₀ P₁ h₁₀ h₀₁ a b ω).untopA ω ∈
      Set.Iic a ∪ Set.Ici b at hHit
    rw [← hn] at hHit
    change llrSum P₀ P₁ h₁₀ h₀₁ n ω ∈ Set.Iic a ∪ Set.Ici b at hHit
    exact iff_true_intro (hHit.elim (fun h => Or.inr ⟨n, hn.symm, h⟩)
      (fun h => Or.inl ⟨n, hn.symm, h⟩))
  rw [← measureReal_union hDisjoint hMeasurable, measureReal_congr hFull]
  simp [measureReal_def]

private theorem stopped_probability_eq {S : Set ℝ} (hS : MeasurableSet S) (c : ℝ)
    (hBoundary : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
      ∀ n : ℕ, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = n →
        llrSum P₀ P₁ h₁₀ h₀₁ n ω ∈ S → llrSum P₀ P₁ h₁₀ h₀₁ n ω = c) :
    let E := {ω | ∃ n : ℕ, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = n ∧
      llrSum P₀ P₁ h₁₀ h₀₁ n ω ∈ S}
    (Measure.infinitePi (fun _ : ℕ => P₁)).real E =
      Real.exp c * (Measure.infinitePi (fun _ : ℕ => P₀)).real E := by
  let E (n : ℕ) := {ω | sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = n ∧
    llrSum P₀ P₁ h₁₀ h₀₁ n ω ∈ S}
  let μ := Measure.infinitePi (fun _ : ℕ => P₀)
  let ν := Measure.infinitePi (fun _ : ℕ => P₁)
  have hDensity : P₁ = P₀.withDensity (fun x => ENNReal.ofReal (Real.exp (llr P₁ P₀ x))) := by
    refine (Measure.withDensity_rnDeriv_eq P₁ P₀ h₁₀).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [exp_llr_of_ac' P₁ P₀ h₀₁, Measure.rnDeriv_lt_top P₁ P₀] with x hx hTop
    exact (congrArg ENNReal.ofReal hx).trans (ENNReal.ofReal_toReal hTop.ne) |>.symm
  have hAdapted n : MeasurableSet[observationFiltration X n] (E n) :=
    ((isStoppingTime_sprtTime P₀ P₁ h₁₀ h₀₁ a b).measurableSet_eq n).inter
      (adapted_llrSum P₀ P₁ h₁₀ h₀₁ n hS)
  have hMeasurable n : MeasurableSet (E n) := (observationFiltration X).le n _ (hAdapted n)
  have hDisjoint : Pairwise (Function.onFun Disjoint E) := by
    intro n m hnm
    exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
      hnm (WithTop.coe_injective (h₁.1.symm.trans h₂.1))
  have hSlice n : ν (E n) = ENNReal.ofReal (Real.exp c) * μ (E n) := by
    change Measure.infinitePi (fun _ : ℕ => P₁) (E n) = _
    rw [infinitePi_apply_eq_setLIntegral_prod P₀ (fun _ : ℕ => P₁)
      (fun _ x => ENNReal.ofReal (Real.exp (llr P₁ P₀ x)))
      (fun _ => (measurable_llr P₁ P₀).exp.ennreal_ofReal) (fun _ => hDensity) n (hAdapted n),
      ← setLIntegral_const]
    apply setLIntegral_congr_fun_ae (hMeasurable n)
    filter_upwards [hBoundary] with ω hω hMem
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos (llr P₁ P₀ (ω i))).le),
      ← Real.exp_sum]
    exact congrArg (fun t => ENNReal.ofReal (Real.exp t)) (hω n hMem.1 hMem.2)
  change ν.real {ω | ∃ n, ω ∈ E n} = Real.exp c * μ.real {ω | ∃ n, ω ∈ E n}
  have hUnion : ν (⋃ n, E n) = ENNReal.ofReal (Real.exp c) * μ (⋃ n, E n) := by
    rw [measure_iUnion hDisjoint hMeasurable, measure_iUnion hDisjoint hMeasurable,
      ← ENNReal.tsum_mul_left]
    exact tsum_congr hSlice
  simpa only [Set.ofPred_exists, Set.ofPred_mem_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg c), ← measureReal_def] using
    congrArg ENNReal.toReal hUnion

end Helpers

-- Keep the original hypothesis names, including the binders in the zero-overshoot clause.
set_option linter.unusedVariables false in
/-- Wald's SPRT error-rate threshold bounds for distinct mutually absolutely continuous
probability laws, with log-boundaries `a < 0 < b` and almost-sure termination under both laws.
Here the observations are i.i.d., as in `sprtTime`; terminal-event probabilities use the
infinite product observation laws. The acceptance events include finite stopping.
For Type I and Type II errors `α, β ∈ (0, 1)`, the bounds hold in both error-probability and
reciprocal-threshold form, and `α + β < 1`. If the stopped log-likelihood equals one of the
two boundaries almost surely under each law, both bounds are equalities and the boundaries
are the stated logarithms. This is the exact zero-overshoot case; no limiting process is assumed.

Sources: A. Wald, "Sequential tests of statistical hypotheses", Annals of Mathematical
Statistics 16(2) (1945), 117–186, §3, https://doi.org/10.1214/aoms/1177731118;
R. Bogacz, E. Brown, J. Moehlis, P. Holmes and J. D. Cohen, "The physics of optimal decision
making: a formal analysis of models of performance in two-alternative forced-choice tasks",
Psychological Review 113(4) (2006), 700–765, Appendix A, "Thresholds for the SPRT",
Eqs. (A7)–(A9), https://doi.org/10.1037/0033-295X.113.4.700. -/
public theorem sprt_errorRate_threshold_bounds
    {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hDistinct : P₀ ≠ P₁) (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (hFinite₀ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤)
    (hFinite₁ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₁),
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤)
    (α β : ℝ)
    (hα : α = (Measure.infinitePi (fun _ : ℕ => P₀)).real
      (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b))
    (hβ : β = (Measure.infinitePi (fun _ : ℕ => P₁)).real
      (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b))
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    α ≤ Real.exp (-b) * (1 - β) ∧
    β ≤ Real.exp a * (1 - α) ∧
    Real.exp b ≤ (1 - β) / α ∧
    β / (1 - α) ≤ Real.exp a ∧
    α + β < 1 ∧
    (∀ (hZero₀ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
        ∀ n : ℕ, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = (n : WithTop ℕ) →
          llrSum P₀ P₁ h₁₀ h₀₁ n ω = a ∨ llrSum P₀ P₁ h₁₀ h₀₁ n ω = b)
      (hZero₁ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₁),
        ∀ n : ℕ, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = (n : WithTop ℕ) →
          llrSum P₀ P₁ h₁₀ h₀₁ n ω = a ∨ llrSum P₀ P₁ h₁₀ h₀₁ n ω = b),
      α = Real.exp (-b) * (1 - β) ∧
      β = Real.exp a * (1 - α) ∧
      b = Real.log ((1 - β) / α) ∧
      a = Real.log (β / (1 - α)))
    := by
  have hNull := accept_probabilities_add h₁₀ h₀₁ a b
    (Measure.infinitePi (fun _ : ℕ => P₀)) (ha.trans hb) hFinite₀
  have hAlt := accept_probabilities_add h₁₀ h₀₁ a b
    (Measure.infinitePi (fun _ : ℕ => P₁)) (ha.trans hb) hFinite₁
  have hNullZero : (Measure.infinitePi (fun _ : ℕ => P₀)).real
      (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) = 1 - α := by linarith
  have hAltOne : (Measure.infinitePi (fun _ : ℕ => P₁)).real
      (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b) = 1 - β := by linarith
  have hUpper : Real.exp b * α ≤ 1 - β := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg b),
      ← measureReal_def, ← hα, hAltOne] using ENNReal.toReal_mono (measure_ne_top _ _)
        (sprt_acceptOne_ge h₁₀ h₀₁ a b)
  have hLower : β ≤ Real.exp a * (1 - α) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (sprt_acceptZero_le h₁₀ h₀₁ a b)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg a),
      ← measureReal_def, ← hβ, hNullZero] using h
  refine ⟨?_, hLower, (le_div_iff₀ hα₀).2 hUpper,
    (div_le_iff₀ (sub_pos.mpr hα₁)).2 hLower, ?_, ?_⟩
  · rw [Real.exp_neg, ← div_eq_inv_mul]
    exact (le_div_iff₀ (Real.exp_pos b)).2 (by simpa only [mul_comm] using hUpper)
  · have hbExp : 1 < Real.exp b := Real.one_lt_exp_iff.mpr hb
    have hlt : α < Real.exp b * α := by simpa using mul_lt_mul_of_pos_right hbExp hα₀
    linarith
  · intro hZero₀ _hZero₁
    have hUpperEq : 1 - β = Real.exp b * α := by
      rw [hα, ← hAltOne]
      apply stopped_probability_eq h₁₀ h₀₁ a b measurableSet_Ici b
      filter_upwards [hZero₀] with ω hω n hn hAbove
      exact (hω n hn).resolve_left fun h => (ha.trans hb).not_ge (h ▸ hAbove)
    have hLowerEq : β = Real.exp a * (1 - α) := by
      rw [hβ, ← hNullZero]
      apply stopped_probability_eq h₁₀ h₀₁ a b measurableSet_Iic a
      filter_upwards [hZero₀] with ω hω n hn hBelow
      exact (hω n hn).resolve_right fun h => (ha.trans hb).not_ge (h ▸ hBelow)
    have hbEq : (1 - β) / α = Real.exp b := (div_eq_iff hα₀.ne').2 hUpperEq
    have haEq : β / (1 - α) = Real.exp a :=
      (div_eq_iff (sub_pos.mpr hα₁).ne').2 hLowerEq
    refine ⟨?_, hLowerEq, by rw [hbEq, Real.log_exp], by rw [haEq, Real.log_exp]⟩
    rw [Real.exp_neg, ← div_eq_inv_mul]
    exact (eq_div_iff (Real.exp_pos b).ne').2 (by simpa only [mul_comm] using hUpperEq.symm)

end WantedExt.Biology.WaldErrorRateThresholdBoundsWanted
