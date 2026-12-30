/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SwitchedReplicatorMarkov
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The generator of the switched two-type replicator–mutator process

Freeze the frequency but not the regime. The resulting expectation is given by the
transition matrix. For positive switching rates the first holding time is positive
almost surely. In the remaining difference quotient, the uniform displacement estimate
permits integration of the right derivative.
-/

open Set ProbabilityTheory MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace Domains.Biology.Dynamics.SwitchedReplicatorMutator

noncomputable section

variable {b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x : ℝ} {i : Fin 2}

private theorem chain_deriv (a b : ℝ) (i : Fin 2) (v : Fin 2 → ℝ) :
    HasDerivAt (fun t => ∑ j, ctmcTransition (rateMatrix a b) t i j * v j)
      (![a, b] i * (v (swapRegime i) - v i)) 0 := by
  let Q := rateMatrix a b
  have hd (j : Fin 2) : HasDerivAt (fun t => ctmcTransition Q t i j) (Q i j) 0 := by
    have h := hasDerivAt_ctmcTransition_backward Q 0
    rw [ctmcTransition_zero, mul_one] at h
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j
  simp only [Fin.sum_univ_two]
  convert ((hd 0).mul_const (v 0)).add ((hd 1).mul_const (v 1)) using 1
  fin_cases i <;> simp [Q, rateMatrix, swapRegime] <;> ring

private theorem frozen (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (i : Fin 2) (v : Fin 2 → ℝ) :
    HasDerivWithinAt (fun t => ∫ ω, v (regime q₁₂ q₂₁ i ω t) ∂switchingMeasure q₁₂ q₂₁)
      (![q₁₂, q₂₁] i * (v (swapRegime i) - v i)) (Ici 0) 0 := by
  have : Fact (0 < q₁₂) := ⟨h₁⟩
  have : Fact (0 < q₂₁) := ⟨h₂⟩
  have he (t : ℝ) (ht : 0 ≤ t) : (∫ ω, v (regime q₁₂ q₂₁ i ω t) ∂switchingMeasure q₁₂ q₂₁) =
      ∑ j, ctmcTransition (rateMatrix q₁₂ q₂₁) t i j * v j := by
    let A := fun j => {ω | regime q₁₂ q₂₁ i ω t = j}
    have hm (j) : MeasurableSet (A j) :=
      measurableSet_eq_fun (measurable_ctmcPath i _) measurable_const
    have hA (j) : (switchingMeasure q₁₂ q₂₁).real (A j) =
        ctmcTransition (rateMatrix q₁₂ q₂₁) t i j := by
      have he := (isRateMatrix_rateMatrix h₁.le h₂.le).ctmcInputMeasure_real_ctmcPath_eq
        i j t.toNNReal
      rw [Real.coe_toNNReal _ ht] at he
      rw [switchingMeasure, dite_eq_left ⟨h₁.le, h₂.le⟩]
      exact he
    have hv : (fun ω => v (regime q₁₂ q₂₁ i ω t)) =
        fun ω => ∑ j, (A j).indicator (fun _ => v j) ω := by
      funext ω
      simp [A, indicator, eq_comm]
    rw [hv, integral_finsetSum _ (fun j _ => (integrable_const (v j)).indicator (hm j))]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_indicator_const _ (hm j), hA, smul_eq_mul]
  exact (chain_deriv q₁₂ q₂₁ i v).hasDerivWithinAt.congr he (he 0 le_rfl)

private theorem test_bound (V : Fin 2 → ℝ → ℝ)
    (hv : ∀ j, ContinuousOn (V j) (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ y ∈ Icc (0 : ℝ) 1, ‖V j y‖ ≤ C := by
  obtain ⟨A, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv 0)
  obtain ⟨B, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv 1)
  refine ⟨max A B, le_max_of_le_left ((norm_nonneg _).trans (ha 0 ⟨le_rfl, zero_le_one⟩)), ?_⟩
  intro j y hy
  fin_cases j
  · exact le_max_of_le_left (ha _ hy)
  · exact le_max_of_le_right (hb _ hy)

private theorem test_measurable (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2)
    (V : Fin 2 → ℝ → ℝ) (hv : ∀ k, ContDiffOn ℝ 2 (V k) (Icc 0 1)) {t : ℝ} (ht : 0 ≤ t) :
    AEStronglyMeasurable (fun ω => V (regime q₁₂ q₂₁ i ω t)
      (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t)) (switchingMeasure q₁₂ q₂₁) ∧
    AEStronglyMeasurable (fun ω => V (regime q₁₂ q₂₁ i ω t) x) (switchingMeasure q₁₂ q₂₁) := by
  let W := fun p : ℝ × Fin 2 => (Icc (0 : ℝ) 1).piecewise (V p.2) (fun _ => 0) p.1
  have hw : Measurable W := measurable_from_prod_countable_left fun j =>
    (hv j).continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_Icc
  have hp := pair_aemeasurable (b₁ := b₁) (b₂ := b₂) hm hn h₁ h₂ hx i t.toNNReal
  rw [Real.coe_toNNReal _ ht] at hp
  constructor
  · refine (hw.comp_aemeasurable hp).aestronglyMeasurable.congr ?_
    filter_upwards [ae_isGoodPath h₁ h₂ i] with ω hω
    have hy := (hω.start (b₁ := b₁) (b₂ := b₂) h₁ h₂ hm hn hx).1 t ht
    simp only [W, Function.comp_apply, piecewise_eq_of_mem _ _ _ hy]
  · exact ((measurable_of_finite (fun j => V j x)).comp_aemeasurable hp.snd).aestronglyMeasurable

private theorem drift_limit (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2)
    (V : Fin 2 → ℝ → ℝ) (hv : ∀ k, ContDiffOn ℝ 2 (V k) (Icc 0 1)) :
    let P := switchingMeasure q₁₂ q₂₁
    let X := switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i
    let R := regime q₁₂ q₂₁ i
    HasDerivWithinAt (fun t => ∫ ω, V (R ω t) (X ω t) - V (R ω t) x ∂P)
      (derivWithin (V i) (Icc 0 1) x * field b₁ b₂ (![μ₁, μ₂] i) x) (Ici 0) 0 := by
  intro P X R
  have : Fact (0 < q₁₂) := ⟨h₁⟩
  have : Fact (0 < q₂₁) := ⟨h₂⟩
  have hμ : ![μ₁, μ₂] i ∈ Icc (0 : ℝ) 1 := by
    fin_cases i
    · exact hm
    · exact hn
  let A := fun t ω => (V (R ω t) (X ω t) - V (R ω t) x) / t
  let d := derivWithin (V i) (Icc 0 1) x * field b₁ b₂ (![μ₁, μ₂] i) x
  have hzero : (∫ ω, V (R ω 0) (X ω 0) - V (R ω 0) x ∂P) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_isGoodPath h₁ h₂ i] with ω hω
    have he := (hω.start (b₁ := b₁) (b₂ := b₂) h₁ h₂ hm hn hx).2.1.self_of_nhdsWithin
      (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    simp [X, he.2, flow_zero hμ hx]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun t => A t ω) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    filter_upwards [ae_isGoodPath h₁ h₂ i] with ω hω
    obtain ⟨_, hi, hd⟩ := hω.start (b₁ := b₁) (b₂ := b₂) h₁ h₂ hm hn hx
    let f := flow b₁ b₂ (![μ₁, μ₂] i) x
    have h0 : f 0 = x := flow_zero hμ hx
    have htest : HasDerivWithinAt (V i) (derivWithin (V i) (Icc 0 1) x) (Icc 0 1) (f 0) := by
      rw [h0]
      exact ((hv i).differentiableOn (by decide) x hx).hasDerivWithinAt
    have hcomp := htest.comp 0 hd.hasDerivWithinAt
      (show MapsTo f (Ici 0) (Icc 0 1) from fun _ hu => flow_mem hμ hx hu)
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hcomp
    apply hcomp.congr'
    filter_upwards [hi.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with t ht
    simp only [A, X, R, ht.1, ht.2, slope_def_field, Function.comp_apply, h0, sub_zero]
    rfl
  obtain ⟨L, hL, hder⟩ := test_bound (fun j => derivWithin (V j) (Icc 0 1))
    (fun j => (hv j).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num))
  obtain ⟨B, _, hb⟩ := displacement b₁ b₂ hm hn
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P, ‖A t ω‖ ≤ L * B := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    filter_upwards [ae_isGoodPath h₁ h₂ i] with ω hω
    have hy := (hω.start (b₁ := b₁) (b₂ := b₂) h₁ h₂ hm hn hx).1 t ht.le
    have he := Convex.norm_image_sub_le_of_norm_derivWithin_le
      ((hv (R ω t)).differentiableOn (by decide)) (hder (R ω t)) (convex_Icc ..) hx hy
    unfold A
    rw [norm_div, Real.norm_of_nonneg ht.le, div_le_iff₀ ht, mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (hb q₁₂ q₂₁ h₁ h₂ x hx i ω hω t ht.le) hL)
  have hmeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (A t) P := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have hm' := test_measurable (b₁ := b₁) (b₂ := b₂) hm hn h₁ h₂ hx i V hv ht.le
    exact ((hm'.1.sub hm'.2).aemeasurable.div_const t).aestronglyMeasurable
  have hc := tendsto_integral_filter_of_dominated_convergence (μ := P) (F := A)
    (f := fun _ => d) (fun _ => L * B) hmeas hbound (integrable_const _) hlim
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have he : (∫ _ω, d ∂P) = d := by simp [P]
  rw [he] at hc
  apply hc.congr'
  exact Eventually.of_forall fun t => by
    rw [slope_def_field, hzero, sub_zero, sub_zero]
    exact integral_div _ _

private theorem generator (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2)
    (V : Fin 2 → ℝ → ℝ) (hv : ∀ k, ContDiffOn ℝ 2 (V k) (Icc 0 1)) :
    HasDerivWithinAt (fun t => ∫ ω, V (regime q₁₂ q₂₁ i ω t)
      (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t) ∂switchingMeasure q₁₂ q₂₁)
      (derivWithin (V i) (Icc 0 1) x * field b₁ b₂ (![μ₁, μ₂] i) x +
        ![q₁₂, q₂₁] i * (V (swapRegime i) x - V i x)) (Ici 0) 0 := by
  have : Fact (0 < q₁₂) := ⟨h₁⟩
  have : Fact (0 < q₂₁) := ⟨h₂⟩
  have he (t : ℝ) (ht : 0 ≤ t) := test_measurable (b₁ := b₁) (b₂ := b₂) hm hn h₁ h₂ hx i V hv ht
  obtain ⟨C, _, hc⟩ := test_bound V (fun j => (hv j).continuousOn)
  let X := switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i
  let R := regime q₁₂ q₂₁ i
  let P := switchingMeasure q₁₂ q₂₁
  have eq (t : ℝ) (ht : 0 ≤ t) : (∫ ω, V (R ω t) (X ω t) ∂P) =
      (∫ ω, V (R ω t) (X ω t) - V (R ω t) x ∂P) + ∫ ω, V (R ω t) x ∂P := by
    have hfirst : Integrable (fun ω => V (R ω t) (X ω t)) P := by
      apply Integrable.of_bound (he t ht).1 C
      filter_upwards [ae_isGoodPath h₁ h₂ i] with ω hw
      exact hc _ _ ((hw.start h₁ h₂ hm hn hx).1 t ht)
    have hsecond : Integrable (fun ω => V (R ω t) x) P :=
      Integrable.of_bound (he t ht).2 C (Eventually.of_forall fun _ => hc _ _ hx)
    rw [integral_sub hfirst hsecond, sub_add_cancel]
  exact ((drift_limit hm hn h₁ h₂ hx i V hv).add
    (frozen h₁ h₂ i (fun j => V j x))).congr eq (eq 0 le_rfl)

end

/-- **Joint Markov property and generator of the switched two-type replicator–mutator process.**
Take payoffs `b₁,b₂ ∈ [0,1)`, mutation rates `0 ≤ μ₁ < μ₂ ≤ 1` and positive switching rates
`q₁₂,q₂₁`. At every nonnegative time, the probability of any measurable set of pairs is
measurable in the starting state in `[0,1] × Fin 2`. From each such state the pair is almost
everywhere measurable at each such time. For deterministic `s,t ≥ 0`, the probability of
any measurable event of the history stopped at `s` together with a measurable state event at
`s+t` is the integral over that history event of the probability from the current pair after
another `t` units of time. For tests twice continuously differentiable in the frequency on
`[0,1]` in each regime, the right derivative at zero of the expected test value is the
within derivative times the drift plus the switching rate times the change of test value
when only the regime changes.

The separate recurrence and transience results under `IsFixedPointConfig` are
`boundary_repulsion`, `invariant_recurrent`, `transient_of_lt`, `positive_recurrent_of_lt`
and `symmetric_payoffs`. The process assertions here need no fixed-point assumptions.
The payoff bounds specify the coordination game. The proof works for arbitrary real
payoffs because the flow stays in `[0,1]` for any such payoffs.

Source: derived here from the switched path construction in `SwitchedReplicatorMutator`
and the fixed-time chain restart law `IsRateMatrix.ctmcInputMeasure_real_ctmcPath_add`. -/
public theorem switched_process_markov_and_generator (b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ : ℝ)
    (_hb₁ : b₁ ∈ Ico (0 : ℝ) 1) (_hb₂ : b₂ ∈ Ico (0 : ℝ) 1)
    (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ < μ₂) (hμ₂ : μ₂ ≤ 1)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) :
    let P := switchingMeasure q₁₂ q₂₁
    let Y := fun (y : ℝ × Fin 2) ω (t : ℝ) =>
      (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ y.1 y.2 ω t, regime q₁₂ q₂₁ y.2 ω t)
    (∀ t : ℝ≥0, ∀ D : Set (ℝ × Fin 2), MeasurableSet D →
      Measurable (fun y : Icc (0 : ℝ) 1 × Fin 2 => P {ω | Y (y.1.val, y.2) ω t ∈ D})) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2,
      (∀ t : ℝ≥0, AEMeasurable (fun ω => Y (x, i) ω t) P) ∧
      (∀ s t : ℝ≥0, ∀ A : Set (ℝ≥0 → ℝ × Fin 2), MeasurableSet A →
        ∀ D : Set (ℝ × Fin 2), MeasurableSet D →
        let H := {ω | (fun u : ℝ≥0 => Y (x, i) ω (min u s)) ∈ A}
        P {ω | ω ∈ H ∧ Y (x, i) ω (s + t : ℝ≥0) ∈ D} =
          ∫⁻ ω in H, P {η | Y (Y (x, i) ω s) η t ∈ D} ∂P) ∧
      ∀ V : Fin 2 → ℝ → ℝ, (∀ k, ContDiffOn ℝ 2 (V k) (Icc 0 1)) →
        HasDerivWithinAt (fun t : ℝ => ∫ ω, V (Y (x, i) ω t).2 (Y (x, i) ω t).1 ∂P)
          (derivWithin (V i) (Icc 0 1) x * field b₁ b₂ (![μ₁, μ₂] i) x +
            ![q₁₂, q₂₁] i * (V (swapRegime i) x - V i x)) (Ici 0) 0 := by
  have hm : μ₁ ∈ Icc (0 : ℝ) 1 := ⟨hμ₁, hμ.le.trans hμ₂⟩
  have hn : μ₂ ∈ Icc (0 : ℝ) 1 := ⟨hμ₁.trans hμ.le, hμ₂⟩
  exact ⟨transition_measurable hm hn h₁ h₂, fun x hx i =>
    ⟨pair_aemeasurable hm hn h₁ h₂ hx i, history_markov hm hn h₁ h₂ hx i,
      generator hm hn h₁ h₂ hx i⟩⟩

end Domains.Biology.Dynamics.SwitchedReplicatorMutator
