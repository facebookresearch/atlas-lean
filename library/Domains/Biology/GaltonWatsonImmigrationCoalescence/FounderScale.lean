/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.CriticalYaglom
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Single-founder asymptotics on the population time scale

For critical offspring with positive finite variance, a family of age `m n` is normalized by
`n`. When `m n / n` tends to a positive constant, the module gives the limit of `n` times the
expectation of any bounded continuous test of that size which vanishes at zero.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory Filter Topology Set MathlibExt.Probability.GaltonWatson
open scoped ProbabilityTheory ENNReal BoundedContinuousFunction

private theorem scaled_laws {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {c : ℕ → ℝ} {u : ℝ} (hμ : Tendsto μ atTop (𝓝 ν)) (hc : Tendsto c atTop (𝓝 u))
    (f : ℝ →ᵇ ℝ) : Tendsto (fun n => ∫ y, f (c n * y) ∂(μ n : Measure ℝ)) atTop
      (𝓝 (∫ y, f (u * y) ∂(ν : Measure ℝ))) := by
  let g : ℝ × ℝ →ᵇ ℝ := f.compContinuous ⟨fun z => z.1 * z.2, by fun_prop⟩
  have hδ := continuous_diracProba.continuousAt.tendsto.comp hc
  have ht := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hδ.prodMk_nhds hμ)
  have hv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 ht g
  have he (a : ℝ) (ρ : ProbabilityMeasure ℝ) :
      (∫ z, g z ∂((diracProba a).prod ρ : Measure (ℝ × ℝ))) =
      ∫ y, f (a * y) ∂(ρ : Measure ℝ) := by
    change (∫ z, g z ∂(Measure.dirac a).prod (ρ : Measure ℝ)) = _
    rw [integral_prod _ (g.integrable _), integral_dirac]
    rfl
  simpa only [Function.comp_apply, he] using hv

private theorem remove_zero (μ : Measure ℕ) (hp : 0 < μ.real (Ioi 0))
    (g : ℕ → ℝ) (hg : Integrable g μ) (h0 : g 0 = 0) :
    (∫ k, g k ∂μ) = μ.real (Ioi 0) * ∫ k, g k ∂μ[|Ioi 0] := by
  have h := integral_add_compl (measurableSet_singleton (0 : ℕ)) hg
  have he : ({0} : Set ℕ)ᶜ = Ioi 0 := by ext i; simp [Nat.pos_iff_ne_zero]
  rw [integral_singleton, h0, smul_zero, zero_add, he] at h
  rw [← h, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change _ = μ.real (Ioi 0) * ((μ.real (Ioi 0))⁻¹ * _)
  rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

/-- For a bounded continuous test vanishing at zero, `n` times the unconditioned test
expectation for one founder of age `m n` converges when `m n / n → u > 0`. -/
public theorem tendsto_founder_scaled_test (p : Measure ℕ) [IsProbabilityMeasure p]
    (hc : (∫ k : ℕ, (k : ℝ) ∂p) = 1) (hv : 0 < Var[fun k : ℕ => (k : ℝ); p])
    {m : ℕ → ℕ} {u : ℝ} (hu : 0 < u) (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 u))
    (f : ℝ →ᵇ ℝ) (hf : f 0 = 0) :
    Tendsto (fun n : ℕ => n * ∫ k : ℕ, f (k / (n : ℝ)) ∂law p (m n)) atTop
      (𝓝 ((2 / Var[fun k : ℕ => (k : ℝ); p] / u) * ∫ x, f (u * x) ∂expMeasure
        (2 / Var[fun k : ℕ => (k : ℝ); p]))) := by
  let r := 2 / Var[fun k : ℕ => (k : ℝ); p]
  let Q (j : ℕ) := (law p j)[|Ioi 0]
  obtain ⟨hpos, hsurv⟩ := critical_survival_asymptotic p hc hv
  have hQ (j : ℕ) : IsProbabilityMeasure (Q j) := cond_isProbabilityMeasure (by
    intro h; simpa [measureReal_def, h] using hpos j)
  have hE : IsProbabilityMeasure (expMeasure r) :=
    isProbabilityMeasure_expMeasure (div_pos (by norm_num) hv)
  have hy : TendstoInDistribution (fun (n k : ℕ) => (k : ℝ) / n) atTop id Q (expMeasure r) :=
    critical_yaglom p hc hv
  have ht : Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (hm.pos_mul_atTop hu tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have ht' := scaled_laws (hy.tendsto.comp ht) hm f
  have hcond : Tendsto (fun n : ℕ => ∫ k : ℕ, f ((k : ℝ) / n) ∂Q (m n)) atTop
      (𝓝 (∫ x, f (u * x) ∂expMeasure r)) := by
    change Tendsto (fun n : ℕ => ∫ y, f ((m n / (n : ℝ)) * y)
        ∂(Q (m n)).map (fun k : ℕ => (k : ℝ) / (m n)))
      atTop (𝓝 (∫ x, f (u * x) ∂(expMeasure r).map id)) at ht'
    rw [Measure.map_id] at ht'
    apply ht'.congr'
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    rw [integral_map measurable_from_nat.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    exact ae_of_all _ fun k => congrArg f (by field_simp [Nat.cast_ne_zero.mpr hn.ne'])
  apply (((hsurv.comp ht).div hm hu.ne').mul hcond).congr'
  filter_upwards [ht.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hmn hn
  have hi : Integrable (fun k : ℕ => f ((k : ℝ) / n)) (law p (m n)) :=
    Integrable.of_bound measurable_from_nat.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  rw [remove_zero _ (hpos (m n)) _ hi (by simpa using hf)]
  change (m n * _ / ((m n : ℝ) / n)) * _ = _
  field_simp [Nat.cast_ne_zero.mpr hmn.ne', Nat.cast_ne_zero.mpr hn.ne']
  rfl

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
