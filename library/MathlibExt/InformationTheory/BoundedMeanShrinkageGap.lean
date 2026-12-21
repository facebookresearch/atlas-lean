/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.HasLaw
import MathlibExt.Probability.MonteCarloRate
import MathlibExt.Probability.Statistics.EstimationRisk
import MathlibExt.Probability.Statistics.Measurement.AffineLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact shrinkage risk for estimating a mean on the unit interval
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
open MathlibExt.Probability.Statistics.EstimationRisk

namespace InformationTheory

/-- **Exact risk and equality cases for shrinkage of a bounded sample mean.**

Take $n>0$ independent observations from the same law on $[0,1]$. Write $m$
for the population mean and $r=\sqrt n$. The estimator $(r\bar X+1/2)/(1+r)$
has squared risk $(1/4-\mathbb E[X(1-X)])/(1+r)^2$. Its risk is at most
$1/(4(1+r)^2)$, with equality exactly when $X$ belongs to $\{0,1\}$ almost surely.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.11(b), p. 666, asks for the minimax mean-estimation risk and
points to VI.7(e), (VI.13), p. 663, for the shrinkage upper bound. The exact law-dependent
risk and its equality case are proved here, not a lower bound over all estimators.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem bounded_mean_shrinkage_gap {n : ℕ} (hn : 0 < n)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1) :
    let r := Real.sqrt (n : ℝ)
    let m := ∫ x : ℝ, x ∂ν
    let D := ∫ x : ℝ, x * (1 - x) ∂ν
    let P := Measure.pi fun _ : Fin n => ν
    let G := fun x : Fin n → ℝ => (∑ i, x i) / (n : ℝ)
    let T := fun x => (r / (1 + r)) * G x + (1 / 2 : ℝ) / (1 + r)
    let R := ∫ x, (T x - m) ^ 2 ∂P
    R = (1 / 4 - D) / (1 + r) ^ 2 ∧
      R ≤ 1 / (4 * (1 + r) ^ 2) ∧
      (R = 1 / (4 * (1 + r) ^ 2) ↔ ∀ᵐ x ∂ν, x = 0 ∨ x = 1) := by
  classical
  intro r m D P G T R
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < r := Real.sqrt_pos.mpr hnR
  have hr2 : r ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have hd : 0 < 1 + r := by linarith
  have hd2 : 0 < (1 + r) ^ 2 := sq_pos_of_pos hd
  have h2 : MemLp (id : ℝ → ℝ) 2 ν := by
    refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [hs] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hx1 : Integrable (fun x : ℝ => x) ν := h2.integrable one_le_two
  have hx2 : Integrable (fun x : ℝ => x ^ 2) ν := h2.integrable_sq
  have hpoly : (fun x : ℝ => x * (1 - x)) = fun x => x - x ^ 2 := by
    funext x
    ring
  have hDi : Integrable (fun x : ℝ => x * (1 - x)) ν := by
    rw [hpoly]
    exact hx1.sub hx2
  have hDn : 0 ≤ᵐ[ν] (fun x : ℝ => x * (1 - x)) :=
    hs.mono fun x hx => mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hD0 : 0 ≤ D := integral_nonneg_of_ae hDn
  have hD : D = m - ∫ x : ℝ, x ^ 2 ∂ν := by
    change (∫ x : ℝ, x * (1 - x) ∂ν) = _
    rw [hpoly, integral_sub hx1 hx2]
  have hv : variance (id : ℝ → ℝ) ν = m - D - m ^ 2 := by
    have v := variance_eq_sub h2
    change variance (id : ℝ → ℝ) ν = (∫ x : ℝ, x ^ 2 ∂ν) - m ^ 2 at v
    linarith only [v, hD]
  let X := fun (i : Fin n) (x : Fin n → ℝ) => x i
  have law (i : Fin n) : HasLaw (X i) ν P :=
    (measurePreserving_eval (fun _ : Fin n => ν) i).hasLaw
  have lp (i : Fin n) : MemLp (X i) 2 P := (law i).memLp h2
  have hi : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have eg : (∫ x, G x ∂P) = m := by
    simpa only [Fintype.card_fin] using
      (MathlibExt.Probability.integral_sample_mean (X := X)
        (fun i => (lp i).integrable one_le_two)
        (fun i => (law i).integral_eq))
  have vg : variance G P = variance (id : ℝ → ℝ) ν / (n : ℝ) := by
    simpa only [Fintype.card_fin] using
      (MathlibExt.Probability.variance_sample_mean (X := X) (μ := P)
        lp hi (fun i => (law i).variance_eq))
  have g2 : MemLp G 2 P := by
    change MemLp (fun x => (∑ i : Fin n, X i x) / (n : ℝ)) 2 P
    simp only [div_eq_inv_mul]
    exact (memLp_finsetSum Finset.univ (fun i _ => lp i)).const_mul _
  have t2 : MemLp T 2 P :=
    (g2.const_mul (r / (1 + r))).add (memLp_const ((1 / 2 : ℝ) / (1 + r)))
  have et : (∫ x, T x ∂P) = (r / (1 + r)) * m + (1 / 2 : ℝ) / (1 + r) := by
    change (∫ x, (r / (1 + r)) * G x + (1 / 2 : ℝ) / (1 + r) ∂P) = _
    rw [integral_const_mul_add_const (g2.integrable one_le_two), eg]
  have vt : variance T P =
      (r / (1 + r)) ^ 2 * (variance (id : ℝ → ℝ) ν / (n : ℝ)) := by
    change variance (fun x => (r / (1 + r)) * G x + (1 / 2 : ℝ) / (1 + r)) P = _
    rw [variance_const_mul_add_const g2.aestronglyMeasurable, vg]
  have risk : R = (1 / 4 - D) / (1 + r) ^ 2 := by
    have h := meanSquaredError_eq_variance_add_sq_expectation_sub
      (μ := ⟨P, inferInstance⟩) (θ := m) t2
    change R = variance T P + ((∫ x, T x ∂P) - m) ^ 2 at h
    rw [h, vt, et, hv, ← hr2]
    field_simp [hd.ne', hr.ne']; ring
  have cap : 1 / (4 * (1 + r) ^ 2) = (1 / 4 : ℝ) / (1 + r) ^ 2 := by
    field_simp [hd.ne']
  have zero_iff : D = 0 ↔ ∀ᵐ x ∂ν, x = 0 ∨ x = 1 := by
    change (∫ x : ℝ, x * (1 - x) ∂ν) = 0 ↔ _
    rw [integral_eq_zero_iff_of_nonneg_ae hDn hDi]
    constructor
    · intro h
      filter_upwards [h] with x hx
      change x * (1 - x) = 0 at hx
      rcases mul_eq_zero.mp hx with hz | ho
      · exact Or.inl hz
      · exact Or.inr (by linarith)
    · intro h
      filter_upwards [h] with x hx
      change x * (1 - x) = 0
      rcases hx with rfl | rfl <;> norm_num
  refine ⟨risk, ?_, ?_⟩
  · rw [risk, cap]
    exact div_le_div_of_nonneg_right (by linarith only [hD0]) hd2.le
  · rw [risk, cap, ← zero_iff]
    constructor
    · intro he
      have h := congrArg (fun y : ℝ => y * (1 + r) ^ 2) he
      simp only [div_mul_cancel₀ _ hd2.ne'] at h
      linarith
    · intro he
      rw [he, sub_zero]

end InformationTheory
