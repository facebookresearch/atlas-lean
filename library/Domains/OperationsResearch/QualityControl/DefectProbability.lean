/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.OperationsResearch.QualityControl.ProcessCapability
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Population capability and the probability of a defect

The specification interval is closed: observations equal to either limit pass. The bound
uses the nearer limit, not half the width of the interval.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OperationsResearch.QualityControl

/-- **Distribution-free bound for the defect probability.** For a square-integrable measurement
with mean $\mu$ and standard deviation $\sigma>0$, suppose $C_{pk}>0$ for limits $L,U$. Then
$L<\mu<U$, and every defect has $|X-\mu|>3\sigma C_{pk}$. Its probability satisfies
$P(X<L\text{ or }X>U)\le 1/(9C_{pk}^2)$.

Sources:
- NIST/SEMATECH, *e-Handbook of Statistical Methods*, [§6.1.6](https://www.itl.nist.gov/div898/handbook/pmc/section1/pmc16.htm),
  for the population index in the normal-process setting; the bound here does not assume normality.
- Durrett, *Probability: Theory and Examples*, 5th ed., [§1.6, (1.6.1), p. 30](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=38),
  for the second-moment inequality, applied here to the centered measurement. -/
public theorem processCapability_defect_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (L U : ℝ) :
    let m := ∫ ω, X ω ∂P
    let σ := populationSD P X
    let C := (processCapabilityIndices L U m σ).2
    0 < σ → 0 < C → L < m ∧ m < U ∧
      (∀ ω, X ω < L ∨ U < X ω → 3 * σ * C < |X ω - m|) ∧
      P.real {ω | X ω < L ∨ U < X ω} ≤ 1 / (9 * C ^ 2) := by
  intro m σ C hσ hC
  have hd : 0 < 3 * σ := by positivity
  have hrad : 3 * σ * C = min (U - m) (m - L) := by
    change _ * min (_ / _) (_ / _) = _
    rw [min_div_div_right hd.le]; field_simp
  have hr : 0 < 3 * σ * C := mul_pos hd hC
  have hL := hrad.le.trans (min_le_right _ _)
  have hU := hrad.le.trans (min_le_left _ _)
  have hsub (ω) (h : X ω < L ∨ U < X ω) : 3 * σ * C < |X ω - m| := by
    rcases h with h | h
    · linarith [neg_le_abs (X ω - m)]
    · linarith [le_abs_self (X ω - m)]
  refine ⟨by linarith, by linarith, hsub, ?_⟩
  have he := (measure_mono (show {ω | X ω < L ∨ U < X ω} ⊆ {ω | 3 * σ * C ≤ |X ω - m|} from
    fun ω h ↦ (hsub ω h).le)).trans (meas_ge_le_variance_div_sq hX hr)
  have hv : σ ^ 2 = variance X P := Real.sq_sqrt (variance_nonneg _ _)
  have heq : variance X P / (3 * σ * C) ^ 2 = 1 / (9 * C ^ 2) := by
    rw [← hv]; field_simp [hσ.ne', hC.ne']; ring
  rw [heq] at he
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) he

private lemma int_atom (f : ℝ → ℝ) (x : ℝ) (c : ℝ≥0) : Integrable f (c • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure_nnreal

/-- **Equal capability indices need not give equal defect probabilities.** For limits $[7,13]$,
the law with masses $1/32,15/16,1/32$ at $6,10,14$ and the uniform law on $\{9,11\}$ both
have mean $10$, variance $1$, and $C_p=C_{pk}=1$. Their defect probabilities are $1/16$ and $0$.

Source: NIST/SEMATECH, *e-Handbook of Statistical Methods*, [§6.1.6](https://www.itl.nist.gov/div898/handbook/pmc/section1/pmc16.htm),
for the population indices and its centered-normal reject-rate table, not the two discrete laws. -/
public theorem processCapability_equal_indices_distinct_defects :
    let P : Measure ℝ := (1 / 32 : ℝ≥0) • Measure.dirac 6 + (15 / 16 : ℝ≥0) • Measure.dirac 10 +
      (1 / 32 : ℝ≥0) • Measure.dirac 14
    let Q : Measure ℝ := (1 / 2 : ℝ≥0) • Measure.dirac 9 + (1 / 2 : ℝ≥0) • Measure.dirac 11
    let S := {x : ℝ | x < 7 ∨ 13 < x}
    (∀ ν ∈ ({P, Q} : Set (Measure ℝ)), IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧
      (∫ x, x ∂ν) = 10 ∧ variance id ν = 1 ∧
      processCapabilityIndices 7 13 (∫ x, x ∂ν) (populationSD ν id) = (1, 1)) ∧
      P.real S = 1 / 16 ∧ Q.real S = 0 := by
  intro P Q S
  have hiP (f : ℝ → ℝ) : (∫ x, f x ∂P) =
      (1 / 32 : ℝ) * f 6 + (15 / 16 : ℝ) * f 10 + (1 / 32 : ℝ) * f 14 := by
    dsimp only [P]
    rw [integral_add_measure ((int_atom ..).add_measure (int_atom ..)) (int_atom ..),
      integral_add_measure (int_atom ..) (int_atom ..)]
    simp [integral_smul_nnreal_measure, NNReal.smul_def]
  have hiQ (f : ℝ → ℝ) : (∫ x, f x ∂Q) = (1 / 2 : ℝ) * f 9 + (1 / 2 : ℝ) * f 11 := by
    dsimp only [Q]; rw [integral_add_measure (int_atom ..) (int_atom ..)]
    simp [integral_smul_nnreal_measure, NNReal.smul_def]
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
      mul_one, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1 / 32 : ℝ≥0) + 15 / 16 + 1 / 32 = 1)⟩
  have hQ : IsProbabilityMeasure Q := ⟨by
    simp only [Q, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
      mul_one, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)⟩
  have hmP : (∫ x, x ∂P) = 10 := by rw [hiP]; norm_num
  have hmQ : (∫ x, x ∂Q) = 10 := by rw [hiQ]; norm_num
  have hvP : variance id P = 1 := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq, hmP]; rw [hiP]; norm_num
  have hvQ : variance id Q = 1 := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq, hmQ]; rw [hiQ]; norm_num
  constructor
  · intro ν hν
    rcases (show ν = P ∨ ν = Q from hν) with rfl | rfl
    · refine ⟨hP, (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 ?_,
        hmP, hvP, ?_⟩
      · exact ((int_atom ..).add_measure (int_atom ..)).add_measure (int_atom ..)
      · norm_num [processCapabilityIndices, populationSD, hmP, hvP]
    · refine ⟨hQ, (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 ?_,
        hmQ, hvQ, ?_⟩
      · exact (int_atom ..).add_measure (int_atom ..)
      · norm_num [processCapabilityIndices, populationSD, hmQ, hvQ]
  · constructor <;> norm_num [P, Q, measureReal_add_apply, Measure.dirac_real_apply,
      Set.indicator_apply, S]

end OperationsResearch.QualityControl
