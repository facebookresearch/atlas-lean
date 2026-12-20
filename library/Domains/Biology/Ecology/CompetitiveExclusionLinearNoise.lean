/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Mul

import MathlibExt.Probability.BrownianMotionExistence
import Mathlib.Tactic.Linarith
import Mathlib.Order.LiminfLimsup

/-!
# Competitive exclusion under linear environmental white noise

The module defines
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.nonnegativePopulation`,
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.populationAtInfinity`,
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.environment`,
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.correctedDrift`,
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.orientedDirection`,
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.positiveMass`,
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.minimumDensity`, and
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.IsLinearNoiseSolution`.

## Main results

* `WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.competitive_exclusion_linear_noise`
  gives the oriented corrected drift, its positive mass, and an almost-sure bound on the
  extended-real upper limit of the logarithm of the minimum species density divided by time.

## Proof

The algebraic steps are
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.positiveMass_pos_of_null`,
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.orientedDirection_properties`,
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.weighted_drift`, and
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.weighted_log_solution`.

`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.brownian_sublinear` uses time
inversion and a continuous modification. The pathwise growth bound combines
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.scalar_barrier`,
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.linear_noise_bound`,
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.drift_nonpos_above`, and
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.sublinear_log`.
Resource exhaustion supplies the drift thresholds.
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.exclusion_of_solution`
proves the result using only the logarithmic-form solution, coefficient positivity, resource
exhaustion, Brownian continuity and sublinear growth, measurability, and null-direction
hypotheses. The remaining source hypotheses are retained for faithfulness in the public theorem;
the proof does not need them. The public wrapper weakens the private result by those
source premises. Finally,
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.minimum_weighted_le` compares the
minimum with the weighted logarithmic identity, accounting for negative coordinates.

## References

A. Hening and D. H. Nguyen, "The competitive exclusion principle in stochastic
environments", Journal of Mathematical Biology 80 (2020), 1323–1351,
https://doi.org/10.1007/s00285-019-01464-y; arXiv:1810.00954v2, Definition 3.1,
equation (4.3), Theorem 4.1, and Appendix A, Theorem A.1.
-/

@[expose] public section

namespace WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal

/-- Nonnegative population vectors. -/
def nonnegativePopulation (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Population norm tending to infinity within the nonnegative orthant. -/
def populationAtInfinity (n : ℕ) : Filter (Fin n → ℝ) :=
  Filter.comap (fun x : Fin n → ℝ => ‖x‖) atTop ⊓
    Filter.principal (nonnegativePopulation n)

/-- The correlated environmental process $E = \Gamma^{\top} B$. -/
noncomputable def environment (n : ℕ) {Ω : Type*} (Γ : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ≥0 → Ω → Fin n → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ∑ k, Γ k i * B t ω k

/-- The corrected drift of a direction $c$: the weighted sum
$\sum_i c_i \left(\alpha_i + \sigma_{ii}/2\right)$ of the death rates $\alpha_i$ plus half the
diagonal entries $\sigma_{ii}$ of the matrix $\sigma$. -/
noncomputable def correctedDrift (n : ℕ) (α : Fin n → ℝ) (σ : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) : ℝ := ∑ i, c i * (α i + σ i i / 2)

/-- Orient a direction to have nonnegative corrected drift. -/
noncomputable def orientedDirection (n : ℕ) (α : Fin n → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) : Fin n → ℝ :=
  if 0 ≤ correctedDrift n α σ c then c else -c

/-- Sum of the strictly positive coordinates of a direction. -/
noncomputable def positiveMass (n : ℕ) (c : Fin n → ℝ) : ℝ := by
  classical
  exact ∑ i with 0 < c i, c i

/-- Minimum species density; the species index is nonempty. -/
noncomputable def minimumDensity (n : ℕ) [NeZero n] (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

/-- Logarithmic integral form of the linear-noise population model driven by $B$: the
process $X$ is adapted to the filtration and, almost surely, its paths are continuous,
$X(0) = x_0$, $X_i(t) > 0$ for every time $t \ge 0$ and species $i$, the drift
$s \mapsto -\alpha_i + \sum_j b_{ij} R_j(X(s)) - \sigma_{ii}/2$ is integrable on $[0, t]$
for every $t$, and
$\ln X_i(t) = \ln x_{0,i} +
\int_0^t \left(-\alpha_i + \sum_j b_{ij} R_j(X(s)) - \sigma_{ii}/2\right) ds + E_i(t) - E_i(0)$,
where $E = \Gamma^{\top} B$ is the environmental process. The definition does not require
$B$ to be a Brownian motion or $\sigma$ to equal $\Gamma^{\top} \Gamma$. -/
def IsLinearNoiseSolution (n m : ℕ) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (Γ σ : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ≥0 → Ω → Fin n → ℝ) (α : Fin n → ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    (R : Fin m → (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ)
    (X : ℝ≥0 → Ω → Fin n → ℝ) : Prop :=
  Adapted 𝓕 X ∧ ∀ᵐ ω ∂P,
    Continuous (fun t => X t ω) ∧ X 0 ω = x₀ ∧
    (∀ t i, 0 < X t ω i) ∧
    (∀ (t : ℝ≥0) (i : Fin n),
      IntervalIntegrable (fun s : ℝ =>
        -α i + (∑ j, b i j * R j (X s.toNNReal ω)) - σ i i / 2)
        volume 0 (t : ℝ)) ∧
    ∀ (t : ℝ≥0) (i : Fin n),
      Real.log (X t ω i) = Real.log (x₀ i) +
        (∫ s in (0 : ℝ)..(t : ℝ),
          -α i + (∑ j, b i j * R j (X s.toNNReal ω)) - σ i i / 2) +
        environment n Γ B t ω i - environment n Γ B 0 ω i

private theorem positiveMass_pos_of_null (n m : ℕ) (b : Matrix (Fin n) (Fin m) ℝ)
    (hrows : ∀ i, 0 < ∑ j, b i j) (c : Fin n → ℝ) (hc : c ≠ 0)
    (hnull : ∀ j, ∑ i, c i * b i j = 0) : 0 < positiveMass n c := by
  classical
  have hexists : ∃ i, 0 < c i := by
    by_contra h
    have hnonpos : ∀ i, c i ≤ 0 := fun i => le_of_not_gt (fun hi => h ⟨i, hi⟩)
    have hsum : ∑ i, c i * ∑ j, b i j = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [hnull]
    have hz := (Finset.sum_eq_zero_iff_of_nonpos
      (fun i (_ : i ∈ Finset.univ) => mul_nonpos_of_nonpos_of_nonneg
        (hnonpos i) (hrows i).le)).mp hsum
    apply hc
    exact funext fun i => (mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_right
      (ne_of_gt (hrows i))
  obtain ⟨i, hi⟩ := hexists
  exact Finset.sum_pos' (fun j hj => (Finset.mem_filter.mp hj).2.le)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hi⟩

private theorem orientedDirection_properties (n m : ℕ) (α : Fin n → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    (hrows : ∀ i, 0 < ∑ j, b i j) (c : Fin n → ℝ) (hc : c ≠ 0)
    (hnull : ∀ j, ∑ i, c i * b i j = 0) (hK : 0 < |correctedDrift n α σ c|) :
    correctedDrift n α σ (orientedDirection n α σ c) = |correctedDrift n α σ c| ∧
    0 < positiveMass n (orientedDirection n α σ c) ∧
    0 < |correctedDrift n α σ c| / positiveMass n (orientedDirection n α σ c) := by
  classical
  have hneg : correctedDrift n α σ (-c) = -correctedDrift n α σ c := by
    simp [correctedDrift, neg_mul]
  have hnullneg : ∀ j, ∑ i, (-c) i * b i j = 0 := by
    intro j
    simp [neg_mul, hnull]
  have hcneg : -c ≠ 0 := neg_ne_zero.mpr hc
  unfold orientedDirection
  split_ifs with h
  · have hmass := positiveMass_pos_of_null n m b hrows c hc hnull
    exact ⟨(abs_of_nonneg h).symm, hmass, div_pos hK hmass⟩
  · have hmass := positiveMass_pos_of_null n m b hrows (-c) hcneg hnullneg
    exact ⟨hneg.trans (abs_of_neg (lt_of_not_ge h)).symm, hmass, div_pos hK hmass⟩

private theorem weighted_drift (n m : ℕ) (α : Fin n → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    (R : Fin m → (Fin n → ℝ) → ℝ) (c x : Fin n → ℝ)
    (hnull : ∀ j, ∑ i, c i * b i j = 0) :
    (∑ i, c i * (-α i + (∑ j, b i j * R j x) - σ i i / 2)) =
      -correctedDrift n α σ c := by
  have hresource : (∑ i, c i * ∑ j, b i j * R j x) = 0 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hnull, zero_mul]
    exact Finset.sum_const_zero
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hresource, add_zero, correctedDrift, mul_neg, Finset.sum_neg_distrib]
  simp [sub_eq_add_neg, add_comm]

private theorem weighted_log_solution (n m : ℕ) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (Γ σ : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ≥0 → Ω → Fin n → ℝ) (α : Fin n → ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    (R : Fin m → (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (c : Fin n → ℝ)
    (hnull : ∀ j, ∑ i, c i * b i j = 0)
    (hsolution : IsLinearNoiseSolution n m P 𝓕 Γ σ B α b R x₀ X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∑ i, c i * Real.log (X t ω i)) = (∑ i, c i * Real.log (x₀ i)) -
        (t : ℝ) * correctedDrift n α σ c +
        (∑ i, c i * environment n Γ B t ω i) -
        ∑ i, c i * environment n Γ B 0 ω i := by
  classical
  filter_upwards [hsolution.2] with ω hω t
  have hintegral : (∑ i, c i * (∫ s in (0 : ℝ)..(t : ℝ),
      -α i + (∑ j, b i j * R j (X s.toNNReal ω)) - σ i i / 2)) =
      -(t : ℝ) * correctedDrift n α σ c := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum
      (fun i (_ : i ∈ Finset.univ) => (hω.2.2.2.1 t i).const_mul (c i))]
    simp_rw [weighted_drift n m α σ b R c _ hnull]
    simp [intervalIntegral.integral_const, neg_mul]
  simp_rw [hω.2.2.2.2 t, mul_sub, mul_add]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hintegral]
  simp [sub_eq_add_neg, neg_mul]

private theorem brownian_sublinear {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => B t ω / (t : ℝ)) atTop (𝓝 0) := by
  obtain ⟨W, _, hWcont, hWeq, hWB⟩ :=
    hB.toIsPreBrownianReal.inv.exists_isBrownianReal_modification
      (fun t => measurable_const.mul (hm _))
  let T := {t : ℝ≥0 // 0 < t}
  obtain ⟨s, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense T
  have hae : ∀ᵐ ω ∂P, ∀ t ∈ s, W t.val ω = (t.val : ℝ) * B (1 / t.val) ω := by
    let := hcount.to_subtype
    have hall : ∀ᵐ ω ∂P, ∀ t : s, W t.val.val ω =
        (t.val.val : ℝ) * B (1 / t.val.val) ω :=
      ae_all_iff.mpr fun t => hWeq t.val.val
    exact hall.mono fun ω h t ht => h ⟨t, ht⟩
  filter_upwards [hB.cont, hWB.tendsto_nhds_zero, hae] with ω hcont hzero heq
  have hC : Continuous (fun t : T => (t.val : ℝ) * B (1 / t.val) ω) := by
    have hinv : Continuous (fun t : T => (1 : ℝ≥0) / t.val) :=
      continuous_const.div continuous_subtype_val (fun t => ne_of_gt t.property)
    exact (NNReal.continuous_coe.comp continuous_subtype_val).mul (hcont.comp hinv)
  have hall : (fun t : T => W t.val ω) =
      (fun t : T => (t.val : ℝ) * B (1 / t.val) ω) :=
    Continuous.ext_on hdense ((hWcont ω).comp continuous_subtype_val) hC heq
  have hinv : Tendsto (fun t : ℝ≥0 => 1 / t) atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr
        (tendsto_id : Tendsto (fun t : ℝ≥0 => t) atTop atTop))
  apply (hzero.comp hinv).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have htinv : 0 < (1 : ℝ≥0) / t := div_pos zero_lt_one ht
  have h := congrFun hall ⟨1 / t, htinv⟩
  simpa [div_eq_mul_inv, mul_comm] using h

private theorem scalar_barrier (f e a : ℝ → ℝ) (hf : Continuous f)
    (ha : ∀ t, 0 ≤ t → IntervalIntegrable a volume 0 t)
    (hidentity : ∀ t, 0 ≤ t → f t = f 0 + (∫ s in (0 : ℝ)..t, a s) + e t - e 0)
    (L : ℝ) (hneg : ∀ t, 0 ≤ t → L < f t → a t ≤ 0)
    (t M : ℝ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (he : ∀ s ∈ Icc 0 t, |e s| ≤ M) : f t ≤ max (f 0) L + 2 * M := by
  let A := max (f 0) L
  by_cases hft : f t ≤ A
  · linarith
  have hcompact : IsCompact (Icc 0 t ∩ {s | f s ≤ A}) :=
    isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  have hnonempty : (Icc 0 t ∩ {s | f s ≤ A}).Nonempty :=
    ⟨0, ⟨⟨le_rfl, ht⟩, by change f 0 ≤ max (f 0) L; exact le_max_left _ _⟩⟩
  obtain ⟨s, hs, hmax⟩ := hcompact.exists_isMaxOn hnonempty continuous_id.continuousOn
  have hst : s ≤ t := hs.1.2
  have hs0 : 0 ≤ s := hs.1.1
  have hnegative : ∀ r ∈ Ioo s t, a r ≤ 0 := by
    intro r hr
    apply hneg r (hs0.trans hr.1.le)
    have hfr : A < f r := by
      by_contra h
      have := hmax ⟨⟨hs0.trans hr.1.le, hr.2.le⟩, le_of_not_gt h⟩
      exact (not_le_of_gt hr.1) this
    exact (le_max_right _ _).trans_lt hfr
  have hast : IntervalIntegrable a volume s t := (ha s hs0).symm.trans (ha t ht)
  have hint : (∫ r in s..t, a r) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hst hast
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume s t)
      hnegative
    simpa using h
  have hadd := intervalIntegral.integral_add_adjacent_intervals (ha s hs0) hast
  have hfs := hidentity s hs0
  have hft := hidentity t ht
  have hes := (abs_le.mp (he s hs.1)).1
  have het := (abs_le.mp (he t ⟨ht, le_rfl⟩)).2
  have hbound := hs.2
  dsimp [A] at hbound
  linarith

private theorem linear_noise_bound (e : ℝ≥0 → ℝ) (he : Continuous e)
    (hlim : Tendsto (fun t : ℝ≥0 => e t / (t : ℝ)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, |e t| ≤ C + ε * (t : ℝ) := by
  have hev : ∀ᶠ t : ℝ≥0 in atTop, |e t / (t : ℝ)| < ε :=
    (tendsto_order.mp hlim.abs).2 ε (by simpa using hε)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop (0 : ℝ≥0)))
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨le_rfl, zero_le⟩⟩ : (Icc (0 : ℝ≥0) T).Nonempty) he.abs.continuousOn
  refine ⟨|e s|, abs_nonneg _, fun t => ?_⟩
  by_cases ht : T ≤ t
  · have htpos : 0 < (t : ℝ) := (hT t ht).2
    have hbound : |e t| < ε * (t : ℝ) := by
      have h := (hT t ht).1
      rw [abs_div, abs_of_pos htpos, div_lt_iff₀ htpos] at h
      exact h
    linarith [abs_nonneg (e s)]
  · have hbound : |e t| ≤ |e s| := hmax ⟨zero_le, le_of_not_ge ht⟩
    have hnonneg : 0 ≤ ε * (t : ℝ) := mul_nonneg hε.le t.coe_nonneg
    linarith

private theorem drift_nonpos_above (n m : ℕ) (α : Fin n → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    (hb : ∀ i j, 0 ≤ b i j) (hrows : ∀ i, 0 < ∑ j, b i j)
    (R : Fin m → (Fin n → ℝ) → ℝ)
    (hexhaustion : ∀ j, Tendsto (R j) (populationAtInfinity n) atBot) (i : Fin n) :
    ∃ H : ℝ, 0 < H ∧ ∀ x ∈ nonnegativePopulation n, H < x i →
      -α i + (∑ j, b i j * R j x) - σ i i / 2 ≤ 0 := by
  let A := (α i + σ i i / 2) / (∑ j, b i j)
  have hR : ∀ᶠ x in populationAtInfinity n, ∀ j, R j x ≤ A :=
    eventually_all.mpr fun j => (hexhaustion j).eventually (eventually_le_atBot A)
  change ∀ᶠ x in comap (fun x : Fin n → ℝ => ‖x‖) atTop ⊓
    principal (nonnegativePopulation n), ∀ j, R j x ≤ A at hR
  have hR' := eventually_comap.mp (eventually_inf_principal.mp hR)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hR'
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx hxi
  have hxinonneg : 0 ≤ x i := hx i
  have hnormxi : x i ≤ ‖x‖ := by
    simpa [abs_of_nonneg hxinonneg] using norm_le_pi_norm x i
  have hnorm : M ≤ ‖x‖ := (le_max_left M 1).trans (hxi.le.trans hnormxi)
  have hresources := hM ‖x‖ hnorm x rfl hx
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hresources j) (hb i j))
  have hA : (∑ j, b i j * A) = α i + σ i i / 2 := by
    rw [← Finset.sum_mul]
    dsimp [A]
    exact mul_div_cancel₀ _ (ne_of_gt (hrows i))
  rw [hA] at hsum
  linarith

private theorem sublinear_log (f e : ℝ≥0 → ℝ) (a : ℝ → ℝ)
    (hf : Continuous f) (he : Continuous e)
    (ha : ∀ t : ℝ≥0, IntervalIntegrable a volume 0 (t : ℝ))
    (hidentity : ∀ t, f t = f 0 + (∫ s in (0 : ℝ)..(t : ℝ), a s) + e t - e 0)
    (L : ℝ) (hneg : ∀ s : ℝ, 0 ≤ s → L < f s.toNNReal → a s ≤ 0)
    (hlim : Tendsto (fun t : ℝ≥0 => e t / (t : ℝ)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t : ℝ≥0 in atTop, f t / (t : ℝ) ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := linear_noise_bound e he hlim (ε / 4) (by linarith)
  have hconstant : Tendsto (fun t : ℝ≥0 => (max (f 0) L + 2 * C) / (t : ℝ))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr
        (tendsto_id : Tendsto (fun t : ℝ≥0 => t) atTop atTop))
    simpa [div_eq_mul_inv] using hinv.const_mul (max (f 0) L + 2 * C)
  have hev := (tendsto_order.mp hconstant).2 (ε / 2) (by linarith)
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ≥0)] with t ht htpos
  have htpos' : 0 < (t : ℝ) := htpos
  have hpoint := scalar_barrier (fun s => f s.toNNReal) (fun s => e s.toNNReal) a
    (hf.comp continuous_real_toNNReal)
    (fun s hs => by simpa [Real.toNNReal_of_nonneg hs] using ha s.toNNReal)
    (fun s hs => by simpa [Real.toNNReal_of_nonneg hs] using hidentity s.toNNReal)
    L hneg (t : ℝ) (C + ε / 4 * (t : ℝ)) t.coe_nonneg
    (by positivity)
    (fun s hs => by
      have h : |e s.toNNReal| ≤ C + ε / 4 * s := by
        simpa [Real.toNNReal_of_nonneg hs.1] using hbound s.toNNReal
      have hmul : ε / 4 * s ≤ ε / 4 * (t : ℝ) :=
        mul_le_mul_of_nonneg_left hs.2 (by positivity)
      linarith)
  simp only [Real.toNNReal_coe, Real.toNNReal_zero] at hpoint
  rw [div_lt_iff₀ htpos'] at ht
  apply (div_le_iff₀ htpos').mpr
  linarith

private theorem minimum_weighted_le (n : ℕ) (c y : Fin n → ℝ) (z δ : ℝ)
    (hmin : ∀ i, z ≤ y i) (hupper : ∀ i, y i ≤ δ) :
    positiveMass n c * z ≤ (∑ i, c i * y i) + δ * ∑ i, max (-c i) 0 := by
  classical
  have hpoint : ∀ i, (if 0 < c i then c i else 0) * z ≤
      c i * y i + δ * max (-c i) 0 := by
    intro i
    by_cases hc : 0 < c i
    · simp only [ite_eq_left hc, max_eq_right (neg_nonpos.mpr hc.le), mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hmin i) hc.le
    · simp only [ite_eq_right hc, zero_mul, max_eq_left (neg_nonneg.mpr (le_of_not_gt hc))]
      have h := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hc) (sub_nonpos.mpr (hupper i))
      linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    positiveMass, Finset.sum_filter] using hsum

private theorem exclusion_of_solution
    (n m : ℕ) [NeZero n]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) (Γ σ : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ≥0 → Ω → Fin n → ℝ)
    (hBrownian : ∀ i, IsBrownianReal (fun t ω => B t ω i) P)
    (hadapted : Adapted 𝓕 B)
    (α : Fin n → ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    (hb : ∀ i j, 0 ≤ b i j) (hrows : ∀ i, 0 < ∑ j, b i j)
    (R : Fin m → (Fin n → ℝ) → ℝ)
    (hexhaustion : ∀ j, Tendsto (R j) (populationAtInfinity n) atBot)
    (c : Fin n → ℝ) (hc : c ≠ 0) (hnull : ∀ j, ∑ i, c i * b i j = 0)
    (hK : 0 < |correctedDrift n α σ c|)
    (X : (Fin n → ℝ) → ℝ≥0 → Ω → Fin n → ℝ)
    (hsolution : ∀ x₀, (∀ i, 0 < x₀ i) →
      IsLinearNoiseSolution n m P 𝓕 Γ σ B α b R x₀ (X x₀)) :
    let c' := orientedDirection n α σ c
    let K := |correctedDrift n α σ c|
    let S := positiveMass n c'
    correctedDrift n α σ c' = K ∧
    0 < S ∧ 0 < K / S ∧
    ∀ x₀ : Fin n → ℝ, (∀ i, 0 < x₀ i) → ∀ᵐ ω ∂P,
      Filter.limsup
        (fun t : ℝ≥0 => ((Real.log (minimumDensity n (X x₀ t ω)) / (t : ℝ) : ℝ) : EReal))
        atTop ≤ ((-(K / S) : ℝ) : EReal)
    := by
  have hproperties := orientedDirection_properties n m α σ b hrows c hc hnull hK
  refine ⟨hproperties.1, hproperties.2.1, hproperties.2.2, ?_⟩
  intro x₀ hx₀
  have hnull' : ∀ j, ∑ i, orientedDirection n α σ c i * b i j = 0 := by
    classical
    unfold orientedDirection
    split_ifs
    · exact hnull
    · intro j
      simp [neg_mul, hnull]
  have hweighted := weighted_log_solution n m P 𝓕 Γ σ B α b R x₀ (X x₀)
    (orientedDirection n α σ c) hnull' (hsolution x₀ hx₀)
  have hBlim : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun t : ℝ≥0 => B t ω i / (t : ℝ))
      atTop (𝓝 0) := ae_all_iff.mpr fun i =>
    brownian_sublinear P (fun t ω => B t ω i) (hBrownian i)
      (fun _ => hadapted.measurable.eval)
  have hBcont : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => B t ω i) :=
    ae_all_iff.mpr fun i => (hBrownian i).cont
  have hnoise : ∀ᵐ ω ∂P, ∀ i, Tendsto
      (fun t : ℝ≥0 => environment n Γ B t ω i / (t : ℝ)) atTop (𝓝 0) := by
    filter_upwards [hBlim] with ω hω i
    simpa [environment, Finset.sum_div, mul_div_assoc] using
      tendsto_finsetSum Finset.univ (fun k (_ : k ∈ Finset.univ) => (hω k).const_mul (Γ k i))
  have henvcont : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => environment n Γ B t ω i) := by
    filter_upwards [hBcont] with ω hω i
    exact continuous_finsetSum Finset.univ (fun k (_ : k ∈ Finset.univ) =>
      continuous_const.mul (hω k))
  filter_upwards [hweighted, (hsolution x₀ hx₀).2, hnoise, henvcont]
    with ω hweighted hpath hnoise henvcont
  have hgrowth : ∀ i ε, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
      Real.log (X x₀ t ω i) / (t : ℝ) ≤ ε := by
    intro i ε hε
    obtain ⟨H, hH, hnegative⟩ := drift_nonpos_above n m α σ b hb hrows R hexhaustion i
    apply sublinear_log (fun t => Real.log (X x₀ t ω i))
      (fun t => environment n Γ B t ω i)
      (fun s => -α i + (∑ j, b i j * R j (X x₀ s.toNNReal ω)) - σ i i / 2)
      (((continuous_apply i).comp hpath.1).log (fun t => ne_of_gt (hpath.2.2.1 t i)))
      (henvcont i) (fun t => hpath.2.2.2.1 t i)
      (fun t => by simpa only [hpath.2.1] using hpath.2.2.2.2 t i)
      (Real.log H) ?_ (hnoise i) ε hε
    intro s hs hlog
    apply hnegative (X x₀ s.toNNReal ω) (fun j => (hpath.2.2.1 _ j).le)
    by_contra h
    exact (not_le_of_gt hlog) (Real.log_le_log (hpath.2.2.1 _ i) (le_of_not_gt h))
  let d := orientedDirection n α σ c
  let K := |correctedDrift n α σ c|
  let S := positiveMass n d
  have hS : 0 < S := hproperties.2.1
  have hd : correctedDrift n α σ d = K := hproperties.1
  have hconst : ∀ a : ℝ, Tendsto (fun t : ℝ≥0 => a / (t : ℝ)) atTop (𝓝 0) := by
    intro a
    have hinv : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr
        (tendsto_id : Tendsto (fun t : ℝ≥0 => t) atTop atTop))
    simpa [div_eq_mul_inv] using hinv.const_mul a
  have henvsum : Tendsto (fun t : ℝ≥0 =>
      (∑ i, d i * environment n Γ B t ω i) / (t : ℝ)) atTop (𝓝 0) := by
    simpa [Finset.sum_div, mul_div_assoc] using
      tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) => (hnoise i).const_mul (d i))
  have hweightlim : Tendsto (fun t : ℝ≥0 =>
      (∑ i, d i * Real.log (X x₀ t ω i)) / (t : ℝ)) atTop (𝓝 (-K)) := by
    have hlim := ((hconst (∑ i, d i * Real.log (x₀ i))).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => K) atTop (𝓝 K))).add henvsum
    have hlim' := hlim.sub (hconst (∑ i, d i * environment n Γ B 0 ω i))
    have hnormalized : Tendsto (fun t : ℝ≥0 =>
        ((∑ i, d i * Real.log (x₀ i)) / (t : ℝ) - K) +
        (∑ i, d i * environment n Γ B t ω i) / (t : ℝ) -
        (∑ i, d i * environment n Γ B 0 ω i) / (t : ℝ)) atTop (𝓝 (-K)) := by
      simpa using hlim'
    apply hnormalized.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    rw [hweighted t, hd]
    simp [d, add_div, sub_div, ht.ne']
  apply (limsup_le_iff).mpr
  intro y hy
  obtain ⟨v, hv, hvy⟩ := EReal.lt_iff_exists_real_btwn.mp hy
  have hv' : -(K / S) < v := EReal.coe_lt_coe_iff.mp hv
  let η := v + K / S
  have hη : 0 < η := by dsimp [η]; linarith
  let N := ∑ i, max (-d i) 0
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => le_max_right _ _
  let δ := η * S / (2 * (N + 1))
  have hδ : 0 < δ := div_pos (mul_pos hη hS) (by linarith)
  have hupper : ∀ᶠ t : ℝ≥0 in atTop, ∀ i,
      Real.log (X x₀ t ω i) / (t : ℝ) ≤ δ := eventually_all.mpr fun i => hgrowth i δ hδ
  have hwupper : ∀ᶠ t : ℝ≥0 in atTop,
      (∑ i, d i * Real.log (X x₀ t ω i)) / (t : ℝ) < -K + η * S / 2 :=
    (tendsto_order.mp hweightlim).2 _ (by linarith [mul_pos hη hS])
  filter_upwards [hupper, hwupper, eventually_gt_atTop (0 : ℝ≥0)] with t hupper hwupper ht
  have hminpos : 0 < minimumDensity n (X x₀ t ω) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hpath.2.2.1 t i
  have hmin : ∀ i, Real.log (minimumDensity n (X x₀ t ω)) / (t : ℝ) ≤
      Real.log (X x₀ t ω i) / (t : ℝ) := by
    intro i
    exact div_le_div_of_nonneg_right (Real.log_le_log hminpos
      (Finset.inf'_le _ (Finset.mem_univ i))) ht.le
  have halgebra := minimum_weighted_le n d
    (fun i => Real.log (X x₀ t ω i) / (t : ℝ))
    (Real.log (minimumDensity n (X x₀ t ω)) / (t : ℝ)) δ hmin hupper
  have halgebra' : S * (Real.log (minimumDensity n (X x₀ t ω)) / (t : ℝ)) ≤
      (∑ i, d i * Real.log (X x₀ t ω i)) / (t : ℝ) + δ * N := by
    simpa [S, N, Finset.sum_div, mul_div_assoc] using halgebra
  have hδeq : δ * (2 * (N + 1)) = η * S :=
    div_mul_cancel₀ _ (by linarith : 2 * (N + 1) ≠ 0)
  have hδN : δ * N ≤ η * S / 2 := by nlinarith
  have hKS : K / S * S = K := div_mul_cancel₀ _ (ne_of_gt hS)
  have hvS : v * S = -K + η * S := by dsimp [η]; nlinarith
  have hfinal : Real.log (minimumDensity n (X x₀ t ω)) / (t : ℝ) ≤ v := by nlinarith
  exact (EReal.coe_le_coe_iff.mpr hfinal).trans_lt hvy

/-- **Competitive exclusion under linear environmental white noise.** Let $m \ge 1$
resources and $n > m$ species be given, with real death rates $\alpha_i$, a probability
measure $P$, a filtration, and $n$ independent standard real Brownian motions
$B_1, \dots, B_n$, adapted to the filtration, whose vector increments $B(t) - B(s)$,
$s \le t$, are independent of the past at time $s$; let $\Gamma^{\top} \Gamma = \sigma$.
Suppose $b_{ij} \ge 0$ and $\sum_j b_{ij} > 0$ for every species $i$, and the resources
are $R_j = \bar R_j - F_j$ with $F_j \ge 0$ on nonnegative populations, $F_j(0) = 0$,
$F_j$ unbounded above on nonnegative populations, and $R_j(x) \to -\infty$ as
$\|x\| \to \infty$ within nonnegative populations. Suppose further that for reals
$r_{\min} > 0$ and $r_{\max}$, every resource $j$ satisfies
$r_{\min} \le \liminf |R_j(x)| / |R_1(x)| \le r_{\max}$ along the same limit
(an extended-real liminf; no eventual upper bound on the ratio is imposed). Let
$c \ne 0$ satisfy $\sum_i c_i b_{ij} = 0$ for every resource $j$, and suppose
$K = \left|\sum_i c_i (\alpha_i + \sigma_{ii}/2)\right| > 0$. For each initial
population $x_0$ with positive entries, let $X(x_0)$ be a global positive solution of
equation (4.3) with $g_i \equiv 1$ in logarithmic integral form, with continuous
adapted paths and locally integrable drift. Replace $c$ by $-c$ if needed so that
$\sum_i c_i (\alpha_i + \sigma_{ii}/2) = K$, and let $S$ be the sum of its positive
coordinates. Then $S > 0$, $K / S > 0$, and for each such $x_0$, almost surely
$\limsup_{t \to \infty} \ln(\min_i X_i(t)) / t \le -K / S$, an extended-real limsup
that may equal $-\infty$. No fixed extinct species is selected. This statement
concerns those solutions and does not assert their existence or uniqueness.

Source: A. Hening and D. H. Nguyen, "The competitive exclusion principle in stochastic
environments", Journal of Mathematical Biology 80 (2020), 1323–1351,
https://doi.org/10.1007/s00285-019-01464-y; arXiv:1810.00954v2, Definition 3.1,
equation (4.3), Theorem 4.1, and Appendix A, Theorem A.1. -/
public theorem competitive_exclusion_linear_noise
    (n m : ℕ) [NeZero n] [NeZero m] (hmore : m < n)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) (Γ σ : Matrix (Fin n) (Fin n) ℝ)
    (hcovariance : Γ.transpose * Γ = σ) (B : ℝ≥0 → Ω → Fin n → ℝ)
    (hBrownian : ∀ i, IsBrownianReal (fun t ω => B t ω i) P)
    (hindependent : iIndepFun (fun i ω => fun t => B t ω i) P)
    (hadapted : Adapted 𝓕 B)
    (hincrements : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    (α : Fin n → ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    (hb : ∀ i j, 0 ≤ b i j) (hrows : ∀ i, 0 < ∑ j, b i j)
    (Rbar : Fin m → ℝ) (F R : Fin m → (Fin n → ℝ) → ℝ)
    (hresources : ∀ j x, R j x = Rbar j - F j x)
    (hFnonneg : ∀ j x, x ∈ nonnegativePopulation n → 0 ≤ F j x)
    (hFzero : ∀ j, F j 0 = 0)
    (hFunbounded : ∀ j (A : ℝ), ∃ x, x ∈ nonnegativePopulation n ∧ A < F j x)
    (hexhaustion : ∀ j, Tendsto (R j) (populationAtInfinity n) atBot)
    (rmin rmax : ℝ) (hrmin : 0 < rmin)
    (hcomparable : ∀ j,
      (rmin : EReal) ≤ Filter.liminf
        (fun x => ((|R j x| / |R 0 x| : ℝ) : EReal)) (populationAtInfinity n) ∧
      Filter.liminf (fun x => ((|R j x| / |R 0 x| : ℝ) : EReal))
        (populationAtInfinity n) ≤ (rmax : EReal))
    (c : Fin n → ℝ) (hc : c ≠ 0) (hnull : ∀ j, ∑ i, c i * b i j = 0)
    (hK : 0 < |correctedDrift n α σ c|)
    (X : (Fin n → ℝ) → ℝ≥0 → Ω → Fin n → ℝ)
    (hsolution : ∀ x₀, (∀ i, 0 < x₀ i) →
      IsLinearNoiseSolution n m P 𝓕 Γ σ B α b R x₀ (X x₀)) :
    let c' := orientedDirection n α σ c
    let K := |correctedDrift n α σ c|
    let S := positiveMass n c'
    correctedDrift n α σ c' = K ∧
    0 < S ∧ 0 < K / S ∧
    ∀ x₀ : Fin n → ℝ, (∀ i, 0 < x₀ i) → ∀ᵐ ω ∂P,
      Filter.limsup
        (fun t : ℝ≥0 => ((Real.log (minimumDensity n (X x₀ t ω)) / (t : ℝ) : ℝ) : EReal))
        atTop ≤ ((-(K / S) : ℝ) : EReal)
    := by
  exact (fun _ _ _ _ _ _ _ _ _ _ =>
    exclusion_of_solution n m P 𝓕 Γ σ B hBrownian hadapted
      α b hb hrows R hexhaustion c hc hnull hK X hsolution)
    hmore hcovariance hindependent hincrements hresources hFnonneg hFzero
    hFunbounded hrmin hcomparable

end WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted
