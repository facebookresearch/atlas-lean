/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.TraceNormalizedWishart
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Tests for the Tracy–Widom limit of the trace-normalized largest Wishart eigenvalue

The limit law is used on `(k + 2) × (2 k + 4)` matrices (aspect ratio two) and on square
`(k + 2) × (k + 2)` matrices (the boundary ratio one). Two corollaries follow: the upper tail
probabilities converge to `1 - F₁`, and the probability of an interval `(s, t]` converges to
`F₁ t - F₁ s`.

Source: N. Patterson, A. L. Price and D. Reich, "Population structure and eigenanalysis",
PLoS Genet. 2 (2006), e190, Theorem 2.
-/

namespace DomainsTest.Biology.PopulationGenetics.TraceNormalizedWishart

open Filter MeasureTheory ProbabilityTheory Topology
open WantedExt.Biology.TraceNormalizedWishartWanted

/-- The centered and scaled trace-normalized largest eigenvalue of `M Mᵀ`. -/
private noncomputable def stat (m n : ℕ) (M : Fin m × Fin n → ℝ) : ℝ :=
  (((m : ℝ) * (n : ℝ) * (⨆ v : {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1},
      ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2)) / (∑ i, ∑ j, M (i, j) ^ 2) -
        (Real.sqrt ((n : ℝ) - 1) + Real.sqrt m) ^ 2) /
    ((Real.sqrt ((n : ℝ) - 1) + Real.sqrt m) *
      (1 / Real.sqrt ((n : ℝ) - 1) + 1 / Real.sqrt m) ^ (1 / 3 : ℝ))

/-- The law of a matrix with independent standard Gaussian entries. -/
private noncomputable abbrev law (m n : ℕ) : Measure (Fin m × Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The order-one Tracy–Widom distribution function written through `q`. -/
private noncomputable def F₁ (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-(1 / 2) * ∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2))

private lemma F₁_nonneg (q : ℝ → ℝ) (s : ℝ) : 0 ≤ F₁ q s := (Real.exp_pos _).le

/-- The Hastings–McLeod solution of Painlevé II. -/
private structure IsHastingsMcLeod (q : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 q
  ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3
  airy : Tendsto (fun s => q s * (2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) *
    Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)))) atTop (𝓝 1)

private lemma tendsto_add_two : Tendsto (fun k : ℕ => k + 2) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_add_right k 2) tendsto_id

private lemma tendsto_two_mul_add_four : Tendsto (fun k : ℕ => 2 * k + 4) atTop atTop :=
  tendsto_atTop_mono (fun k => by dsimp only [id]; lia) tendsto_id

/-- Aspect ratio two: `(k + 2) × (2 k + 4)` matrices. -/
private lemma ratio_two {q : ℝ → ℝ} (hq : IsHastingsMcLeod q) (s : ℝ) :
    Tendsto (fun k : ℕ => law (k + 2) (2 * k + 4) {M | stat _ _ M ≤ s}) atTop
      (𝓝 (ENNReal.ofReal (F₁ q s))) := by
  refine (trace_normalized_largest_eigenvalue_tracyWidom q hq.smooth hq.ode hq.airy
    (fun k => k + 2) (fun k => 2 * k + 4) tendsto_add_two tendsto_two_mul_add_four 2 one_le_two
    (tendsto_const_nhds.congr fun k => ?_) s).2
  have h : ((k : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  rw [eq_div_iff h]
  ring

/-- Aspect ratio one: square matrices, the boundary case `γ = 1`. -/
example {q : ℝ → ℝ} (hq : IsHastingsMcLeod q) (s : ℝ) :
    Tendsto (fun k : ℕ => law (k + 2) (k + 2) {M | stat _ _ M ≤ s}) atTop
      (𝓝 (ENNReal.ofReal (F₁ q s))) := by
  refine (trace_normalized_largest_eigenvalue_tracyWidom q hq.smooth hq.ode hq.airy
    (fun k => k + 2) (fun k => k + 2) tendsto_add_two tendsto_add_two 1 le_rfl
    (tendsto_const_nhds.congr fun k => ?_) s).2
  have h : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  exact (div_self h).symm

/-- The integrand of the exponent of `F₁` is integrable on every half-line. -/
example {q : ℝ → ℝ} (hq : IsHastingsMcLeod q) (s : ℝ) :
    IntegrableOn (fun x => q x + (x - s) * q x ^ 2) (Set.Ioi s) :=
  (trace_normalized_largest_eigenvalue_tracyWidom q hq.smooth hq.ode hq.airy
    (fun k => k + 2) (fun k => k + 2) tendsto_add_two tendsto_add_two 1 le_rfl
    (tendsto_const_nhds.congr fun k => (div_self (by positivity)).symm) s).1

private lemma measurable_lmx (m n : ℕ) (hm : 0 < m) :
    Measurable fun M : Fin m × Fin n → ℝ =>
      ⨆ v : {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1}, ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2 := by
  have : Nonempty {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1} :=
    ⟨⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp⟩⟩
  refine measurable_of_Iic fun c => ?_
  have hbdd (M : Fin m × Fin n → ℝ) :
      BddAbove (Set.range fun v : {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1} =>
        ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2) := by
    refine ⟨∑ j : Fin n, (∑ i : Fin m, |M (i, j)|) ^ 2, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine Finset.sum_le_sum fun j _ => ?_
    have hv : ∀ i, |v.1 i| ≤ 1 := fun i => by
      have h1 := PiLp.norm_apply_le v.1 i
      simpa [v.2] using h1
    have hle : |∑ i, M (i, j) * v.1 i| ≤ ∑ i, |M (i, j)| := by
      calc |∑ i, M (i, j) * v.1 i| ≤ ∑ i, |M (i, j) * v.1 i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |M (i, j)| := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hv i)
    calc (∑ i, M (i, j) * v.1 i) ^ 2 = |∑ i, M (i, j) * v.1 i| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i, |M (i, j)|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 2
  have heq : (fun M : Fin m × Fin n → ℝ =>
      ⨆ v : {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1}, ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2) ⁻¹'
        Set.Iic c =
      ⋂ v : {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1},
        {M : Fin m × Fin n → ℝ | ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2 ≤ c} := by
    ext M
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ciSup_le_iff (hbdd M)
  rw [heq]
  exact IsClosed.measurableSet (isClosed_iInter fun v =>
    isClosed_le (by fun_prop) continuous_const)

private lemma measurableSet_stat_le (m n : ℕ) (hm : 0 < m) (u : ℝ) :
    MeasurableSet {M : Fin m × Fin n → ℝ | stat m n M ≤ u} := by
  have hstat : Measurable (stat m n) := by
    unfold stat
    exact (((measurable_const.mul (measurable_lmx m n hm)).div (by fun_prop)).sub
      measurable_const).div measurable_const
  exact measurableSet_le hstat measurable_const

/-- For `s ≤ t`, the probability of the interval event `{s < stat ≤ t}` converges to
`F₁ q t - F₁ q s`. -/
example {q : ℝ → ℝ} (hq : IsHastingsMcLeod q) {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun k : ℕ => (law (k + 2) (2 * k + 4)).real
        {M | s < stat _ _ M ∧ stat _ _ M ≤ t}) atTop (𝓝 (F₁ q t - F₁ q s)) := by
  have h (u : ℝ) : Tendsto (fun k : ℕ => (law (k + 2) (2 * k + 4)).real {M | stat _ _ M ≤ u})
      atTop (𝓝 (F₁ q u)) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (ratio_two hq u)
    rwa [ENNReal.toReal_ofReal (F₁_nonneg q u)] at h1
  refine ((h t).sub (h s)).congr fun k => ?_
  have hsub : {M : Fin (k + 2) × Fin (2 * k + 4) → ℝ | stat _ _ M ≤ s} ⊆
      {M | stat _ _ M ≤ t} := fun _ hM => hM.trans hst
  have hdiff : {M : Fin (k + 2) × Fin (2 * k + 4) → ℝ | stat _ _ M ≤ t} \
      {M | stat _ _ M ≤ s} = {M | s < stat _ _ M ∧ stat _ _ M ≤ t} := by
    ext M; simp [not_le, and_comm]
  rw [← hdiff]
  exact (measureReal_sdiff (μ := law (k + 2) (2 * k + 4)) hsub
    (measurableSet_stat_le (k + 2) (2 * k + 4) (by omega) s) (measure_ne_top _ _)).symm

/-- The upper-tail probability `{s < stat}` converges to `1 - F₁ q s`. -/
example {q : ℝ → ℝ} (hq : IsHastingsMcLeod q) (s : ℝ) :
    Tendsto (fun k : ℕ => (law (k + 2) (2 * k + 4)).real {M | s < stat _ _ M}) atTop
      (𝓝 (1 - F₁ q s)) := by
  have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (ratio_two hq s)
  rw [ENNReal.toReal_ofReal (F₁_nonneg q s)] at h1
  refine (h1.const_sub 1).congr fun k => ?_
  have hcompl : ({M : Fin (k + 2) × Fin (2 * k + 4) → ℝ | stat _ _ M ≤ s})ᶜ =
      {M | s < stat _ _ M} := by
    ext M; simp [not_le]
  rw [← hcompl, probReal_compl_eq_one_sub (measurableSet_stat_le _ _ (by omega) s)]; rfl

end DomainsTest.Biology.PopulationGenetics.TraceNormalizedWishart
