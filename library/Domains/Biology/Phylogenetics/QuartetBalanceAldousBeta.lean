/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import MathlibExt.MeasureTheory.OptimalTransport.KantorovichRubinstein
import MathlibExt.MeasureTheory.OptimalTransport.WassersteinConvergence
import MathlibExt.Probability.Distributions.BetaMeasurable
import MathlibExt.Probability.Distributions.BetaMoments
import MathlibExt.Probability.Distributions.BetaVariance

/-!
# Limit law of the quartet balance index under Aldous's beta-splitting model

We prove
`WantedExt.Biology.QuartetBalanceAldousBetaWanted.tendsto_centeredQuartet_aldousBeta`,
the convergence of the centered quartet index in Wasserstein distance to the
unique mean-zero finite-variance fixed point of the beta-splitting transform.

## References

* K. Bartoszek, *Limit distribution of the quartet balance index for Aldous's
  (β ≥ 0)-model*, Theorem 4.1, <https://doi.org/10.4064/am2385-6-2019>.
-/

@[expose] public section

namespace WantedExt.Biology.QuartetBalanceAldousBetaWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)
open scoped ENNReal NNReal unitInterval BoundedContinuousFunction

open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.WassersteinWanted

/-- The centering constant `(3β + 6) / (7β + 18)` of the quartet index, with the convention
`x / 0 = 0`. -/
noncomputable def quartetCenter (β : ℝ) : ℝ := (3 * β + 6) / (7 * β + 18)

/-- The fixed-point constant `(3β + 6) / (24 (7β + 18))` of the distributional fixed-point
equation, with the convention `x / 0 = 0`. -/
noncomputable def quartetFixedConst (β : ℝ) : ℝ :=
  (3 * β + 6) / (24 * (7 * β + 18))

/-- The centered and rescaled quartet index
`Yₙ = n⁻⁴ * (QIB(Tₙ) - ((3β+6)/(7β+18)) * C(n,4))` as a random variable, from
quartet counts `Q`. At `n = 0` real division gives `0`; the source uses
`n ≥ 1`. -/
noncomputable def centeredQuartet {Ω : Type*} (β : ℝ) (Q : ℕ → Ω → ℕ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ((Q n ω : ℝ) - quartetCenter β * (n.choose 4 : ℝ)) / (n : ℝ) ^ 4

/-- The law of the centered quartet index `Yₙ` under the probability measure `P`, as a
probability measure on `ℝ`. -/
noncomputable def quartetLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (β : ℝ) (Q : ℕ → Ω → ℕ) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨Measure.map (centeredQuartet β Q n) P, inferInstance⟩

/-- Aldous's beta-splitting mass for the root split `Lₙ = i`: the
beta-binomial mass `BetaBinomial(n-2, β+1, β+1)` at `i - 1`, and `0` outside
`1 ≤ i ≤ n - 1`. This is the index-shifted splitting law of the source. -/
noncomputable def aldousSplitMass (β : ℝ) (n i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (if 1 ≤ i ∧ i ≤ n - 1 then betaBinomialPMF (n - 2) (β + 1) (β + 1) (i - 1)
      else 0)

/-- The quartet toll `C(i,2) * C(n-i,2)`: balanced quartets with two leaves on
each side of a root split of sizes `i` and `n - i`. -/
noncomputable def quartetToll (n i : ℕ) : ℝ :=
  ((i.choose 2 * (n - i).choose 2 : ℕ) : ℝ)

/-- The fixed-point map
`(τ, y', y'') ↦ τ⁴y' + (1-τ)⁴y'' + c(τ⁴ + (1-τ)⁴) - c + τ²(1-τ)²/4` with
`c = quartetFixedConst β`, applied to a beta-distributed split proportion and
two independent copies of the limit law. -/
noncomputable def quartetFixedMap (β : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun t =>
    t.1 ^ 4 * t.2.1 + (1 - t.1) ^ 4 * t.2.2
      + quartetFixedConst β * (t.1 ^ 4 + (1 - t.1) ^ 4)
      - quartetFixedConst β + 1 / 4 * t.1 ^ 2 * (1 - t.1) ^ 2

/-- A law `𝒬` is a quartet fixed point for `β` when it satisfies the
distributional equation of Theorem 4.1: the image of
`Beta(β+1,β+1) × 𝒬 × 𝒬` under `quartetFixedMap β` equals `𝒬`, with the
product measure encoding independence of `τ, Y', Y''`. It additionally has
mean zero and finite second moment (hence finite variance). -/
def IsQuartetFixedPoint (Q : ProbabilityMeasure ℝ) (β : ℝ) : Prop :=
  Measure.map (quartetFixedMap β)
        ((betaMeasure (β + 1) (β + 1)).prod ((Q : Measure ℝ).prod (Q : Measure ℝ)))
      = (Q : Measure ℝ)
    ∧ ∫ x, x ∂(Q : Measure ℝ) = 0
    ∧ Integrable (fun x => x ^ 2) (Q : Measure ℝ)

/-! ## Beta-binomial splits and Bernstein approximation -/

private noncomputable def splitWeight (β : ℝ) (m : ℕ) (k : Fin (m + 1)) : ℝ :=
  betaBinomialPMF m (β + 1) (β + 1) k

private lemma splitWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (k : Fin (m + 1)) :
    0 ≤ splitWeight β m k := by
  have h : 0 < β + 1 := by positivity
  unfold splitWeight betaBinomialPMF
  have := ascPochhammer_pos (k : ℕ) (β + 1) h
  have := ascPochhammer_pos (m - k) (β + 1) h
  have := ascPochhammer_pos m (β + 1 + (β + 1)) (add_pos h h)
  positivity

private lemma sum_splitWeight {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    ∑ k : Fin (m + 1), splitWeight β m k = 1 := by
  have h : 0 < β + 1 := by positivity
  simpa only [splitWeight, Fin.sum_univ_eq_sum_range] using sum_betaBinomialPMF m h h

private noncomputable def splitRatio (m : ℕ) (k : Fin (m + 1)) : I :=
  ⟨((k : ℝ) + 1) / ((m : ℝ) + 2), by
    have hk : (k : ℝ) ≤ m := by exact_mod_cast k.is_le
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩⟩

private noncomputable def betaLaw (β : ℝ) (hβ : 0 ≤ β) : ProbabilityMeasure ℝ :=
  ⟨betaMeasure (β + 1) (β + 1), isProbabilityMeasureBeta (by positivity) (by positivity)⟩

private lemma ae_beta_unit (β : ℝ) (hβ : 0 ≤ β) :
    ∀ᵐ x ∂(betaLaw β hβ : Measure ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_mem_Ioo_betaMeasure _ _

private noncomputable def betaUnitLaw (β : ℝ) (hβ : 0 ≤ β) : ProbabilityMeasure I :=
  (betaLaw β hβ).map (fun x => ⟨max 0 (min 1 x), by
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩)

private lemma betaUnitLaw_map (β : ℝ) (hβ : 0 ≤ β) :
    (betaUnitLaw β hβ).map Subtype.val = betaLaw β hβ := by
  have hm : Measurable (fun x : ℝ => max 0 (min 1 x)) := by fun_prop
  apply Subtype.ext
  change ((betaUnitLaw β hβ).map Subtype.val : Measure ℝ) = _
  rw [betaUnitLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_subtype_coe hm.subtype_mk]
  trans Measure.map id (betaLaw β hβ : Measure ℝ)
  · apply Measure.map_congr
    filter_upwards [ae_beta_unit β hβ] with x hx
    exact (congrArg (max 0) (min_eq_right hx.2.le)).trans (max_eq_right hx.1.le)
  · exact Measure.map_id

private lemma integral_bernstein {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (k : Fin (m + 1)) :
    ∫ x, bernstein m k x ∂(betaUnitLaw β hβ : Measure I) = splitWeight β m k := by
  have h : 0 < β + 1 := by positivity
  let f (x : ℝ) := x ^ (k : ℕ) * (1 - x) ^ (m - k : ℕ)
  have hm : Measurable f := by fun_prop
  have he := congrArg (fun μ : ProbabilityMeasure ℝ => ∫ x, f x ∂(μ : Measure ℝ))
    (betaUnitLaw_map β hβ)
  simp only [ProbabilityMeasure.toMeasure_map,
    integral_map measurable_subtype_coe.aemeasurable hm.aestronglyMeasurable] at he
  simp_rw [bernstein_apply, mul_assoc]
  rw [integral_const_mul]
  change ((m.choose k : ℕ) : ℝ) * (∫ x, f x.1 ∂(betaUnitLaw β hβ : Measure I)) = _
  rw [he]
  change ((m.choose k : ℕ) : ℝ) *
    (∫ x, f x ∂betaMeasure (β + 1) (β + 1)) = _
  rw [show (∫ x, f x ∂betaMeasure (β + 1) (β + 1)) =
      beta (β + 1 + (k : ℕ)) (β + 1 + (m - k : ℕ)) / beta (β + 1) (β + 1)
    from integral_pow_mul_one_sub_pow_betaMeasure h h k (m - k)]
  exact choose_mul_beta_div_beta_eq_betaBinomialPMF h h m k

private lemma dist_splitRatio_bernstein {m : ℕ} (hm : 0 < m) (k : Fin (m + 1)) :
    dist (splitRatio m k) (bernstein.z k) ≤ 1 / ((m : ℝ) + 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk : (k : ℝ) ≤ m := by exact_mod_cast k.is_le
  have hk₀ : (0 : ℝ) ≤ k := by positivity
  change dist (((k : ℝ) + 1) / ((m : ℝ) + 2)) ((k : ℝ) / m) ≤ _
  rw [Real.dist_eq, abs_le]
  constructor <;> field_simp <;> linarith

private lemma tendsto_split_integral {β : ℝ} (hβ : 0 ≤ β) (f : C(I, ℝ)) :
    Tendsto (fun m : ℕ => ∑ k : Fin (m + 1), splitWeight β m k * f (splitRatio m k))
      atTop (𝓝 (∫ x, f x ∂(betaUnitLaw β hβ : Measure I))) := by
  let g (m : ℕ) : C(I, ℝ) := ∑ k : Fin (m + 1), f (splitRatio m k) • bernstein m k
  have hg : Tendsto g atTop (𝓝 f) := by
    apply (bernsteinApproximation_uniform f).congr_dist
    simp_rw [dist_comm (bernsteinApproximation _ f) (g _)]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (by positivity)
    have hd : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 2) < δ :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr'
          (Eventually.of_forall fun m => by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
            congr 1
            ring) |>.eventually_lt_const hδ
    have hm : ∀ᶠ m : ℕ in atTop, 0 < m := eventually_gt_atTop 0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.and hm)
    refine ⟨N, fun m hNm => ?_⟩
    obtain ⟨hdm, hm⟩ := hN m hNm
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0 ≤ ε / 2)).2 ?_)
      (by linarith)
    intro x
    have hdiff (k : Fin (m + 1)) :
        |f (splitRatio m k) - f (bernstein.z k)| ≤ ε / 2 := by
      simpa only [Real.dist_eq] using (hδ' (dist_splitRatio_bernstein hm k |>.trans_lt hdm)).le
    simp only [g, ContinuousMap.sum_apply, ContinuousMap.smul_apply, bernsteinApproximation.apply,
      smul_eq_mul, Real.dist_eq, mul_comm (bernstein m _ x) (f (bernstein.z _))]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k : Fin (m + 1), |f (splitRatio m k) * bernstein m k x -
          f (bernstein.z k) * bernstein m k x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (m + 1), (ε / 2) * bernstein m k x :=
        Finset.sum_le_sum fun k _ => by
          rw [← sub_mul, abs_mul, abs_of_nonneg bernstein_nonneg]
          exact mul_le_mul_of_nonneg_right (hdiff k) bernstein_nonneg
      _ = ε / 2 := by rw [← Finset.mul_sum, bernstein.probability, mul_one]
  have hcont : Continuous (fun f : C(I, ℝ) => ∫ x, f x ∂(betaUnitLaw β hβ : Measure I)) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v => ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm,
      ← integral_sub
        (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := (betaUnitLaw β hβ : Measure I))
        (f := fun x => u x - v x)
        (Eventually.of_forall fun x => by
          rw [← dist_eq_norm]
          exact ContinuousMap.dist_apply_le_dist x)
  convert hcont.continuousAt.tendsto.comp hg using 1
  funext m
  simp only [g, Function.comp_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_bernstein hβ, mul_comm]
  · intro k _
    exact ((bernstein m k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _

/-! ## Bounds and recursion for normalized counts -/

section

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
variable (β : ℝ) (Q : ℕ → Ω → ℕ)

private noncomputable def countLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨P.map (fun ω => (Q n ω : ℝ)), inferInstance⟩

private noncomputable def normalizedLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  (countLaw P Q n).map (fun x => x / (n : ℝ) ^ 4)

private def leftSize {m : ℕ} (k : Fin (m + 1)) : ℕ := k + 1

private lemma leftSize_le {m : ℕ} (k : Fin (m + 1)) :
    1 ≤ leftSize k ∧ leftSize k ≤ m + 2 - 1 := by
  unfold leftSize
  have := k.is_le
  omega

private lemma countLaw_rec
    (hrec : ∀ n : ℕ, 4 ≤ n →
      Measure.map (fun ω => (Q n ω : ℝ)) P =
        Measure.sum fun i : ℕ =>
          aldousSplitMass β n i •
            Measure.map (fun p : ℝ × ℝ => p.1 + p.2 + quartetToll n i)
              ((Measure.map (fun ω => (Q i ω : ℝ)) P).prod
                (Measure.map (fun ω => (Q (n - i) ω : ℝ)) P)))
    {m : ℕ} (hm : 2 ≤ m) :
    (countLaw P Q (m + 2) : Measure ℝ) =
      Measure.sum fun k : Fin (m + 1) =>
        ENNReal.ofReal (splitWeight β m k) •
          Measure.map (fun p : ℝ × ℝ => p.1 + p.2 + quartetToll (m + 2) (leftSize k))
            ((countLaw P Q (leftSize k) : Measure ℝ).prod
              (countLaw P Q (m + 2 - leftSize k) : Measure ℝ)) := by
  classical
  let f (i : ℕ) : Measure ℝ := aldousSplitMass β (m + 2) i •
    Measure.map (fun p : ℝ × ℝ => p.1 + p.2 + quartetToll (m + 2) i)
      ((countLaw P Q i : Measure ℝ).prod (countLaw P Q (m + 2 - i) : Measure ℝ))
  have hf : (countLaw P Q (m + 2) : Measure ℝ) = Measure.sum f := hrec _ (by omega)
  have hinj : Function.Injective (leftSize (m := m)) := by
    intro k l h
    apply Fin.ext
    simpa only [leftSize, Nat.add_right_cancel_iff] using h
  have he : f = Function.extend (leftSize (m := m)) (f ∘ leftSize) 0 := by
    funext i
    by_cases hi : 1 ≤ i ∧ i ≤ m + 2 - 1
    · let k : Fin (m + 1) := ⟨i - 1, by omega⟩
      have hk : leftSize k = i := by
        unfold leftSize k
        dsimp
        omega
      rw [← hk, hinj.extend_apply]
      rfl
    · have hi' : ∀ k : Fin (m + 1), leftSize k ≠ i := fun k hk =>
        hi (hk ▸ leftSize_le k)
      rw [Function.extend_apply' _ _ _ (not_exists.2 hi')]
      simp only [f, aldousSplitMass, ite_eq_right hi, ENNReal.ofReal_zero, zero_smul, Pi.zero_apply]
  rw [hf, he, Measure.sum_extend_zero hinj]
  congr 1
  funext k
  have hk : leftSize k - 1 = k := by simp [leftSize]
  simp only [Function.comp_apply, f, aldousSplitMass, ite_eq_left (leftSize_le k), hk,
    Nat.add_sub_cancel, splitWeight]

private lemma ae_count_bound
    (hQmeas : ∀ n : ℕ, Measurable (Q n))
    (hbase : ∀ n : ℕ, n ≤ 3 → ∀ᵐ ω ∂P, Q n ω = 0)
    (hrec : ∀ n : ℕ, 4 ≤ n →
      Measure.map (fun ω => (Q n ω : ℝ)) P =
        Measure.sum fun i : ℕ =>
          aldousSplitMass β n i •
            Measure.map (fun p : ℝ × ℝ => p.1 + p.2 + quartetToll n i)
              ((Measure.map (fun ω => (Q i ω : ℝ)) P).prod
                (Measure.map (fun ω => (Q (n - i) ω : ℝ)) P))) (n : ℕ) :
    ∀ᵐ x ∂(countLaw P Q n : Measure ℝ), 0 ≤ x ∧ x ≤ (n : ℝ) ^ 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 3
    · have hm : Measurable (fun ω => (Q n ω : ℝ)) := measurable_from_nat.comp (hQmeas n)
      refine (ae_map_iff hm.aemeasurable
        ((measurableSet_le measurable_const measurable_id).inter
          (measurableSet_le measurable_id measurable_const))).2 ?_
      filter_upwards [hbase n hn] with ω hω
      simp [hω]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
      rw [countLaw_rec P β Q hrec (by omega)]
      apply Measure.ae_sum_iff.2
      intro k
      let i := leftSize k
      let j := m + 2 - i
      obtain ⟨hi, hi'⟩ := leftSize_le k
      have hi'' : i < m + 2 := by dsimp [i]; omega
      have hj : j < m + 2 := by dsimp [j, i]; omega
      have hij : (i : ℝ) + (j : ℝ) = (m : ℝ) + 2 := by
        exact_mod_cast (show i + j = m + 2 by dsimp [j]; omega)
      have htoll : 0 ≤ quartetToll (m + 2) i := by unfold quartetToll; positivity
      have htol : quartetToll (m + 2) i ≤ (i : ℝ) ^ 2 * (j : ℝ) ^ 2 := by
        push_cast [quartetToll]
        gcongr <;> exact_mod_cast Nat.choose_le_pow _ _
      have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2 + quartetToll (m + 2) i) := by fun_prop
      apply Measure.smul_absolutelyContinuous.ae_le
      refine (ae_map_iff hm.aemeasurable
        ((measurableSet_le measurable_const measurable_id).inter
          (measurableSet_le measurable_id measurable_const))).2 ?_
      filter_upwards [
        Measure.quasiMeasurePreserving_fst.ae (ih i hi''),
        Measure.quasiMeasurePreserving_snd.ae (ih j hj)] with p hp hq
      change 0 ≤ p.1 + p.2 + quartetToll (m + 2) i ∧
        p.1 + p.2 + quartetToll (m + 2) i ≤ ((m + 2 : ℕ) : ℝ) ^ 4
      refine ⟨by linarith [hp.1, hq.1], ?_⟩
      push_cast
      rw [← hij]
      calc
        _ ≤ (i : ℝ) ^ 4 + (j : ℝ) ^ 4 + (i : ℝ) ^ 2 * (j : ℝ) ^ 2 := by
          exact add_le_add (add_le_add hp.2 hq.2) htol
        _ ≤ ((i : ℝ) + (j : ℝ)) ^ 4 := by
          have h1 : 0 ≤ (i : ℝ) ^ 3 * j := by positivity
          have h2 : 0 ≤ (i : ℝ) * (j : ℝ) ^ 3 := by positivity
          nlinarith [mul_nonneg (sq_nonneg (i : ℝ)) (sq_nonneg (j : ℝ))]

private lemma ae_normalized_unit {n : ℕ}
    (hn : ∀ᵐ x ∂(countLaw P Q n : Measure ℝ), 0 ≤ x ∧ x ≤ (n : ℝ) ^ 4) :
    ∀ᵐ x ∂(normalizedLaw P Q n : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : Measurable (fun x : ℝ => x / (n : ℝ) ^ 4) := by fun_prop
  rw [normalizedLaw, ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff hm.aemeasurable (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))).2 (by
    filter_upwards [hn] with x hx
    by_cases hn₀ : n = 0
    · simp [hn₀]
    · exact ⟨div_nonneg hx.1 (by positivity), (div_le_one (by positivity)).2 hx.2⟩)

end

private noncomputable def rawToll (t : ℝ) : ℝ := t ^ 2 * (1 - t) ^ 2 / 4

private noncomputable def rawTransform (z : ℝ × ℝ × ℝ) : ℝ :=
  z.1 ^ 4 * z.2.1 + (1 - z.1) ^ 4 * z.2.2 + rawToll z.1

private lemma rawTransform_continuous : Continuous rawTransform := by
  unfold rawTransform rawToll
  fun_prop

private lemma rawTransform_mem_unit {t x y : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    rawTransform (t, x, y) ∈ Set.Icc (0 : ℝ) 1 := by
  have ht₀ := ht.1
  have ht₁ : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hx₀ := hx.1
  have hy₀ := hy.1
  refine ⟨by unfold rawTransform rawToll; positivity, ?_⟩
  calc
    _ ≤ t ^ 4 + (1 - t) ^ 4 + rawToll t := by
      change t ^ 4 * x + (1 - t) ^ 4 * y + rawToll t ≤ _
      have h₁ : t ^ 4 * x ≤ t ^ 4 := mul_le_of_le_one_right (by positivity) hx.2
      have h₂ : (1 - t) ^ 4 * y ≤ (1 - t) ^ 4 := mul_le_of_le_one_right (by positivity) hy.2
      linarith
    _ ≤ (t + (1 - t)) ^ 4 := by
      unfold rawToll
      have h1 : 0 ≤ t ^ 3 * (1 - t) := by positivity
      have h2 : 0 ≤ t * (1 - t) ^ 3 := by positivity
      nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (1 - t))]
    _ = 1 := by ring

private lemma rawToll_error {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    |quartetToll n i / (n : ℝ) ^ 4 - rawToll ((i : ℝ) / n)| ≤ 1 / (n : ℝ) := by
  let j := n - i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
  have hij : (i : ℝ) + (j : ℝ) = n := by exact_mod_cast Nat.add_sub_of_le hi
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 1 - (i : ℝ) / n = (j : ℝ) / n := by
    field_simp
    linarith
  rw [rawToll, he]
  push_cast [quartetToll]
  rw [Nat.cast_choose_two, Nat.cast_choose_two]
  change |(i : ℝ) * ((i : ℝ) - 1) / 2 * (j * ((j : ℝ) - 1) / 2) / (n : ℝ) ^ 4 -
    ((i : ℝ) / n) ^ 2 * ((j : ℝ) / n) ^ 2 / 4| ≤ _
  rw [show (i : ℝ) * ((i : ℝ) - 1) / 2 * (j * ((j : ℝ) - 1) / 2) / (n : ℝ) ^ 4 -
      ((i : ℝ) / n) ^ 2 * ((j : ℝ) / n) ^ 2 / 4 =
        -((i : ℝ) * j * ((n : ℝ) - 1) / (4 * (n : ℝ) ^ 4)) by
    rw [← hij]
    have hpos : (0 : ℝ) < (i : ℝ) + j := hij ▸ hn'
    field_simp
    ring]
  rw [abs_neg, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity)).2
  have hm : (i : ℝ) * j * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 3 := by
    rw [pow_succ, pow_two]
    gcongr
    linarith
  calc
    _ ≤ (n : ℝ) ^ 3 := hm
    _ ≤ (1 / (n : ℝ)) * (4 * (n : ℝ) ^ 4) := by
      field_simp
      nlinarith [pow_nonneg hn'.le 4]

private noncomputable def splitMixture {X : Type*} [MeasurableSpace X] {β : ℝ}
    (hβ : 0 ≤ β) {m : ℕ} (μ : Fin (m + 1) → ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  ⟨Measure.sum (fun k => ENNReal.ofReal (splitWeight β m k) • (μ k : Measure X)), by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => splitWeight_nonneg hβ m k),
      sum_splitWeight hβ m, ENNReal.ofReal_one]⟩

private lemma integral_splitMixture {X : Type*} [MeasurableSpace X] {β : ℝ} (hβ : 0 ≤ β)
    {m : ℕ} {μ : Fin (m + 1) → ProbabilityMeasure X} {f : X → ℝ}
    (hf : ∀ k, Integrable f (μ k : Measure X)) :
    ∫ x, f x ∂(splitMixture hβ μ : Measure X) =
      ∑ k : Fin (m + 1), splitWeight β m k * ∫ x, f x ∂(μ k : Measure X) := by
  change (∫ x, f x ∂Measure.sum
    (fun k => ENNReal.ofReal (splitWeight β m k) • (μ k : Measure X))) = _
  rw [Measure.sum_fintype, integral_finsetSum_measure]
  · simp only [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (splitWeight_nonneg hβ m _)]
  · intro k _
    exact (hf k).smul_measure ENNReal.ofReal_ne_top

private noncomputable def splitDirac (m : ℕ) (k : Fin (m + 1)) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac (splitRatio m k : ℝ), inferInstance⟩

private noncomputable def splitLaw {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) : ProbabilityMeasure ℝ :=
  splitMixture hβ (splitDirac m)

private lemma ae_split_unit {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    ∀ᵐ x ∂(splitLaw hβ m : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 := by
  apply Measure.ae_sum_iff.2
  intro k
  apply Measure.smul_absolutelyContinuous.ae_le
  change ∀ᵐ x ∂Measure.dirac (splitRatio m k : ℝ), x ∈ Set.Icc (0 : ℝ) 1
  rw [ae_dirac_eq, Filter.eventually_pure]
  exact (splitRatio m k).2

private lemma tendsto_splitLaw {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (splitLaw hβ) atTop (𝓝 (betaLaw β hβ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g : C(I, ℝ) := ⟨fun x => f x.1, f.continuous.comp continuous_subtype_val⟩
  have he := congrArg (fun μ : ProbabilityMeasure ℝ => ∫ x, f x ∂(μ : Measure ℝ))
    (betaUnitLaw_map β hβ)
  simp only [ProbabilityMeasure.toMeasure_map,
    integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable] at he
  convert tendsto_split_integral hβ g using 1
  · funext m
    rw [splitLaw, integral_splitMixture hβ (f := ⇑f) (fun _ => f.integrable _)]
    apply Finset.sum_congr rfl
    intro k _
    change splitWeight β m k * (∫ x, f x ∂Measure.dirac (splitRatio m k : ℝ)) = _
    rw [integral_dirac]
    rfl
  · exact congrArg nhds he.symm

private noncomputable def splitAffine {m : ℕ} (k : Fin (m + 1)) (z : ℝ × ℝ) : ℝ :=
  let t : ℝ := splitRatio m k
  t ^ 4 * z.1 + (1 - t) ^ 4 * z.2 + quartetToll (m + 2) (leftSize k) / ((m + 2 : ℕ) : ℝ) ^ 4

private lemma splitAffine_continuous {m : ℕ} (k : Fin (m + 1)) : Continuous (splitAffine k) := by
  unfold splitAffine
  fun_prop

private lemma normalizedLaw_rec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {β : ℝ} (hβ : 0 ≤ β) (Q : ℕ → Ω → ℕ)
    (hrec : ∀ n : ℕ, 4 ≤ n →
      Measure.map (fun ω => (Q n ω : ℝ)) P =
        Measure.sum fun i : ℕ =>
          aldousSplitMass β n i •
            Measure.map (fun p : ℝ × ℝ => p.1 + p.2 + quartetToll n i)
              ((Measure.map (fun ω => (Q i ω : ℝ)) P).prod
                (Measure.map (fun ω => (Q (n - i) ω : ℝ)) P)))
    {m : ℕ} (hm : 2 ≤ m) :
    normalizedLaw P Q (m + 2) = splitMixture hβ (fun k : Fin (m + 1) =>
      ((normalizedLaw P Q (leftSize k)).prod (normalizedLaw P Q (m + 2 - leftSize k))).map
        (splitAffine k)) := by
  apply Subtype.ext
  change (normalizedLaw P Q (m + 2) : Measure ℝ) = Measure.sum _
  let g (s : ℕ) (x : ℝ) := x / (s : ℝ) ^ 4
  have hg (s : ℕ) : Measurable (g s) := by unfold g; fun_prop
  rw [normalizedLaw, ProbabilityMeasure.toMeasure_map, countLaw_rec P β Q hrec hm,
    Measure.map_sum (hg (m + 2)).aemeasurable]
  congr 1
  funext k
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_smul _ (hg (m + 2)).aemeasurable]
  congr 1
  let i := leftSize k
  let j := m + 2 - i
  have hk := k.is_le
  have hi' : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by dsimp [i, leftSize]; omega)
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by dsimp [j, i, leftSize]; omega)
  have hn' : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
  have hij : (i : ℝ) + (j : ℝ) = (m + 2 : ℕ) := by
    exact_mod_cast (show i + j = m + 2 by dsimp [j, i, leftSize]; omega)
  have ht : (splitRatio m k : ℝ) = (i : ℝ) / (m + 2 : ℕ) := by simp [splitRatio, i, leftSize]
  have ht' : 1 - (splitRatio m k : ℝ) = (j : ℝ) / (m + 2 : ℕ) := by
    rw [ht]
    field_simp
    linarith
  rw [Measure.map_map (hg _) (by fun_prop)]
  simp only [normalizedLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_prod_map _ _ (hg i) (hg j),
    Measure.map_map (splitAffine_continuous k).measurable (by fun_prop)]
  congr 1
  funext z
  change g (m + 2) (z.1 + z.2 + quartetToll (m + 2) i) =
    splitAffine k (g i z.1, g j z.2)
  dsimp only [splitAffine, g, Prod.fst, Prod.snd]
  rw [ht', ht]
  change _ = _ + quartetToll (m + 2) i / ((m + 2 : ℕ) : ℝ) ^ 4
  field_simp

/-! ## Wasserstein bounds for affine combinations -/

private lemma integrable_of_Icc {μ : ProbabilityMeasure ℝ} {a b : ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (μ : Measure ℝ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hf.norm).bddAbove
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hμ] with x hx
  exact hC ⟨x, hx, rfl⟩

private lemma integral_tendsto_of_Icc {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ n, ∀ᵐ x ∂(μs n : Measure ℝ), x ∈ Set.Icc a b)
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc a b)
    (h : Tendsto μs atTop (𝓝 μ)) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ x, f x ∂(μs n : Measure ℝ)) atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) := by
  let clip (x : ℝ) : Set.Icc a b :=
    ⟨max a (min b x), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩
  let : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hc : Continuous clip :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let g : ℝ →ᵇ ℝ :=
    (BoundedContinuousFunction.mkOfCompact ⟨fun x : Set.Icc a b => f x.1,
      hf.comp continuous_subtype_val⟩).compContinuous ⟨clip, hc⟩
  have he {ν : ProbabilityMeasure ℝ} (hν : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc a b) :
      ∫ x, f x ∂(ν : Measure ℝ) = ∫ x, g x ∂(ν : Measure ℝ) := by
    apply integral_congr_ae
    filter_upwards [hν] with x hx
    change f x = f (max a (min b x))
    rw [min_eq_right hx.2, max_eq_right hx.1]
  simp_rw [he (hs _), he hμ]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h) g

private lemma integrable_lipschitz_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {g : X → ℝ} (hg : Integrable g μ) : Integrable (fun x => f (g x)) μ := by
  refine ((hg.norm.const_mul (K : ℝ)).add (integrable_const ‖f 0‖)).mono'
    (hf.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖f (g x)‖ ≤ (K : ℝ) * ‖g x‖ + ‖f 0‖
  calc
    ‖f (g x)‖ ≤ ‖f (g x) - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by
      have h : ‖f (g x) - f 0‖ ≤ (K : ℝ) * ‖g x‖ := by
        simpa only [dist_eq_norm, sub_zero] using hf.dist_le_mul (g x) 0
      linarith

private lemma first_moment_lt_top {μ : ProbabilityMeasure ℝ}
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ)) :
    (∫⁻ x, edist 0 x ∂(μ : Measure ℝ)) < ∞ := by
  simpa only [hasFiniteIntegral_iff_eNorm, edist_comm (0 : ℝ), eDist_eq_eNorm_sub, sub_zero]
    using hμ.hasFiniteIntegral

private noncomputable def wOne (μ ν : ProbabilityMeasure ℝ) : ℝ :=
  (wasserstein 1 μ ν).toReal

private lemma wOne_nonneg (μ ν : ProbabilityMeasure ℝ) : 0 ≤ wOne μ ν :=
  ENNReal.toReal_nonneg

private lemma wasserstein_one_ne_top {μ ν : ProbabilityMeasure ℝ}
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ)) :
    wasserstein 1 μ ν ≠ ∞ := by
  apply (wasserstein_lt_top le_rfl (0 : ℝ) (μ := μ) (ν := ν) ?_ ?_).ne
  · simpa using first_moment_lt_top hμ
  · simpa using first_moment_lt_top hν

private lemma ofReal_wOne {μ ν : ProbabilityMeasure ℝ}
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ)) :
    ENNReal.ofReal (wOne μ ν) = wasserstein 1 μ ν :=
  ENNReal.ofReal_toReal (wasserstein_one_ne_top hμ hν)

private lemma wOne_le_of_tests {μ ν : ProbabilityMeasure ℝ}
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : ℝ → ℝ, LipschitzWith 1 f →
      (∫ x, f x ∂(μ : Measure ℝ)) - ∫ x, f x ∂(ν : Measure ℝ) ≤ C) :
    wOne μ ν ≤ C := by
  have he : wasserstein 1 μ ν ≤ ENNReal.ofReal C := by
    rw [wasserstein_one_eq_iSup_lipschitz μ ν 0 (first_moment_lt_top hμ) (first_moment_lt_top hν)]
    exact iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal (h f hf)
  simpa only [wOne, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

private lemma wOne_triangle {μ ν ρ : ProbabilityMeasure ℝ}
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (hρ : Integrable (fun x : ℝ => x) (ρ : Measure ℝ)) :
    wOne μ ρ ≤ wOne μ ν + wOne ν ρ := by
  simpa only [wOne, ENNReal.toReal_add (wasserstein_one_ne_top hμ hν)
    (wasserstein_one_ne_top hν hρ)] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨wasserstein_one_ne_top hμ hν, wasserstein_one_ne_top hν hρ⟩)
      (wasserstein_triangle le_rfl μ ν ρ)

private lemma integral_diff_le_wOne {μ ν : ProbabilityMeasure ℝ}
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    (∫ x, f x ∂(μ : Measure ℝ)) - ∫ x, f x ∂(ν : Measure ℝ) ≤ (K : ℝ) * wOne μ ν := by
  have h := enorm_integral_sub_le_mul_wasserstein_one hf
    (integrable_lipschitz_comp hf hμ) (integrable_lipschitz_comp hf hν)
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs, toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal, wOne]
    using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (wasserstein_one_ne_top hμ hν)) h

private noncomputable def affine (a b c : ℝ) (z : ℝ × ℝ) : ℝ := a * z.1 + b * z.2 + c

private lemma integrable_affine {μ ν : ProbabilityMeasure ℝ}
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ)) (a b c : ℝ) :
    Integrable (affine a b c) ((μ : Measure ℝ).prod (ν : Measure ℝ)) :=
  (((hμ.comp_fst (ν : Measure ℝ)).const_mul a).add
    ((hν.comp_snd (μ : Measure ℝ)).const_mul b)).add (integrable_const c)

private lemma affine_test_first {μ ν ρ : ProbabilityMeasure ℝ}
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (hρ : Integrable (fun x : ℝ => x) (ρ : Measure ℝ))
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {a b c : ℝ} (ha : 0 ≤ a) :
    (∫ z, f (affine a b c z) ∂((μ : Measure ℝ).prod (ρ : Measure ℝ))) -
      (∫ z, f (affine a b c z) ∂((ν : Measure ℝ).prod (ρ : Measure ℝ))) ≤ a * wOne μ ν := by
  let K : ℝ≥0 := ⟨a, ha⟩
  have h₁ := integrable_lipschitz_comp hf (integrable_affine hμ hρ a b c)
  have h₂ := integrable_lipschitz_comp hf (integrable_affine hν hρ a b c)
  rw [integral_prod_symm _ h₁, integral_prod_symm _ h₂,
    ← integral_sub h₁.integral_prod_right h₂.integral_prod_right]
  have hc : (∫ _ : ℝ, a * wOne μ ν ∂(ρ : Measure ℝ)) = a * wOne μ ν := by simp
  rw [← hc]
  apply integral_mono (h₁.integral_prod_right.sub h₂.integral_prod_right) (integrable_const _)
  intro y
  have hL : LipschitzWith K (fun x => a * x + b * y + c) := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    simp only [Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg ha]
    exact le_rfl
  exact integral_diff_le_wOne hμ hν (by simpa only [one_mul] using hf.comp hL)

private lemma affine_test_le {μ₁ μ₂ ν₁ ν₂ : ProbabilityMeasure ℝ}
    (hμ₁ : Integrable (fun x : ℝ => x) (μ₁ : Measure ℝ))
    (hμ₂ : Integrable (fun x : ℝ => x) (μ₂ : Measure ℝ))
    (hν₁ : Integrable (fun x : ℝ => x) (ν₁ : Measure ℝ))
    (hν₂ : Integrable (fun x : ℝ => x) (ν₂ : Measure ℝ))
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {a b c c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ z, f (affine a b c z) ∂((μ₁ : Measure ℝ).prod (μ₂ : Measure ℝ))) -
      (∫ z, f (affine a b c' z) ∂((ν₁ : Measure ℝ).prod (ν₂ : Measure ℝ))) ≤
      a * wOne μ₁ ν₁ + b * wOne μ₂ ν₂ + |c - c'| := by
  have h₁ := affine_test_first hμ₁ hν₁ hμ₂ hf (b := b) (c := c) ha
  have h₂ := affine_test_first hμ₂ hν₂ hν₁ hf (b := a) (c := c) hb
  have he (z : ℝ × ℝ) : affine b a c z.swap = affine a b c z := by
    simp only [affine, Prod.fst_swap, Prod.snd_swap, add_comm (b * z.2)]
  have hswap (κ : ProbabilityMeasure ℝ) :
      (∫ z, f (affine a b c z) ∂((ν₁ : Measure ℝ).prod (κ : Measure ℝ))) =
        ∫ z, f (affine b a c z) ∂((κ : Measure ℝ).prod (ν₁ : Measure ℝ)) := by
    simpa only [he] using integral_prod_swap (μ := (κ : Measure ℝ)) (ν := (ν₁ : Measure ℝ))
      (fun z => f (affine b a c z))
  rw [← hswap μ₂, ← hswap ν₂] at h₂
  have h₃ :
      (∫ z, f (affine a b c z) ∂((ν₁ : Measure ℝ).prod (ν₂ : Measure ℝ))) -
        (∫ z, f (affine a b c' z) ∂((ν₁ : Measure ℝ).prod (ν₂ : Measure ℝ))) ≤ |c - c'| := by
    rw [← integral_sub (integrable_lipschitz_comp hf (integrable_affine hν₁ hν₂ a b c))
      (integrable_lipschitz_comp hf (integrable_affine hν₁ hν₂ a b c'))]
    calc
      _ ≤ ∫ _ : ℝ × ℝ, |c - c'| ∂((ν₁ : Measure ℝ).prod (ν₂ : Measure ℝ)) := by
        refine integral_mono
          ((integrable_lipschitz_comp hf (integrable_affine hν₁ hν₂ a b c)).sub
            (integrable_lipschitz_comp hf (integrable_affine hν₁ hν₂ a b c')))
          (integrable_const _) fun z => ?_
        refine (le_abs_self _).trans ?_
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul, affine, add_sub_add_left_eq_sub]
          using hf.dist_le_mul (affine a b c z) (affine a b c' z)
      _ = _ := by simp
  linarith

private lemma wTwo_tendsto_of_Icc {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ n, ∀ᵐ x ∂(μs n : Measure ℝ), x ∈ Set.Icc a b)
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc a b)
    (h : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n => wasserstein 2 (μs n) μ) atTop (𝓝 0) := by
  have hc : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
  have he {ν : ProbabilityMeasure ℝ} (hν : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc a b) :
      ∫⁻ x, edist (0 : ℝ) x ^ (2 : ℝ) ∂(ν : Measure ℝ) =
        ENNReal.ofReal (∫ x, x ^ 2 ∂(ν : Measure ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_Icc hν hc)
      (Eventually.of_forall fun x => sq_nonneg x)]
    congr 1
    funext x
    rw [edist_comm, eDist_eq_eNorm_sub, sub_zero, Real.eNorm_eq_ofReal_abs]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]
  have hfinite {ν : ProbabilityMeasure ℝ} (hν : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc a b) :
      ∫⁻ x, edist (0 : ℝ) x ^ (2 : ℝ) ∂(ν : Measure ℝ) < ∞ := by
    rw [he hν]
    exact ENNReal.ofReal_lt_top
  refine (tendsto_wasserstein_iff (by norm_num : (1 : ℝ) ≤ 2) (0 : ℝ) μs μ
    (fun n => hfinite (hs n)) (hfinite hμ)).2 ⟨h, ?_⟩
  simp_rw [he (hs _), he hμ]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (integral_tendsto_of_Icc hab hs hμ h hc)

private lemma wOne_tendsto_of_unit {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hs : ∀ n, ∀ᵐ x ∂(μs n : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (h : Tendsto μs atTop (𝓝 μ)) : Tendsto (fun n => wOne (μs n) μ) atTop (𝓝 0) := by
  apply (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (wTwo_tendsto_of_Icc zero_le_one hs hμ h) (fun _ => bot_le)
    (fun n => wasserstein_mono one_pos (by norm_num) (μs n) μ)

/-! ## The smoothing transform and its fixed point -/

private noncomputable def smoothMap (c : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  affine (z.1 ^ 4) ((1 - z.1) ^ 4) (c z.1) z.2

private lemma smoothMap_continuous {c : ℝ → ℝ} (hc : Continuous c) :
    Continuous (smoothMap c) := by
  unfold smoothMap affine
  fun_prop

private noncomputable def smoothLaw (ρ : ProbabilityMeasure ℝ) (c : ℝ → ℝ)
    (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  (ρ.prod (μ.prod μ)).map (smoothMap c)

private lemma smoothLaw_continuous {c : ℝ → ℝ} (hc : Continuous c) :
    Continuous (fun s : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ => smoothLaw s.1 c s.2) :=
  (ProbabilityMeasure.continuous_map (smoothMap_continuous hc)).comp
    (ProbabilityMeasure.continuous_prod.comp
      (continuous_fst.prodMk (ProbabilityMeasure.continuous_prod.comp
        (continuous_snd.prodMk continuous_snd))))

private lemma integrable_smoothMap {ρ μ : ProbabilityMeasure ℝ}
    (hρ : ∀ᵐ x ∂(ρ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    {c : ℝ → ℝ} (hc : Continuous c) :
    Integrable (smoothMap c) ((ρ : Measure ℝ).prod ((μ : Measure ℝ).prod (μ : Measure ℝ))) := by
  have h₁ : Integrable (fun t : ℝ => t ^ 4) (ρ : Measure ℝ) :=
    integrable_of_Icc hρ (by fun_prop)
  have h₂ : Integrable (fun t : ℝ => (1 - t) ^ 4) (ρ : Measure ℝ) :=
    integrable_of_Icc hρ (by fun_prop)
  exact ((h₁.mul_prod (hμ.comp_fst (μ : Measure ℝ))).add
    (h₂.mul_prod (hμ.comp_snd (μ : Measure ℝ)))).add
      ((integrable_of_Icc hρ hc).comp_fst ((μ : Measure ℝ).prod (μ : Measure ℝ)))

private lemma integrable_id_smoothLaw {ρ μ : ProbabilityMeasure ℝ}
    (hρ : ∀ᵐ x ∂(ρ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    {c : ℝ → ℝ} (hc : Continuous c) :
    Integrable (fun x : ℝ => x) (smoothLaw ρ c μ : Measure ℝ) := by
  rw [smoothLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_prod]
  exact (integrable_map_measure continuous_id.aestronglyMeasurable
    (smoothMap_continuous hc).measurable.aemeasurable).2 (integrable_smoothMap hρ hμ hc)

private noncomputable def splitCoefficient (ρ : ProbabilityMeasure ℝ) : ℝ :=
  ∫ t, t ^ 4 + (1 - t) ^ 4 ∂(ρ : Measure ℝ)

private lemma splitCoefficient_nonneg (ρ : ProbabilityMeasure ℝ) :
    0 ≤ splitCoefficient ρ := integral_nonneg fun _ => by positivity

private lemma betaCoefficient_lt_one {β : ℝ} (hβ : 0 ≤ β) :
    splitCoefficient (betaLaw β hβ) < 1 := by
  let ρ := betaLaw β hβ
  have hρ : ∀ᵐ x ∂(ρ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_beta_unit β hβ).mono fun _ h => ⟨h.1.le, h.2.le⟩
  let g (t : ℝ) := 1 - (t ^ 4 + (1 - t) ^ 4)
  have hpos : ∀ᵐ x ∂(ρ : Measure ℝ), 0 < g x := by
    filter_upwards [ae_beta_unit β hβ] with t ht
    have h₁ := pow_lt_self_of_lt_one₀ ht.1 ht.2 (by decide : 1 < (4 : ℕ))
    have h₂ := pow_lt_self_of_lt_one₀ (sub_pos.2 ht.2) (by linarith [ht.1] : 1 - t < 1)
      (by decide : 1 < (4 : ℕ))
    unfold g
    linarith
  have hgi : Integrable g (ρ : Measure ℝ) := integrable_of_Icc hρ (by unfold g; fun_prop)
  have h : 0 < ∫ x, g x ∂(ρ : Measure ℝ) := by
    apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) hgi).2
    have hs : Function.support g ∈ ae (ρ : Measure ℝ) := hpos.mono fun _ h => ne_of_gt h
    have hm : MeasurableSet (Function.support g) :=
      (measurableSet_eq_fun
        (show Continuous g by unfold g; fun_prop).measurable measurable_const).compl
    rw [(mem_ae_iff_prob_eq_one hm).1 hs]
    exact zero_lt_one
  rw [show (∫ x, g x ∂(ρ : Measure ℝ)) = 1 - splitCoefficient ρ from by
    unfold g splitCoefficient
    rw [integral_sub (integrable_const 1) (integrable_of_Icc hρ (by fun_prop))]
    simp] at h
  linarith

private lemma smooth_wOne_le {ρ μ ν : ProbabilityMeasure ℝ}
    (hρ : ∀ᵐ x ∂(ρ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    {c : ℝ → ℝ} (hc : Continuous c) :
    wOne (smoothLaw ρ c μ) (smoothLaw ρ c ν) ≤ splitCoefficient ρ * wOne μ ν := by
  refine wOne_le_of_tests (integrable_id_smoothLaw hρ hμ hc) (integrable_id_smoothLaw hρ hν hc)
    (mul_nonneg (splitCoefficient_nonneg _) (wOne_nonneg _ _)) fun f hf => ?_
  have h₁ := integrable_lipschitz_comp hf (integrable_smoothMap hρ hμ hc)
  have h₂ := integrable_lipschitz_comp hf (integrable_smoothMap hρ hν hc)
  simp only [smoothLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    integral_map (smoothMap_continuous hc).measurable.aemeasurable
      hf.continuous.aestronglyMeasurable]
  rw [integral_prod _ h₁, integral_prod _ h₂,
    ← integral_sub h₁.integral_prod_left h₂.integral_prod_left, splitCoefficient,
    ← integral_mul_const]
  apply integral_mono (h₁.integral_prod_left.sub h₂.integral_prod_left)
    ((integrable_of_Icc hρ (by fun_prop : Continuous fun t : ℝ => t ^ 4 + (1 - t) ^ 4)).mul_const _)
  intro t
  have h := affine_test_le hμ hμ hν hν hf (c := c t) (c' := c t)
    (by positivity : 0 ≤ t ^ 4) (by positivity : 0 ≤ (1 - t) ^ 4)
  rw [sub_self, abs_zero, add_zero, ← add_mul] at h
  exact h

private lemma ae_rawSmooth_unit {ρ μ : ProbabilityMeasure ℝ}
    (hρ : ∀ᵐ x ∂(ρ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂(smoothLaw ρ rawToll μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 := by
  change ∀ᵐ x ∂((ρ : Measure ℝ).prod ((μ : Measure ℝ).prod (μ : Measure ℝ))).map
    rawTransform, x ∈ Set.Icc (0 : ℝ) 1
  refine (ae_map_iff rawTransform_continuous.measurable.aemeasurable
    (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))).2 ?_
  filter_upwards [
    Measure.quasiMeasurePreserving_fst.ae hρ,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hμ),
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae hμ)] with z ht hx hy
  exact rawTransform_mem_unit ht hx hy

private lemma isCompact_unitLaws :
    IsCompact {μ : ProbabilityMeasure ℝ | ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1} := by
  let lift (ν : ProbabilityMeasure I) : ProbabilityMeasure ℝ := ν.map Subtype.val
  have hcompact : IsCompact (Set.range lift) :=
    isCompact_range (ProbabilityMeasure.continuous_map continuous_subtype_val)
  convert hcompact using 1
  ext μ
  change (∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1) ↔ μ ∈ Set.range lift
  constructor
  · intro hμ
    let clip (x : ℝ) : I := ⟨max 0 (min 1 x),
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
    have hm : Measurable clip :=
      (show Measurable (fun x : ℝ => max 0 (min 1 x)) by fun_prop).subtype_mk
    refine ⟨μ.map clip, Subtype.ext ?_⟩
    change ((μ.map clip).map Subtype.val : Measure ℝ) = _
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_subtype_coe hm]
    trans Measure.map id (μ : Measure ℝ)
    · apply Measure.map_congr
      filter_upwards [hμ] with x hx
      change max 0 (min 1 x) = x
      rw [min_eq_right hx.2, max_eq_right hx.1]
    · exact Measure.map_id
  · rintro ⟨ν, rfl⟩
    change ∀ᵐ x ∂(ν.map Subtype.val : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))).2
        (Eventually.of_forall fun x : I => x.2)

private lemma tendsto_of_wOne_tendsto {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hs : ∀ n, Integrable (fun x : ℝ => x) (μs n : Measure ℝ))
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (h : Tendsto (fun n => wOne (μs n) μ) atTop (𝓝 0)) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_tendsto_wasserstein (p := 1) le_rfl
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  simpa only [ENNReal.ofReal_zero] using
    ht.congr' (Eventually.of_forall fun n => ofReal_wOne (hs n) hμ)

private lemma rawToll_continuous : Continuous rawToll := by
  unfold rawToll
  fun_prop

private lemma exists_rawFixedLaw {ρ : ProbabilityMeasure ℝ}
    (hρ : ∀ᵐ x ∂(ρ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (hg : splitCoefficient ρ < 1) :
    ∃ μ : ProbabilityMeasure ℝ,
      (∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1) ∧ smoothLaw ρ rawToll μ = μ := by
  let F := smoothLaw ρ rawToll
  have hF : Continuous F :=
    (smoothLaw_continuous rawToll_continuous).comp (continuous_const.prodMk continuous_id)
  let v (n : ℕ) : ProbabilityMeasure ℝ := (F^[n]) (diracProba 0)
  have hv_succ (n : ℕ) : v (n + 1) = F (v n) := Function.iterate_succ_apply' _ _ _
  have hv (n : ℕ) : ∀ᵐ x ∂(v n : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 := by
    induction n with
    | zero =>
      change ∀ᵐ x ∂Measure.dirac (0 : ℝ), x ∈ Set.Icc (0 : ℝ) 1
      rw [ae_dirac_eq, Filter.eventually_pure]
      exact ⟨le_rfl, zero_le_one⟩
    | succ n ih => rw [hv_succ]; exact ae_rawSmooth_unit hρ ih
  have hi (n : ℕ) : Integrable (fun x : ℝ => x) (v n : Measure ℝ) :=
    integrable_of_Icc (hv n) continuous_id
  have hstep (n : ℕ) :
      wOne (v (n + 1)) (v n) ≤ (splitCoefficient ρ) ^ n * wOne (v 1) (v 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = wOne (F (v (n + 1))) (F (v n)) := congrArg₂ wOne (hv_succ (n + 1)) (hv_succ n)
        _ ≤ splitCoefficient ρ * wOne (v (n + 1)) (v n) :=
          smooth_wOne_le hρ (hi (n + 1)) (hi n) rawToll_continuous
        _ ≤ _ := by
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left ih (splitCoefficient_nonneg ρ)
  have he : Tendsto (fun n => wOne (v (n + 1)) (v n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => wOne_nonneg _ _) hstep
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (splitCoefficient_nonneg ρ) hg).mul_const
        (wOne (v 1) (v 0))
  obtain ⟨μ, hμ, subseq, hsubseq, hconv⟩ := isCompact_unitLaws.tendsto_subseq hv
  refine ⟨μ, hμ, ?_⟩
  have hiμ := integrable_of_Icc hμ (continuous_id : Continuous fun x : ℝ => x)
  have hdist := wOne_tendsto_of_unit (fun n => hv (subseq n)) hμ hconv
  have hsum := (he.comp hsubseq.tendsto_atTop).add hdist
  have hshift : Tendsto (fun n => wOne (v (subseq n + 1)) μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => wOne_nonneg _ _) (fun n => wOne_triangle (hi _) (hi (subseq n)) hiμ)
    simpa only [Function.comp_apply, add_zero] using hsum
  have hleft := tendsto_of_wOne_tendsto (fun n => hi (subseq n + 1)) hiμ hshift
  have hright : Tendsto (fun n => v (subseq n + 1)) atTop (𝓝 (F μ)) := by
    exact (hF.continuousAt.tendsto.comp hconv).congr'
      (Eventually.of_forall fun n => (hv_succ (subseq n)).symm)
  exact tendsto_nhds_unique hright hleft

/-! ## Convergence of the normalized recursion -/

private lemma wOne_le_one {μ ν : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1) : wOne μ ν ≤ 1 := by
  have h := wasserstein_le_of_isCoupling (p := 1) zero_le_one (isCoupling_prod μ ν)
  simp only [one_div_one, ENNReal.rpow_one, ProbabilityMeasure.toMeasure_prod] at h
  have he : wasserstein 1 μ ν ≤ 1 := h.trans <| by
    calc
      _ ≤ ∫⁻ _ : ℝ × ℝ, 1 ∂((μ : Measure ℝ).prod (ν : Measure ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
          Measure.quasiMeasurePreserving_snd.ae hν] with z hx hy
        rw [edist_dist, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      _ = _ := by simp
  simpa only [wOne, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top he

private lemma smoothLaw_split {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (μ : ProbabilityMeasure ℝ) :
    smoothLaw (splitLaw hβ m) rawToll μ =
      splitMixture hβ (fun k : Fin (m + 1) =>
        (μ.prod μ).map (fun z => rawTransform ((splitRatio m k : ℝ), z))) := by
  apply Subtype.ext
  change (smoothLaw _ _ _ : Measure ℝ) = Measure.sum _
  have hmeas := rawTransform_continuous.measurable
  rw [smoothLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_prod]
  change Measure.map rawTransform ((Measure.sum _).prod _) = _
  rw [Measure.prod_sum_left, Measure.map_sum hmeas.aemeasurable]
  congr 1
  funext k
  rw [Measure.prod_smul_left, Measure.map_smul _ hmeas.aemeasurable]
  congr 1
  change Measure.map rawTransform ((Measure.dirac (splitRatio m k : ℝ)).prod _) =
    (((μ.prod μ).map fun z => rawTransform ((splitRatio m k : ℝ), z)) : Measure ℝ)
  rw [Measure.dirac_prod, Measure.map_map hmeas measurable_prodMk_left,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  rfl

private lemma splitCoefficient_eq_sum {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    splitCoefficient (splitLaw hβ m) = ∑ k : Fin (m + 1), splitWeight β m k *
      ((splitRatio m k : ℝ) ^ 4 + (1 - (splitRatio m k : ℝ)) ^ 4) := by
  unfold splitCoefficient splitLaw
  have hint (k : Fin (m + 1)) : Integrable (fun t : ℝ => t ^ 4 + (1 - t) ^ 4)
      (splitDirac m k : Measure ℝ) :=
    integrable_dirac (by simp)
  rw [integral_splitMixture hβ hint]
  apply Finset.sum_congr rfl
  intro k _
  change splitWeight β m k * (∫ t, t ^ 4 + (1 - t) ^ 4 ∂Measure.dirac (splitRatio m k : ℝ)) = _
  rw [integral_dirac]

private lemma splitRatio_eq {m : ℕ} (k : Fin (m + 1)) :
    (splitRatio m k : ℝ) = (leftSize k : ℝ) / ((m + 2 : ℕ) : ℝ) := by
  simp [splitRatio, leftSize]

private lemma one_sub_splitRatio {m : ℕ} (k : Fin (m + 1)) :
    1 - (splitRatio m k : ℝ) = ((m + 2 - leftSize k : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
  rw [splitRatio_eq, Nat.cast_sub (by have := (leftSize_le k).2; omega)]
  have h : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma compare_splitMixture {β : ℝ} (hβ : 0 ≤ β) (μs : ℕ → ProbabilityMeasure ℝ)
    (hs : ∀ n, ∀ᵐ x ∂(μs n : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    {μ : ProbabilityMeasure ℝ} (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) :
    wOne (splitMixture hβ (fun k : Fin (m + 1) =>
      ((μs (leftSize k)).prod (μs (m + 2 - leftSize k))).map (splitAffine k)))
      (smoothLaw (splitLaw hβ m) rawToll μ) ≤
      (∑ k : Fin (m + 1), splitWeight β m k *
        ((splitRatio m k : ℝ) ^ 4 * wOne (μs (leftSize k)) μ +
          (1 - (splitRatio m k : ℝ)) ^ 4 * wOne (μs (m + 2 - leftSize k)) μ)) +
        1 / ((m + 2 : ℕ) : ℝ) := by
  let A (k : Fin (m + 1)) :=
    ((μs (leftSize k)).prod (μs (m + 2 - leftSize k))).map (splitAffine k)
  let B (k : Fin (m + 1)) :=
    (μ.prod μ).map (fun z => rawTransform ((splitRatio m k : ℝ), z))
  have hi (n : ℕ) := integrable_of_Icc (hs n) (continuous_id : Continuous fun x : ℝ => x)
  have hμi := integrable_of_Icc hμ (continuous_id : Continuous fun x : ℝ => x)
  have hA (k : Fin (m + 1)) : Integrable (fun x : ℝ => x) (A k : Measure ℝ) := by
    dsimp only [A]
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    refine (integrable_map_measure continuous_id.aestronglyMeasurable
      (splitAffine_continuous k).measurable.aemeasurable).2 ?_
    exact integrable_affine (hi _) (hi _) _ _ _
  have hB (k : Fin (m + 1)) : Integrable (fun x : ℝ => x) (B k : Measure ℝ) := by
    have hb : Continuous (fun z : ℝ × ℝ => rawTransform ((splitRatio m k : ℝ), z)) :=
      rawTransform_continuous.comp (continuous_const.prodMk continuous_id)
    dsimp only [B]
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    refine (integrable_map_measure continuous_id.aestronglyMeasurable
      hb.measurable.aemeasurable).2 ?_
    exact integrable_affine hμi hμi ((splitRatio m k : ℝ) ^ 4)
      ((1 - (splitRatio m k : ℝ)) ^ 4) (rawToll (splitRatio m k))
  have hAi : Integrable (fun x : ℝ => x) (splitMixture hβ A : Measure ℝ) := by
    change Integrable _ (Measure.sum _)
    rw [Measure.sum_fintype, integrable_finsetSum_measure]
    exact fun k _ => (hA k).smul_measure ENNReal.ofReal_ne_top
  refine wOne_le_of_tests hAi
    (integrable_id_smoothLaw (ae_split_unit hβ m) hμi rawToll_continuous)
    (add_nonneg (Finset.sum_nonneg fun k _ =>
      mul_nonneg (splitWeight_nonneg hβ m k)
        (add_nonneg (mul_nonneg (by positivity) (wOne_nonneg _ _))
          (mul_nonneg (by positivity) (wOne_nonneg _ _)))) (by positivity)) fun f hf => ?_
  rw [smoothLaw_split]
  change (∫ x, f x ∂(splitMixture hβ A : Measure ℝ)) -
    (∫ x, f x ∂(splitMixture hβ B : Measure ℝ)) ≤ _
  rw [integral_splitMixture hβ (fun k => integrable_lipschitz_comp hf (hA k)),
    integral_splitMixture hβ (fun k => integrable_lipschitz_comp hf (hB k)),
    ← Finset.sum_sub_distrib]
  let C (k : Fin (m + 1)) := (splitRatio m k : ℝ) ^ 4 * wOne (μs (leftSize k)) μ +
    (1 - (splitRatio m k : ℝ)) ^ 4 * wOne (μs (m + 2 - leftSize k)) μ
  calc
    _ ≤ ∑ k : Fin (m + 1), splitWeight β m k * (C k + 1 / ((m + 2 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (splitWeight_nonneg hβ m k)
      have hb : Continuous (fun z : ℝ × ℝ => rawTransform ((splitRatio m k : ℝ), z)) :=
        rawTransform_continuous.comp (continuous_const.prodMk continuous_id)
      simp only [A, B, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
        integral_map (splitAffine_continuous k).measurable.aemeasurable
          hf.continuous.aestronglyMeasurable,
        integral_map hb.measurable.aemeasurable hf.continuous.aestronglyMeasurable]
      have ht := affine_test_le (hi (leftSize k)) (hi (m + 2 - leftSize k))
        hμi hμi hf (c := quartetToll (m + 2) (leftSize k) / ((m + 2 : ℕ) : ℝ) ^ 4)
        (c' := rawToll (splitRatio m k))
        (by positivity : 0 ≤ (splitRatio m k : ℝ) ^ 4)
        (by positivity : 0 ≤ (1 - (splitRatio m k : ℝ)) ^ 4)
      have htol : |quartetToll (m + 2) (leftSize k) / ((m + 2 : ℕ) : ℝ) ^ 4 -
          rawToll (splitRatio m k)| ≤ 1 / ((m + 2 : ℕ) : ℝ) := by
        rw [splitRatio_eq]
        exact rawToll_error (by omega) (by have := (leftSize_le k).2; omega)
      exact ht.trans (by change C k + _ ≤ C k + _; linarith)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_splitWeight hβ,
      one_mul, C]

private lemma tendsto_recursion_error {β : ℝ} (hβ : 0 ≤ β)
    (d e : ℕ → ℝ) (hd₀ : ∀ n, 0 ≤ d n) (hd₁ : ∀ n, d n ≤ 1)
    (he : Tendsto e atTop (𝓝 0))
    (hrec : ∀ m : ℕ, 2 ≤ m →
      d (m + 2) ≤ (∑ k : Fin (m + 1), splitWeight β m k *
        ((splitRatio m k : ℝ) ^ 4 * d (leftSize k) +
          (1 - (splitRatio m k : ℝ)) ^ 4 * d (m + 2 - leftSize k))) + e m) :
    Tendsto d atTop (𝓝 0) := by
  let L := limsup d atTop
  let c := splitCoefficient (betaLaw β hβ)
  have hc : Tendsto (fun m => splitCoefficient (splitLaw hβ m)) atTop (𝓝 c) :=
    integral_tendsto_of_Icc zero_le_one (ae_split_unit hβ)
      ((ae_beta_unit β hβ).mono fun _ ht => ⟨ht.1.le, ht.2.le⟩)
      (tendsto_splitLaw hβ) (by fun_prop)
  have hdUpper : IsBoundedUnder (· ≤ ·) atTop d := isBoundedUnder_of ⟨1, hd₁⟩
  have hdLower : IsBoundedUnder (· ≥ ·) atTop d := isBoundedUnder_of ⟨0, hd₀⟩
  have hL : 0 ≤ L := le_limsup_of_le hdUpper fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact (hd₀ n).trans hn
  have hbound (ε : ℝ) (hε : 0 < ε) : L ≤ (L + ε) * c := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt
      (show limsup d atTop < L + ε by linarith) hdUpper)
    -- A subtree below the cutoff has coefficient at most this fourth power.
    let small (m : ℕ) := ((N : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ 4
    have hsmall : Tendsto small atTop (𝓝 0) := by
      simpa only [small, Function.comp_apply, zero_pow (by decide : (4 : ℕ) ≠ 0)] using
        ((tendsto_const_div_atTop_nhds_zero_nat (N : ℝ)).comp (tendsto_add_atTop_nat 2)).pow 4
    have hpiece (m i : ℕ) :
        (((i : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ 4) * d i ≤
          (((i : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ 4) * (L + ε) + small m := by
      by_cases hNi : N ≤ i
      · have := mul_le_mul_of_nonneg_left (hN i hNi).le
          (show 0 ≤ ((i : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ 4 by positivity)
        exact this.trans (le_add_of_nonneg_right (by unfold small; positivity))
      · have hiN : (i : ℝ) ≤ N := by exact_mod_cast (show i ≤ N by omega)
        calc
          _ ≤ (((i : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ 4) := mul_le_of_le_one_right (by positivity) (hd₁ i)
          _ ≤ small m := by unfold small; gcongr
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
    have henv (m : ℕ) (hm : 2 ≤ m) :
        d (m + 2) ≤ splitCoefficient (splitLaw hβ m) * (L + ε) + 2 * small m + e m := by
      refine (hrec m hm).trans (add_le_add ?_ le_rfl)
      calc
        _ ≤ ∑ k : Fin (m + 1), splitWeight β m k *
            (((splitRatio m k : ℝ) ^ 4 + (1 - (splitRatio m k : ℝ)) ^ 4) * (L + ε) +
              2 * small m) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
            (splitWeight_nonneg hβ m k)
          have hleft := hpiece m (leftSize k)
          have hright := hpiece m (m + 2 - leftSize k)
          rw [← splitRatio_eq k] at hleft
          rw [← one_sub_splitRatio k] at hright
          linarith
        _ = (∑ k : Fin (m + 1), splitWeight β m k *
            ((splitRatio m k : ℝ) ^ 4 + (1 - (splitRatio m k : ℝ)) ^ 4)) * (L + ε) +
            (∑ k : Fin (m + 1), splitWeight β m k) * (2 * small m) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [← splitCoefficient_eq_sum, sum_splitWeight hβ, one_mul]
    have hlim : Tendsto (fun m => splitCoefficient (splitLaw hβ m) * (L + ε) + 2 * small m + e m)
        atTop (𝓝 ((L + ε) * c)) := by
      simpa only [mul_zero, add_zero, mul_comm c] using
        ((hc.mul_const (L + ε)).add (hsmall.const_mul 2)).add he
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hδ' : (L + ε) * c < (L + ε) * c + δ := by linarith
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually_lt_const hδ')
    apply limsup_le_of_le hdLower.isCoboundedUnder_le
    refine eventually_atTop.2 ⟨M + 4, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (henv m (by omega)).trans (hM m (by omega)).le
  have hcL : L ≤ L * c := by
    have ht : Tendsto (fun n : ℕ => (L + 1 / ((n : ℝ) + 1)) * c) atTop (𝓝 (L * c)) := by
      simpa only [add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_add L).mul_const c
    exact ge_of_tendsto ht
      (Eventually.of_forall fun n =>
        hbound (1 / ((n : ℝ) + 1))
          (div_pos one_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)))
  have hL₀ : L = 0 := by
    by_contra! h
    have hc₁ : 0 < 1 - c := sub_pos.2 (betaCoefficient_lt_one hβ)
    nlinarith [mul_pos (lt_of_le_of_ne hL (Ne.symm h)) hc₁]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt
    (show limsup d atTop < ε by change L < ε; rwa [hL₀]) hdUpper)
  exact ⟨N, fun n hn => by simpa [Real.dist_eq, abs_of_nonneg (hd₀ n)] using hN n hn⟩

private lemma normalizedLaw_tendsto {β : ℝ} (hβ : 0 ≤ β) (μs : ℕ → ProbabilityMeasure ℝ)
    (hs : ∀ n, ∀ᵐ x ∂(μs n : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    {μ : ProbabilityMeasure ℝ} (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (hfix : smoothLaw (betaLaw β hβ) rawToll μ = μ)
    (hrec : ∀ m : ℕ, 2 ≤ m →
      μs (m + 2) = splitMixture hβ (fun k : Fin (m + 1) =>
        ((μs (leftSize k)).prod (μs (m + 2 - leftSize k))).map (splitAffine k))) :
    Tendsto μs atTop (𝓝 μ) := by
  have hi (n : ℕ) := integrable_of_Icc (hs n) (continuous_id : Continuous fun x : ℝ => x)
  have hμi := integrable_of_Icc hμ (continuous_id : Continuous fun x : ℝ => x)
  apply tendsto_of_wOne_tendsto hi hμi
  let proxy (m : ℕ) := smoothLaw (splitLaw hβ m) rawToll μ
  have hproxy : Tendsto proxy atTop (𝓝 μ) := by
    rw [← hfix]
    exact (smoothLaw_continuous rawToll_continuous).continuousAt.tendsto.comp
      ((tendsto_splitLaw hβ).prodMk_nhds tendsto_const_nhds)
  have hp (m : ℕ) := ae_rawSmooth_unit (ae_split_unit hβ m) hμ
  let e (m : ℕ) := 1 / ((m + 2 : ℕ) : ℝ) + wOne (proxy m) μ
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Function.comp_apply, add_zero] using
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)).add
        (wOne_tendsto_of_unit hp hμ hproxy)
  refine tendsto_recursion_error hβ (fun n => wOne (μs n) μ) e
    (fun _ => wOne_nonneg _ _) (fun n => wOne_le_one (hs n) hμ) he fun m hm => ?_
  refine (wOne_triangle (hi (m + 2)) (integrable_of_Icc (hp m) continuous_id) hμi).trans ?_
  have hb : wOne (μs (m + 2)) (proxy m) ≤
      (∑ k : Fin (m + 1), splitWeight β m k *
        ((splitRatio m k : ℝ) ^ 4 * wOne (μs (leftSize k)) μ +
          (1 - (splitRatio m k : ℝ)) ^ 4 * wOne (μs (m + 2 - leftSize k)) μ)) +
        1 / ((m + 2 : ℕ) : ℝ) := by
    rw [hrec m hm]
    exact compare_splitMixture hβ μs hs hμ m
  unfold e
  calc
    _ ≤ _ := add_le_add hb le_rfl
    _ = _ := by ring

/-! ## Centering and uniqueness of the limit law -/

private lemma beta_toll_mean {β : ℝ} (hβ : 0 ≤ β) :
    (∫ t, rawToll t ∂(betaLaw β hβ : Measure ℝ)) =
      (1 - splitCoefficient (betaLaw β hβ)) * quartetFixedConst β := by
  let a := β + 1
  let ρ := betaLaw β hβ
  have ha : 0 < a := by dsimp [a]; positivity
  have hρ : ∀ᵐ x ∂(ρ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_beta_unit β hβ).mono fun _ h => ⟨h.1.le, h.2.le⟩
  let s (t : ℝ) := t * (1 - t)
  have hs : Continuous s := by unfold s; fun_prop
  have hi := integrable_of_Icc hρ hs
  have hi₂ : Integrable (fun t => s t ^ 2) (ρ : Measure ℝ) :=
    integrable_of_Icc hρ (hs.pow 2)
  have hm₁ : (∫ t, s t ∂(ρ : Measure ℝ)) =
      (Polynomial.eval a (ascPochhammer ℝ 1)) ^ 2 /
        Polynomial.eval (a + a) (ascPochhammer ℝ 2) := by
    change (∫ t, s t ∂betaMeasure a a) = _
    simpa only [s, pow_one, pow_two] using
      (integral_pow_mul_one_sub_pow_betaMeasure ha ha 1 1).trans
        (beta_add_nat_div_beta ha ha 1 1)
  have hm₂ : (∫ t, s t ^ 2 ∂(ρ : Measure ℝ)) =
      (Polynomial.eval a (ascPochhammer ℝ 2)) ^ 2 /
        Polynomial.eval (a + a) (ascPochhammer ℝ 4) := by
    change (∫ t, s t ^ 2 ∂betaMeasure a a) = _
    simp_rw [s, mul_pow]
    rw [integral_pow_mul_one_sub_pow_betaMeasure ha ha 2 2, beta_add_nat_div_beta ha ha 2 2,
      pow_two]
  change (∫ t, rawToll t ∂(ρ : Measure ℝ)) = _
  have hraw : (∫ t, rawToll t ∂(ρ : Measure ℝ)) = (∫ t, s t ^ 2 ∂(ρ : Measure ℝ)) / 4 := by
    simp_rw [show ∀ t, rawToll t = s t ^ 2 / 4 by intro t; unfold rawToll s; ring]
    rw [integral_div]
  have hg : splitCoefficient ρ =
      1 - 4 * (∫ t, s t ∂(ρ : Measure ℝ)) + 2 * ∫ t, s t ^ 2 ∂(ρ : Measure ℝ) := by
    unfold splitCoefficient
    simp_rw [show ∀ t : ℝ, t ^ 4 + (1 - t) ^ 4 = 1 - 4 * s t + 2 * s t ^ 2 by
      intro t
      unfold s
      ring]
    have he := integral_add ((integrable_const (1 : ℝ)).sub (hi.const_mul 4)) (hi₂.const_mul 2)
    simp only [Pi.sub_apply] at he
    rw [he, integral_sub (integrable_const 1) (hi.const_mul 4),
      integral_const_mul, integral_const_mul]
    simp
  rw [hraw, hg, hm₁, hm₂]
  norm_num [ascPochhammer_succ_eval, quartetFixedConst, a]
  have h₁ : β + 1 + (β + 1) ≠ 0 := by positivity
  have h₂ : β + 1 + (β + 1) + 1 ≠ 0 := by positivity
  have h₃ : β + 1 + (β + 1) + 2 ≠ 0 := by positivity
  have h₄ : β + 1 + (β + 1) + 3 ≠ 0 := by positivity
  have h₅ : 7 * β + 18 ≠ 0 := by positivity
  field_simp
  ring

private lemma rawFixed_mean {β : ℝ} (hβ : 0 ≤ β) {μ : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (hfix : smoothLaw (betaLaw β hβ) rawToll μ = μ) :
    ∫ x, x ∂(μ : Measure ℝ) = quartetFixedConst β := by
  let ρ := betaLaw β hβ
  have hρ : ∀ᵐ x ∂(ρ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_beta_unit β hβ).mono fun _ h => ⟨h.1.le, h.2.le⟩
  have hi : Integrable (fun x : ℝ => x) (μ : Measure ℝ) :=
    integrable_of_Icc hμ continuous_id
  have h₁ : Integrable (fun t : ℝ => t ^ 4) (ρ : Measure ℝ) :=
    integrable_of_Icc hρ (by fun_prop)
  have h₂ : Integrable (fun t : ℝ => (1 - t) ^ 4) (ρ : Measure ℝ) :=
    integrable_of_Icc hρ (by fun_prop)
  have ht := integrable_of_Icc hρ rawToll_continuous
  have h := congrArg (fun ν : ProbabilityMeasure ℝ => ∫ x, x ∂(ν : Measure ℝ)) hfix
  simp only [smoothLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod] at h
  rw [integral_map (f := fun x : ℝ => x)
    (smoothMap_continuous rawToll_continuous).measurable.aemeasurable
      continuous_id.aestronglyMeasurable] at h
  change (∫ z : ℝ × ℝ × ℝ, z.1 ^ 4 * z.2.1 + (1 - z.1) ^ 4 * z.2.2 + rawToll z.1
      ∂((ρ : Measure ℝ).prod ((μ : Measure ℝ).prod (μ : Measure ℝ)))) = _ at h
  have hleft := h₁.mul_prod (hi.comp_fst (μ : Measure ℝ))
  have hright := h₂.mul_prod (hi.comp_snd (μ : Measure ℝ))
  have hsum := integral_add (hleft.add hright) (ht.comp_fst ((μ : Measure ℝ).prod (μ : Measure ℝ)))
  simp only [Pi.add_apply] at hsum
  rw [hsum, integral_add hleft hright,
    integral_prod_mul (fun t : ℝ => t ^ 4) (fun z : ℝ × ℝ => z.1),
    integral_prod_mul (fun t : ℝ => (1 - t) ^ 4) (fun z : ℝ × ℝ => z.2),
    integral_fun_fst (fun x : ℝ => x), integral_fun_snd (fun x : ℝ => x),
    integral_fun_fst rawToll] at h
  simp only [probReal_univ, one_smul] at h
  rw [← add_mul, ← integral_add h₁ h₂, ← splitCoefficient, beta_toll_mean hβ] at h
  have hprod :
      (1 - splitCoefficient ρ) * ((∫ x, x ∂(μ : Measure ℝ)) - quartetFixedConst β) = 0 := by
    linear_combination -h
  exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left
    (sub_ne_zero.2 (ne_of_gt (betaCoefficient_lt_one hβ))))

private noncomputable def centerShift (β : ℝ) (n : ℕ) : ℝ :=
  quartetCenter β * (n.choose 4 : ℝ) / (n : ℝ) ^ 4

private lemma tendsto_centerShift (β : ℝ) :
    Tendsto (centerShift β) atTop (𝓝 (quartetFixedConst β)) := by
  have hn : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 4 ≠ 0 :=
    (eventually_gt_atTop 0).mono fun n hn => by
      have h : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hn).1 (isEquivalent_descFactorial 4)
  convert h.const_mul (quartetCenter β / 24) using 1
  · funext n
    have hd : (n.descFactorial 4 : ℝ) = 24 * (n.choose 4 : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n 4
    change centerShift β n = quartetCenter β / 24 * ((n.descFactorial 4 : ℝ) / (n : ℝ) ^ 4)
    rw [centerShift, hd]
    ring
  · congr 1
    unfold quartetFixedConst quartetCenter
    rw [mul_one, div_div, mul_comm 24]

private lemma abs_centerShift_le (β : ℝ) (n : ℕ) : |centerShift β n| ≤ |quartetCenter β| := by
  unfold centerShift
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hchoose : (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast Nat.choose_le_pow n 4
  rw [mul_div_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n.choose 4 : ℝ) / (n : ℝ) ^ 4)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (by positivity)).2 hchoose)

private noncomputable def shiftLaw (c : ℝ) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  μ.map (fun x => x - c)

private lemma shiftLaw_continuous :
    Continuous (fun p : ℝ × ProbabilityMeasure ℝ => shiftLaw p.1 p.2) := by
  have hsub : Continuous (fun z : ℝ × ℝ => z.2 - z.1) := by fun_prop
  have he (c : ℝ) (μ : ProbabilityMeasure ℝ) :
      shiftLaw c μ = ((diracProba c).prod μ).map (fun z : ℝ × ℝ => z.2 - z.1) := by
    apply Subtype.ext
    change (shiftLaw c μ : Measure ℝ) = (_ : ProbabilityMeasure ℝ).toMeasure
    rw [shiftLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod]
    change _ = Measure.map _ ((Measure.dirac c).prod (μ : Measure ℝ))
    rw [Measure.dirac_prod, Measure.map_map hsub.measurable measurable_prodMk_left]
    rfl
  simp_rw [he]
  exact (ProbabilityMeasure.continuous_map hsub).comp
    (ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd))

private lemma quartetLaw_eq_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (β : ℝ) (Q : ℕ → Ω → ℕ) (hQmeas : ∀ n : ℕ, Measurable (Q n))
    (n : ℕ) : quartetLaw P β Q n = shiftLaw (centerShift β n) (normalizedLaw P Q n) := by
  apply Subtype.ext
  change (quartetLaw P β Q n : Measure ℝ) = (shiftLaw _ _ : Measure ℝ)
  have hQ : Measurable (fun ω => (Q n ω : ℝ)) := measurable_from_nat.comp (hQmeas n)
  have hs : Measurable (fun x : ℝ => x - centerShift β n) := by fun_prop
  have hn : Measurable (fun x : ℝ => x / (n : ℝ) ^ 4) := by fun_prop
  rw [shiftLaw, ProbabilityMeasure.toMeasure_map, normalizedLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hs hn]
  change P.map (centeredQuartet β Q n) = (P.map (fun ω => (Q n ω : ℝ))).map _
  rw [Measure.map_map (hs.comp hn) hQ]
  congr 1
  funext ω
  simp only [centeredQuartet, Function.comp_apply, centerShift, sub_div]

private noncomputable def centeredToll (c : ℝ) (t : ℝ) : ℝ :=
  rawToll t + c * (t ^ 4 + (1 - t) ^ 4) - c

private lemma centeredToll_continuous (c : ℝ) : Continuous (centeredToll c) := by
  unfold centeredToll rawToll
  fun_prop

private lemma centeredSmooth_eq (β : ℝ) :
    smoothMap (centeredToll (quartetFixedConst β)) = quartetFixedMap β := by
  funext z
  unfold smoothMap affine centeredToll rawToll quartetFixedMap
  ring

private lemma smoothLaw_shift (ρ μ : ProbabilityMeasure ℝ) (c : ℝ) :
    shiftLaw c (smoothLaw ρ rawToll μ) =
      smoothLaw ρ (centeredToll c) (shiftLaw c μ) := by
  let f (x : ℝ) := x - c
  have hf : Measurable f := by unfold f; fun_prop
  have hmap : Measurable (Prod.map f f) := by fun_prop
  have hmap' : Measurable (Prod.map id (Prod.map f f) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) := by fun_prop
  apply Subtype.ext
  change (shiftLaw c (smoothLaw ρ rawToll μ) : Measure ℝ) =
    (smoothLaw ρ (centeredToll c) (shiftLaw c μ) : Measure ℝ)
  simp only [shiftLaw, smoothLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map hf (smoothMap_continuous rawToll_continuous).measurable]
  change Measure.map (f ∘ rawTransform) _ =
    Measure.map _ ((ρ : Measure ℝ).prod (((μ : Measure ℝ).map f).prod ((μ : Measure ℝ).map f)))
  rw [Measure.map_prod_map _ _ hf hf]
  have hp :
      (ρ : Measure ℝ).prod (Measure.map (Prod.map f f) ((μ : Measure ℝ).prod (μ : Measure ℝ))) =
      Measure.map (Prod.map id (Prod.map f f)) ((ρ : Measure ℝ).prod
        ((μ : Measure ℝ).prod (μ : Measure ℝ))) := by
    rw [← Measure.map_prod_map _ _ measurable_id hmap, Measure.map_id]
  rw [hp, Measure.map_map (smoothMap_continuous (centeredToll_continuous c)).measurable hmap']
  congr 1
  funext z
  simp only [Function.comp_apply, f, rawTransform, smoothMap, centeredToll, affine,
    Prod.map_fst, Prod.map_snd, id_eq]
  ring

private lemma isQuartetFixedPoint_of_raw {β : ℝ} (hβ : 0 ≤ β) {μ : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (hfix : smoothLaw (betaLaw β hβ) rawToll μ = μ) :
    IsQuartetFixedPoint (shiftLaw (quartetFixedConst β) μ) β := by
  let c := quartetFixedConst β
  have he := smoothLaw_shift (betaLaw β hβ) μ c
  rw [hfix] at he
  refine ⟨?_, ?_, ?_⟩
  · have hh := congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ)) he.symm
    simp only [smoothLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      c, centeredSmooth_eq] at hh
    exact hh
  · have hm : Measurable (fun x : ℝ => x - c) := by fun_prop
    change (∫ x, x ∂(shiftLaw c μ : Measure ℝ)) = 0
    rw [shiftLaw, ProbabilityMeasure.toMeasure_map, integral_map (f := fun x : ℝ => x)
      hm.aemeasurable continuous_id.aestronglyMeasurable]
    rw [integral_sub (integrable_of_Icc hμ (f := fun x => x) continuous_id) (integrable_const c),
      rawFixed_mean hβ hμ hfix]
    simp [c]
  · have hm : Measurable (fun x : ℝ => x - c) := by fun_prop
    rw [shiftLaw, ProbabilityMeasure.toMeasure_map]
    exact (integrable_map_measure (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
      hm.aemeasurable).2 (integrable_of_Icc hμ (by fun_prop))

private lemma quartetFixedPoint_unique {β : ℝ} (hβ : 0 ≤ β) {μ ν : ProbabilityMeasure ℝ}
    (hμ : IsQuartetFixedPoint μ β) (hν : IsQuartetFixedPoint ν β) : μ = ν := by
  let ρ := betaLaw β hβ
  let c := centeredToll (quartetFixedConst β)
  have hρ : ∀ᵐ x ∂(ρ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_beta_unit β hβ).mono fun _ h => ⟨h.1.le, h.2.le⟩
  have hInt (ξ : ProbabilityMeasure ℝ) (hξ : Integrable (fun x : ℝ => x ^ 2) (ξ : Measure ℝ)) :
      Integrable (fun x : ℝ => x) (ξ : Measure ℝ) := by
    have h : Integrable (fun x : ℝ => ‖x‖ ^ 2) (ξ : Measure ℝ) := by
      simpa only [Real.norm_eq_abs, sq_abs] using hξ
    have hi := integrable_norm_pow_of_le (p := 1) (q := 2)
      (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable (by decide) h
    exact (integrable_norm_iff (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable).1
      (by simpa only [pow_one] using hi)
  have he {ξ : ProbabilityMeasure ℝ} (hξ : IsQuartetFixedPoint ξ β) : smoothLaw ρ c ξ = ξ := by
    apply Subtype.ext
    change (smoothLaw ρ c ξ : Measure ℝ) = _
    simp only [smoothLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      c, centeredSmooth_eq]
    exact hξ.1
  have hiμ := hInt μ hμ.2.2
  have hiν := hInt ν hν.2.2
  have hd := smooth_wOne_le hρ hiμ hiν (centeredToll_continuous (quartetFixedConst β))
  change wOne (smoothLaw ρ c μ) (smoothLaw ρ c ν) ≤ splitCoefficient ρ * wOne μ ν at hd
  rw [he hμ, he hν] at hd
  have hd₀ : wOne μ ν = 0 := by
    by_contra! h
    have hp : 0 < wOne μ ν := lt_of_le_of_ne (wOne_nonneg _ _) (Ne.symm h)
    nlinarith [mul_pos (sub_pos.2 (betaCoefficient_lt_one hβ)) hp]
  apply eq_of_wasserstein_eq_zero (p := 1) le_rfl
  rw [← ofReal_wOne hiμ hiν, hd₀, ENNReal.ofReal_zero]

private lemma ae_shift_Icc {μ : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    {c R : ℝ} (hc : |c| ≤ R) :
    ∀ᵐ x ∂(shiftLaw c μ : Measure ℝ), x ∈ Set.Icc (-R) (1 + R) := by
  have hm : Measurable (fun x : ℝ => x - c) := by fun_prop
  rw [shiftLaw, ProbabilityMeasure.toMeasure_map]
  refine (ae_map_iff hm.aemeasurable
    (measurableSet_Icc : MeasurableSet (Set.Icc (-R) (1 + R)))).2 ?_
  filter_upwards [hμ] with x hx
  obtain ⟨hlo, hhi⟩ := abs_le.1 hc
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **Limit law of the quartet balance index under Aldous's beta-splitting
model.** For `β ≥ 0`, let `Tₙ` be Aldous's beta-splitting tree on `n` leaves:
the quartet count is `0` for `n ≤ 3` (the source's `Y₁ = Y₂ = Y₃ = 0`
convention, `hbase`), and for `n ≥ 4` it satisfies
`QIB(Tₙ) = QIB(T_{Lₙ}) + QIB(T_{n-Lₙ}) + C(Lₙ,2)C(n-Lₙ,2)` in law with
independent subtrees, where the root split `Lₙ` takes values `1 ≤ i ≤ n - 1`
with the beta-binomial masses `aldousSplitMass β n i` (`hrec`; at `n = 4` the
recursion gives `QIB(T₄) = 1` exactly on the `2|2` split). Then the centered
index `Yₙ = n⁻⁴(QIB(Tₙ) - ((3β+6)/(7β+18)) C(n,4))` converges in the
Wasserstein metric `d₂`, hence in distribution, to a limit whose law `𝒬` is
the unique mean-zero finite-variance fixed point of
`Y =d τ⁴Y' + (1-τ)⁴Y'' + c(τ⁴+(1-τ)⁴) - c + τ²(1-τ)²/4` with
`τ ~ Beta(β+1,β+1)` independent of `Y', Y'' ~ 𝒬`. Measurability of the
count process is a supplied source-backed condition; the
Wasserstein-to-weak implication is
`MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.tendsto_of_tendsto_wasserstein`.

Sources: K. Bartoszek, "Limit distribution of the quartet balance index for
Aldous's (β ≥ 0)-model", Applicationes Mathematicae 47 (2020), 29–44,
https://doi.org/10.4064/am2385-6-2019, Theorem 4.1; arXiv version
https://doi.org/10.48550/arXiv.1803.02136, Section 2, Theorems 3.1 and 4.1. -/
public theorem tendsto_centeredQuartet_aldousBeta
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : ℝ) (hβ : 0 ≤ β)
    (Q : ℕ → Ω → ℕ)
    (hQmeas : ∀ n : ℕ, Measurable (Q n))
    (hbase : ∀ n : ℕ, n ≤ 3 → ∀ᵐ ω ∂P, Q n ω = 0)
    (hrec : ∀ n : ℕ, 4 ≤ n →
      Measure.map (fun ω => (Q n ω : ℝ)) P =
        Measure.sum fun i : ℕ =>
          aldousSplitMass β n i •
            Measure.map (fun p : ℝ × ℝ => p.1 + p.2 + quartetToll n i)
              ((Measure.map (fun ω => (Q i ω : ℝ)) P).prod
                (Measure.map (fun ω => (Q (n - i) ω : ℝ)) P))) :
    ∃ Q_ : ProbabilityMeasure ℝ,
      Tendsto (fun n => wasserstein 2 (quartetLaw P β Q n) Q_) atTop (𝓝 0)
        ∧ Tendsto (fun n => quartetLaw P β Q n) atTop (𝓝 Q_)
        ∧ IsQuartetFixedPoint Q_ β
        ∧ ∀ Q' : ProbabilityMeasure ℝ, IsQuartetFixedPoint Q' β → Q' = Q_
    := by
  let ρ := betaLaw β hβ
  have hρ : ∀ᵐ x ∂(ρ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_beta_unit β hβ).mono fun _ h => ⟨h.1.le, h.2.le⟩
  obtain ⟨μ, hμ, hfix⟩ := exists_rawFixedLaw hρ (betaCoefficient_lt_one hβ)
  have hs (n : ℕ) := ae_normalized_unit P Q (ae_count_bound P β Q hQmeas hbase hrec n)
  have hraw := normalizedLaw_tendsto hβ (normalizedLaw P Q) hs hμ hfix
    (fun m hm => normalizedLaw_rec P hβ Q hrec hm)
  let ν := shiftLaw (quartetFixedConst β) μ
  have hweak : Tendsto (quartetLaw P β Q) atTop (𝓝 ν) := by
    convert shiftLaw_continuous.continuousAt.tendsto.comp
      ((tendsto_centerShift β).prodMk_nhds hraw) using 1
    funext n
    exact quartetLaw_eq_shift P β Q hQmeas n
  let R := |quartetCenter β| + |quartetFixedConst β|
  have hR : 0 ≤ R := by unfold R; positivity
  have hsupport (n : ℕ) :
      ∀ᵐ x ∂(quartetLaw P β Q n : Measure ℝ), x ∈ Set.Icc (-R) (1 + R) := by
    rw [quartetLaw_eq_shift P β Q hQmeas n]
    exact ae_shift_Icc (hs n) ((abs_centerShift_le β n).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
  have hsupportν : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc (-R) (1 + R) :=
    ae_shift_Icc hμ (le_add_of_nonneg_left (abs_nonneg _))
  have hW := wTwo_tendsto_of_Icc (by linarith : -R ≤ 1 + R) hsupport hsupportν hweak
  have hsol : IsQuartetFixedPoint ν β := isQuartetFixedPoint_of_raw hβ hμ hfix
  exact ⟨ν, hW, hweak, hsol, fun ν' hν' => quartetFixedPoint_unique hβ hν' hsol⟩

end WantedExt.Biology.QuartetBalanceAldousBetaWanted
