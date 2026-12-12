/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Variance

import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Hierarchical Poisson–gamma model with spike-in genes

`WantedExt.Biology.HierarchicalPoissonGammaSpikeInWanted.biologicalIndicator` distinguishes
biological genes from spike-ins.
`WantedExt.Biology.HierarchicalPoissonGammaSpikeInWanted.marginalMean` and
`WantedExt.Biology.HierarchicalPoissonGammaSpikeInWanted.marginalVariance` specify marginal
count moments, and `WantedExt.Biology.HierarchicalPoissonGammaSpikeInWanted.poissonRate`
specifies the conditional rate.

## Main results

* `WantedExt.Biology.HierarchicalPoissonGammaSpikeInWanted.hierarchical_poisson_gamma_spike_in`
  gives the moments of the independent Gamma effects, the marginal count moments and the
  negative-binomial law of spike-in counts under the conditional product-Poisson likelihood.

Source: C. A. Vallejos, J. C. Marioni and S. Richardson, "BASiCS: Bayesian Analysis
of Single-Cell Sequencing Data", PLoS Computational Biology 11(6) (2015), e1004333,
Materials and Methods, "The BASiCS model", Equations (1)-(5),
https://doi.org/10.1371/journal.pcbi.1004333, PMCID PMC4480965.
-/

@[expose] public section

namespace WantedExt.Biology.HierarchicalPoissonGammaSpikeInWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Indicator that gene `i` is biological (`1`) rather than a spike-in (`0`):
`1` when `i.val < q0`, else `0`. -/
def biologicalIndicator (q0 : ℕ) {q : ℕ} (i : Fin q) : ℝ :=
  if i.val < q0 then 1 else 0

/-- Mean expression `m_{ij} = φ_j ^ I_i * s_j * μ_i`, where `I_i` is `1` for
biological genes and `0` for spike-ins. -/
noncomputable def marginalMean (q0 : ℕ) {q n : ℕ} (mu : Fin q → ℝ≥0)
    (phi : Fin n → ℝ≥0) (s : Fin n → ℝ≥0) (i : Fin q) (j : Fin n) : ℝ :=
  (phi j : ℝ) ^ (if i.val < q0 then (1 : ℕ) else 0) * (s j : ℝ) * (mu i : ℝ)

/-- Marginal variance `m + θ * m ^ 2 + I * δ * (θ + 1) * m ^ 2`, where `m` is
`marginalMean` and `I` is `biologicalIndicator`. -/
noncomputable def marginalVariance (q0 : ℕ) {q n : ℕ} (mu : Fin q → ℝ≥0)
    (phi : Fin n → ℝ≥0) (s : Fin n → ℝ≥0) (theta : ℝ) (delta : Fin q → ℝ)
    (i : Fin q) (j : Fin n) : ℝ :=
  let m := marginalMean q0 mu phi s i j
  let ind := biologicalIndicator q0 i
  m + theta * m ^ 2 + ind * delta i * (theta + 1) * m ^ 2

/-- Poisson rate for gene `i` in cell `j` given random-effect values: `φ * ν * μ * ρ`
for biological genes, `ν * μ` for spike-ins (nonnegative parts of the values). -/
def poissonRate (q0 : ℕ) {q n : ℕ} (mu : Fin q → ℝ≥0) (phi : Fin n → ℝ≥0)
    (i : Fin q) (j : Fin n) (nuVal rhoVal : ℝ) : ℝ≥0 :=
  if i.val < q0 then phi j * nuVal.toNNReal * mu i * rhoVal.toNNReal
  else nuVal.toNNReal * mu i

private lemma conditional_nonneg_integral
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → E) (Y : Ω → ℕ) (hZ : Measurable Z) (hY : Measurable Y)
    (r : E → ℝ≥0)
    (hc : condDistrib Y Z P =ᵐ[P.map Z] fun e => poissonMeasure (r e))
    (f : ℕ → ℝ) (g : E → ℝ) (hf : ∀ k, 0 ≤ f k) (hg : Measurable g)
    (hi : ∀ e, Integrable f (poissonMeasure (r e)))
    (he : ∀ e, (∫ k, f k ∂poissonMeasure (r e)) = g e)
    (hgi : Integrable (fun ω => g (Z ω)) P) :
    Integrable (fun ω => f (Y ω)) P ∧
      (∫ ω, f (Y ω) ∂P) = ∫ ω, g (Z ω) ∂P := by
  have hgm : Integrable g (P.map Z) :=
    (integrable_map_measure hg.aestronglyMeasurable hZ.aemeasurable).2 hgi
  have hm : Integrable f (condDistrib Y Z P ∘ₘ P.map Z) := by
    apply (Measure.integrable_comp_iff (Measurable.aestronglyMeasurable
      (Measurable.of_discrete : Measurable f))).2
    refine ⟨hc.mono (fun e h => h ▸ hi e), hgm.congr ?_⟩
    filter_upwards [hc] with e h
    simp only [h, Real.norm_of_nonneg (hf _), he]
  have hm' : Integrable f (P.map Y) := by
    simpa only [condDistrib_comp_map hZ.aemeasurable hY.aemeasurable] using hm
  refine ⟨hm'.comp_measurable hY, ?_⟩
  calc
    (∫ ω, f (Y ω) ∂P) = ∫ k, f k ∂P.map Y :=
      (integral_map hY.aemeasurable
        (Measurable.aestronglyMeasurable (Measurable.of_discrete : Measurable f))).symm
    _ = ∫ e, ∫ k, f k ∂condDistrib Y Z P e ∂P.map Z := by
      rw [← condDistrib_comp_map hZ.aemeasurable hY.aemeasurable]
      rw [Measure.comp_eq_comp_const_apply] at hm ⊢
      simpa using Kernel.integral_comp hm
    _ = ∫ e, g e ∂P.map Z := integral_congr_ae (hc.mono fun e h => by
      change (∫ k, f k ∂condDistrib Y Z P e) = g e
      rw [h, he])
    _ = ∫ ω, g (Z ω) ∂P := integral_map hZ.aemeasurable hg.aestronglyMeasurable

private lemma poisson_nonneg_integral (r : ℝ≥0) (f : ℕ → ℝ) (m : ℝ)
    (hf : ∀ k, 0 ≤ f k)
    (hs : HasSum (fun k => f k * (Real.exp (-r) * (r : ℝ) ^ k / k.factorial)) m) :
    Integrable f (poissonMeasure r) ∧ (∫ k, f k ∂poissonMeasure r) = m := by
  have hi : Integrable f (poissonMeasure r) :=
    integrable_poissonMeasure_iff.2 (by
      simpa only [Real.norm_of_nonneg (hf _), mul_comm] using hs.summable)
  refine ⟨hi, (hasSum_integral_poissonMeasure hi).unique ?_⟩
  simpa only [smul_eq_mul, mul_comm] using hs

private lemma poisson_mean (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) ∧
      (∫ k : ℕ, (k : ℝ) ∂poissonMeasure r) = r := by
  apply poisson_nonneg_integral r _ r Nat.cast_nonneg
  simpa only [poissonMixtureReal_dirac, integral_dirac, id_eq] using
    hasSum_mul_poissonMixtureReal (ν := Measure.dirac (r : ℝ))
      (by simp) (integrable_dirac (by simp))

private lemma poisson_second_moment (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ) ^ 2) (poissonMeasure r) ∧
      (∫ k : ℕ, (k : ℝ) ^ 2 ∂poissonMeasure r) = (r : ℝ) ^ 2 + r := by
  apply poisson_nonneg_integral r _ ((r : ℝ) ^ 2 + r) (fun k => sq_nonneg _)
  simpa only [poissonMixtureReal_dirac, integral_dirac, id_eq] using
    hasSum_sq_poissonMixtureReal (ν := Measure.dirac (r : ℝ))
      (by simp) (integrable_dirac (by simp))

/-- **Hierarchical Poisson-gamma model with spike-in genes (BASiCS).**
Counts `X_{ij}` of gene `i` in cell `j` are conditionally Poisson given cell random
effects `nu_j` and gene-cell effects `rho_{ij}`: biological genes (`i.val < q0`) have
rate `φ_j * ν_j * μ_i * ρ_{ij}` and spike-ins have rate `ν_j * μ_i`, independently
across genes and cells given the effects. The effects are mutually independent with
`ν_j ~ Gamma(1 / θ, 1 / (s_j * θ))` and `ρ_{ij} ~ Gamma(1 / δ_i, 1 / δ_i)` in
shape-rate form. Writing `I_i` for the biological indicator and
`m_{ij} = φ_j ^ I_i * s_j * μ_i`, the marginal moments are `E[X_{ij}] = m_{ij}`
and `Var(X_{ij}) = m + θ * m ^ 2 + I * δ * (θ + 1) * m ^ 2`, and each spike-in
count has the negative-binomial law with mean `s_j * μ_i` and dispersion `θ`.

Positivity of rates, size factors, capture efficiencies, `θ` and `δ`, as well as
measurability of all random variables, are standard source-backed conditions supplied
for the formal statement. `Fin q` and `Fin n` relabel genes `1, …, q` and cells
`1, …, n`; `rho` for spike-ins is auxiliary and unused by the likelihood.

Source: C. A. Vallejos, J. C. Marioni and S. Richardson, "BASiCS: Bayesian Analysis
of Single-Cell Sequencing Data", PLoS Computational Biology 11(6) (2015), e1004333,
Materials and Methods, "The BASiCS model", Equations (1)-(5),
https://doi.org/10.1371/journal.pcbi.1004333, PMCID PMC4480965. -/
public theorem hierarchical_poisson_gamma_spike_in
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q0 q n : ℕ) (hq0 : q0 ≤ q) (hq : 0 < q) (hn : 0 < n)
    (mu : Fin q → ℝ≥0) (hmu : ∀ i, 0 < mu i)
    (phi : Fin n → ℝ≥0) (hphi : ∀ j, 0 < phi j)
    (s : Fin n → ℝ≥0) (hs : ∀ j, 0 < s j)
    (theta : ℝ) (htheta : 0 < theta)
    (delta : Fin q → ℝ) (hdelta : ∀ i, 0 < delta i)
    (X : Fin q → Fin n → Ω → ℕ)
    (nu : Fin n → Ω → ℝ) (rho : Fin q → Fin n → Ω → ℝ)
    (hX : ∀ i j, Measurable (X i j))
    (hnu : ∀ j, Measurable (nu j)) (hrho : ∀ i j, Measurable (rho i j))
    (hnuLaw : ∀ j, HasLaw (nu j) (gammaMeasure (1 / theta) (1 / ((s j : ℝ) * theta))) P)
    (hrhoLaw : ∀ i j, HasLaw (rho i j) (gammaMeasure (1 / delta i) (1 / delta i)) P)
    (hIndep : iIndepFun (Sum.elim nu (fun p : Fin q × Fin n => rho p.1 p.2)) P)
    (hlikelihood : condDistrib (fun ω (p : Fin q × Fin n) => X p.1 p.2 ω)
      (fun ω => (fun j => nu j ω, fun i j => rho i j ω)) P
      =ᵐ[P.map (fun ω => (fun j => nu j ω, fun i j => rho i j ω))]
      fun p => Measure.pi (fun q : Fin q × Fin n =>
        poissonMeasure (poissonRate q0 mu phi q.1 q.2 (p.1 q.2) (p.2 q.1 q.2)))) :
    (∀ j, Integrable (nu j) P ∧ (∫ ω, nu j ω ∂P) = (s j : ℝ)) ∧
    (∀ j, variance (nu j) P = (s j : ℝ) ^ 2 * theta) ∧
    (∀ i j, Integrable (rho i j) P ∧ (∫ ω, rho i j ω ∂P) = 1) ∧
    (∀ i j, variance (rho i j) P = delta i) ∧
    (∀ i j, Integrable (fun ω => (X i j ω : ℝ)) P ∧
      (∫ ω, (X i j ω : ℝ) ∂P) = marginalMean q0 mu phi s i j) ∧
    (∀ i j, variance (fun ω => (X i j ω : ℝ)) P =
      marginalVariance q0 mu phi s theta delta i j) ∧
    (∀ i j, ¬(i.val < q0) →
      HasLaw (X i j) (negBinomialMeasure theta⁻¹ ((s j : ℝ) * (mu i : ℝ))) P)
    := by
  have _ := hq0
  have _ := hq
  have _ := hn
  have _ := hphi
  have ha : 0 < 1 / theta := one_div_pos.mpr htheta
  have hrate (j : Fin n) : 0 < 1 / ((s j : ℝ) * theta) :=
    one_div_pos.mpr (mul_pos (by exact_mod_cast hs j) htheta)
  have hnuMom (j : Fin n) : Integrable (nu j) P ∧
      (∫ ω, nu j ω ∂P) = (s j : ℝ) := by
    let := isProbabilityMeasure_gammaMeasure ha (hrate j)
    refine ⟨(hnuLaw j).integrable
      ((memLp_id_gammaMeasure ha (hrate j)).integrable one_le_two), ?_⟩
    rw [(hnuLaw j).integral_eq, integral_id_gammaMeasure ha (hrate j)]
    field_simp
  have hnuVar (j : Fin n) : variance (nu j) P = (s j : ℝ) ^ 2 * theta := by
    rw [(hnuLaw j).variance_eq, variance_id_gammaMeasure ha (hrate j)]
    field_simp
  have hrhoMom (i : Fin q) (j : Fin n) : Integrable (rho i j) P ∧
      (∫ ω, rho i j ω ∂P) = 1 := by
    have hd : 0 < 1 / delta i := one_div_pos.mpr (hdelta i)
    let := isProbabilityMeasure_gammaMeasure hd hd
    refine ⟨(hrhoLaw i j).integrable
      ((memLp_id_gammaMeasure hd hd).integrable one_le_two), ?_⟩
    rw [(hrhoLaw i j).integral_eq, integral_id_gammaMeasure hd hd]
    exact div_self hd.ne'
  have hrhoVar (i : Fin q) (j : Fin n) : variance (rho i j) P = delta i := by
    have hd : 0 < 1 / delta i := one_div_pos.mpr (hdelta i)
    rw [(hrhoLaw i j).variance_eq, variance_id_gammaMeasure hd hd]
    field_simp
  let Z (ω : Ω) := (fun j => nu j ω, fun i j => rho i j ω)
  have hZ : Measurable Z := by
    exact (Measurable.of_eval hnu).prodMk
      (Measurable.of_eval fun i => Measurable.of_eval (hrho i))
  have harray : Measurable (fun ω (p : Fin q × Fin n) => X p.1 p.2 ω) :=
    Measurable.of_eval fun p => hX p.1 p.2
  have hc (i : Fin q) (j : Fin n) :
      condDistrib (X i j) Z P =ᵐ[P.map Z]
        fun p => poissonMeasure (poissonRate q0 mu phi i j (p.1 j) (p.2 i j)) := by
    have hcomp := condDistrib_comp (μ := P) hZ.aemeasurable harray.aemeasurable
      (measurable_pi_apply (i, j))
    filter_upwards [hcomp, hlikelihood] with p hcomp hlike
    change condDistrib (X i j) Z P p = _ at hcomp ⊢
    rw [hcomp, Kernel.map_apply _ (measurable_pi_apply (i, j)), hlike]
    exact (measurePreserving_eval _ (i, j)).map_eq
  have hnuNonneg (j : Fin n) : ∀ᵐ ω ∂P, 0 ≤ nu j ω :=
    ((hnuLaw j).ae_iff (by fun_prop)).2 (ae_nonneg_gammaMeasure _ _)
  have hrhoNonneg (i : Fin q) (j : Fin n) : ∀ᵐ ω ∂P, 0 ≤ rho i j ω :=
    ((hrhoLaw i j).ae_iff (by fun_prop)).2 (ae_nonneg_gammaMeasure _ _)
  have hnuMem (j : Fin n) : MemLp (nu j) 2 P :=
    (hnuLaw j).memLp (memLp_id_gammaMeasure ha (hrate j))
  have hrhoMem (i : Fin q) (j : Fin n) : MemLp (rho i j) 2 P :=
    (hrhoLaw i j).memLp (memLp_id_gammaMeasure
      (one_div_pos.mpr (hdelta i)) (one_div_pos.mpr (hdelta i)))
  have hnuSq (j : Fin n) : (∫ ω, nu j ω ^ 2 ∂P) = (s j : ℝ) ^ 2 * (theta + 1) := by
    have hv : variance (nu j) P = (∫ ω, nu j ω ^ 2 ∂P) -
        (∫ ω, nu j ω ∂P) ^ 2 := variance_eq_sub (hnuMem j)
    rw [hnuVar j, (hnuMom j).2] at hv
    nlinarith [hv]
  have hrhoSq (i : Fin q) (j : Fin n) : (∫ ω, rho i j ω ^ 2 ∂P) = delta i + 1 := by
    have hv : variance (rho i j) P = (∫ ω, rho i j ω ^ 2 ∂P) -
        (∫ ω, rho i j ω ∂P) ^ 2 := variance_eq_sub (hrhoMem i j)
    rw [hrhoVar i j, (hrhoMom i j).2] at hv
    linarith
  have hRateFacts (i : Fin q) (j : Fin n) :
      Integrable (fun ω => (poissonRate q0 mu phi i j (nu j ω) (rho i j ω) : ℝ)) P ∧
      (∫ ω, (poissonRate q0 mu phi i j (nu j ω) (rho i j ω) : ℝ) ∂P) =
        marginalMean q0 mu phi s i j ∧
      Integrable (fun ω => (poissonRate q0 mu phi i j (nu j ω) (rho i j ω) : ℝ) ^ 2) P ∧
      (∫ ω, (poissonRate q0 mu phi i j (nu j ω) (rho i j ω) : ℝ) ^ 2 ∂P) =
        (marginalMean q0 mu phi s i j) ^ 2 * (theta + 1) *
          (biologicalIndicator q0 i * delta i + 1) := by
    by_cases hi : i.val < q0
    · let c : ℝ := (phi j : ℝ) * (mu i : ℝ)
      have hind : IndepFun (nu j) (rho i j) P :=
        hIndep.indepFun (i := Sum.inl j) (j := Sum.inr (i, j)) (by simp)
      have hind2 : IndepFun (fun ω => nu j ω ^ 2) (fun ω => rho i j ω ^ 2) P :=
        hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      have he : (fun ω => (poissonRate q0 mu phi i j (nu j ω) (rho i j ω) : ℝ)) =ᵐ[P]
          fun ω => c * (nu j ω * rho i j ω) := by
        filter_upwards [hnuNonneg j, hrhoNonneg i j] with ω hn hr
        simp only [poissonRate, ite_eq_left hi, NNReal.coe_mul, Real.coe_toNNReal _ hn,
          Real.coe_toNNReal _ hr]
        dsimp [c]
        ring
      have he2 : (fun ω => (poissonRate q0 mu phi i j (nu j ω) (rho i j ω) : ℝ) ^ 2) =ᵐ[P]
          fun ω => c ^ 2 * (nu j ω ^ 2 * rho i j ω ^ 2) := by
        filter_upwards [he] with ω h
        rw [h]
        ring
      have hi1 := (hind.integrable_mul (hnuMom j).1 (hrhoMom i j).1).const_mul c
      have hi2 := (hind2.integrable_mul (hnuMem j).integrable_sq
        (hrhoMem i j).integrable_sq).const_mul (c ^ 2)
      refine ⟨hi1.congr he.symm, ?_, hi2.congr he2.symm, ?_⟩
      · rw [integral_congr_ae he, integral_const_mul,
          hind.integral_fun_mul_eq_mul_integral (hnu j).aestronglyMeasurable
            (hrho i j).aestronglyMeasurable, (hnuMom j).2, (hrhoMom i j).2]
        simp only [marginalMean, ite_eq_left hi, pow_one, mul_one, c]
        ring
      · rw [integral_congr_ae he2, integral_const_mul,
          hind2.integral_fun_mul_eq_mul_integral ((hnu j).pow_const 2).aestronglyMeasurable
            ((hrho i j).pow_const 2).aestronglyMeasurable, hnuSq, hrhoSq]
        simp only [marginalMean, biologicalIndicator, ite_eq_left hi, pow_one, one_mul, c]
        ring
    · have he : (fun ω => (poissonRate q0 mu phi i j (nu j ω) (rho i j ω) : ℝ)) =ᵐ[P]
          fun ω => (mu i : ℝ) * nu j ω := by
        filter_upwards [hnuNonneg j] with ω hn
        simp only [poissonRate, ite_eq_right hi, NNReal.coe_mul, Real.coe_toNNReal _ hn]
        exact mul_comm _ _
      have he2 : (fun ω => (poissonRate q0 mu phi i j (nu j ω) (rho i j ω) : ℝ) ^ 2) =ᵐ[P]
          fun ω => (mu i : ℝ) ^ 2 * nu j ω ^ 2 := by
        filter_upwards [he] with ω h
        rw [h, mul_pow]
      refine ⟨((hnuMom j).1.const_mul (mu i : ℝ)).congr he.symm, ?_,
        ((hnuMem j).integrable_sq.const_mul ((mu i : ℝ) ^ 2)).congr he2.symm, ?_⟩
      · rw [integral_congr_ae he, integral_const_mul, (hnuMom j).2]
        simp only [marginalMean, ite_eq_right hi, pow_zero, one_mul]
        ring
      · rw [integral_congr_ae he2, integral_const_mul, hnuSq]
        simp only [marginalMean, biologicalIndicator, ite_eq_right hi, pow_zero, one_mul,
          zero_mul, zero_add, mul_one]
        ring
  have hCountMean (i : Fin q) (j : Fin n) :
      Integrable (fun ω => (X i j ω : ℝ)) P ∧
        (∫ ω, (X i j ω : ℝ) ∂P) = marginalMean q0 mu phi s i j := by
    let r (p : (Fin n → ℝ) × (Fin q → Fin n → ℝ)) :=
      poissonRate q0 mu phi i j (p.1 j) (p.2 i j)
    have hm : Measurable (fun p => (r p : ℝ)) := by
      dsimp [r, poissonRate]
      split_ifs <;> fun_prop
    have h := conditional_nonneg_integral P Z (X i j) hZ (hX i j) r (hc i j)
      (fun k => (k : ℝ)) (fun p => (r p : ℝ)) Nat.cast_nonneg hm
      (fun p => (poisson_mean (r p)).1) (fun p => (poisson_mean (r p)).2)
      (hRateFacts i j).1
    exact ⟨h.1, h.2.trans (hRateFacts i j).2.1⟩
  have hCountSq (i : Fin q) (j : Fin n) :
      Integrable (fun ω => (X i j ω : ℝ) ^ 2) P ∧
        (∫ ω, (X i j ω : ℝ) ^ 2 ∂P) =
          (marginalMean q0 mu phi s i j) ^ 2 * (theta + 1) *
            (biologicalIndicator q0 i * delta i + 1) + marginalMean q0 mu phi s i j := by
    let r (p : (Fin n → ℝ) × (Fin q → Fin n → ℝ)) :=
      poissonRate q0 mu phi i j (p.1 j) (p.2 i j)
    have hm : Measurable (fun p => (r p : ℝ) ^ 2 + r p) := by
      dsimp [r, poissonRate]
      split_ifs <;> fun_prop
    have h := conditional_nonneg_integral P Z (X i j) hZ (hX i j) r (hc i j)
      (fun k => (k : ℝ) ^ 2) (fun p => (r p : ℝ) ^ 2 + r p) (fun k => sq_nonneg _) hm
      (fun p => (poisson_second_moment (r p)).1)
      (fun p => (poisson_second_moment (r p)).2)
      ((hRateFacts i j).2.2.1.add (hRateFacts i j).1)
    refine ⟨h.1, h.2.trans ?_⟩
    change (∫ ω, (poissonRate q0 mu phi i j (nu j ω) (rho i j ω) : ℝ) ^ 2 +
      (poissonRate q0 mu phi i j (nu j ω) (rho i j ω) : ℝ) ∂P) = _
    rw [integral_add (hRateFacts i j).2.2.1 (hRateFacts i j).1,
      (hRateFacts i j).2.2.2, (hRateFacts i j).2.1]
  refine ⟨hnuMom, hnuVar, hrhoMom, hrhoVar, hCountMean, ?_, ?_⟩
  · intro i j
    have hmem : MemLp (fun ω => (X i j ω : ℝ)) 2 P :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (hCountSq i j).1
    rw [variance_eq_sub hmem]
    change (∫ ω, (X i j ω : ℝ) ^ 2 ∂P) - (∫ ω, (X i j ω : ℝ) ∂P) ^ 2 = _
    rw [(hCountSq i j).2, (hCountMean i j).2]
    dsimp only [marginalVariance]
    ring
  · intro i j hi
    have hmupos : 0 < (mu i : ℝ) := by exact_mod_cast hmu i
    have hspos : 0 < (s j : ℝ) := by exact_mod_cast hs j
    have ha' : 0 < theta⁻¹ := inv_pos.mpr htheta
    let b : ℝ := theta⁻¹ / ((s j : ℝ) * (mu i : ℝ))
    have hb : 0 < b := div_pos ha' (mul_pos hspos hmupos)
    have hscale : (1 / ((s j : ℝ) * theta)) / (mu i : ℝ) = b := by
      dsimp only [b]
      field_simp
    have hL : HasLaw (fun ω => (mu i : ℝ) * nu j ω) (gammaMeasure theta⁻¹ b) P := by
      refine ⟨by fun_prop, ?_⟩
      calc
        P.map (fun ω => (mu i : ℝ) * nu j ω) =
            (P.map (nu j)).map (fun x => (mu i : ℝ) * x) :=
          (Measure.map_map (by fun_prop) (hnu j)).symm
        _ = (gammaMeasure (1 / theta) (1 / ((s j : ℝ) * theta))).map
            (fun x => (mu i : ℝ) * x) := by rw [(hnuLaw j).map_eq]
        _ = gammaMeasure theta⁻¹ b := by
          rw [gammaMeasure_map_const_mul ha (hrate j) hmupos, hscale, one_div]
    have he : (fun ω => (poissonRate q0 mu phi i j (nu j ω) (rho i j ω) : ℝ)) =ᵐ[P]
        fun ω => (mu i : ℝ) * nu j ω := by
      filter_upwards [hnuNonneg j] with ω hn
      simp only [poissonRate, ite_eq_right hi, NNReal.coe_mul, Real.coe_toNNReal _ hn]
      exact mul_comm _ _
    let := isProbabilityMeasure_negBinomialMeasure ha' (mul_nonneg hspos.le hmupos.le)
    refine ⟨(hX i j).aemeasurable, Measure.ext_of_singleton fun k => ?_⟩
    let r (p : (Fin n → ℝ) × (Fin q → Fin n → ℝ)) :=
      poissonRate q0 mu phi i j (p.1 j) (p.2 i j)
    let F (x : ℝ) := Real.exp (-x) * x ^ k / (k.factorial : ℝ)
    have hiF : Integrable F (gammaMeasure theta⁻¹ b) := by
      have h := (integrable_pow_mul_exp_neg_mul_gammaMeasure (c := 1)
        ha' hb (by linarith) k).div_const (k.factorial : ℝ)
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [F]
      simp only [mul_one, mul_comm]
    have hF : Measurable F := by fun_prop
    have hg : Measurable (fun p => F (r p : ℝ)) := by
      dsimp [F, r, poissonRate]
      split_ifs; fun_prop
    have hgi : Integrable (fun ω => F (r (Z ω) : ℝ)) P :=
      (hL.integrable_fun_comp hiF).congr (he.symm.fun_comp F)
    have h := conditional_nonneg_integral P Z (X i j) hZ (hX i j) r (hc i j)
      (({k} : Set ℕ).indicator (fun _ : ℕ => (1 : ℝ))) (fun p => F (r p : ℝ))
      (fun l => by by_cases hl : l = k <;> simp [hl]) hg
      (fun p => (integrable_const (1 : ℝ)).indicator (measurableSet_singleton k))
      (fun p => by
        rw [integral_indicator_const (1 : ℝ) (measurableSet_singleton k)]
        simp only [smul_eq_mul, mul_one, poissonMeasure_real_singleton]
        rfl) hgi
    have hmass : (P.map (X i j)).real {k} =
        (negBinomialMeasure theta⁻¹ ((s j : ℝ) * (mu i : ℝ))).real {k} := by
      calc
        (P.map (X i j)).real {k} =
            ∫ ω, ({k} : Set ℕ).indicator (fun _ : ℕ => (1 : ℝ)) (X i j ω) ∂P := by
          rw [← integral_map (hX i j).aemeasurable
            (Measurable.aestronglyMeasurable (Measurable.of_discrete :
              Measurable (({k} : Set ℕ).indicator (fun _ : ℕ => (1 : ℝ))))),
            integral_indicator_const (1 : ℝ) (measurableSet_singleton k)]
          simp
        _ = ∫ ω, F (r (Z ω) : ℝ) ∂P := h.2
        _ = ∫ ω, F ((mu i : ℝ) * nu j ω) ∂P := integral_congr_ae (he.fun_comp F)
        _ = ∫ x, F x ∂gammaMeasure theta⁻¹ b := by
          simpa only [Function.comp_def] using hL.integral_comp hF.aestronglyMeasurable
        _ = negBinomialReal theta⁻¹ ((s j : ℝ) * (mu i : ℝ)) k :=
          poissonMixtureReal_gammaMeasure_mean ha' (mul_pos hspos hmupos) k
        _ = (negBinomialMeasure theta⁻¹ ((s j : ℝ) * (mu i : ℝ))).real {k} :=
          (negBinomialMeasure_real_singleton ha' (mul_nonneg hspos.le hmupos.le) k).symm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hmass

end WantedExt.Biology.HierarchicalPoissonGammaSpikeInWanted
