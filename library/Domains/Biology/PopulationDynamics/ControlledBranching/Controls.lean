/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.ControlledBranching.Comparison
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
import Domains.Biology.PopulationGenetics.Haldane
import Domains.Biology.Epidemiology.Superspreading
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson and negative binomial controls

Both control distributions split at every positive population size. In each case the
initial population can reach zero in one generation, so the transition from zero matters.

## References

* Peter Braunsteins, Sophie Hautphenne and James Kerlidis, *Linking population-size-dependent
  and controlled branching processes*, Stochastic Processes and their Applications 181 (2025),
  104556, <https://doi.org/10.1016/j.spa.2024.104556>, Corollaries 3.5–3.6 in arXiv:2308.01150
  (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationDynamics.ControlledBranching

open MeasureTheory ProbabilityTheory MathlibExt.Probability Set
open MathlibExt.Biology.PopulationGenetics.Haldane (pgf_poissonMeasure)
open MathlibExt.Biology.Epidemiology.Superspreading (pgf_nbOffspring nbOffspring nbPgf)
open scoped NNReal

variable {start : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- For any control measures `φ` and fixed offspring probability law `ν`, the controlled
mass at zero is the generating function of `φ z` at `ν{0}`. For probability controls it
is the probability of no descendants in the next generation. -/
theorem controlled_zero (φ : ℕ → Measure ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (z : ℕ) :
    (controlledStep φ ν z).real {0} = pgf id (φ z) (ν.real {0}) := by
  have e (μ : Measure ℕ) : pgf id μ 0 = μ.real {0} := pgf_zero id μ measurable_id
  rw [← e, controlledStep, pgf_compound _ _ le_rfl
    (integrable_pow_of_abs_le_one measurable_id (by simp)), e]

/-- With probability transitions, if the chain can reach zero in one step from `start`
and admits a size-dependent representation, its next size from zero is zero almost surely. -/
theorem zero_absorbing {P : ℕ → Measure ℕ} [∀ z, IsProbabilityMeasure (P z)]
    (h : Representable start P) (hp : 0 < (P start).real {0}) : (P 0).real {0} = 1 := by
  obtain ⟨ρ, _, he⟩ := representable_iff.mp h 0 (.single hp)
  simp [he, Measure.convPow_zero, measureReal_def]

private lemma of_infinitelyDivisible {φ : ℕ → Measure ℕ} [∀ z, IsProbabilityMeasure (φ z)]
    (h : ∀ z, (φ z).IsInfinitelyDivisible) (h₀ : φ 0 = Measure.dirac 0) :
    Representable start (controlledStep φ ν) :=
  DivisibleControl.representable ⟨h₀, fun z hz _ => h z z hz⟩

/-- A Poisson control of rate `ψ z` admits a size-dependent representation from any start
when `ψ 0 = 0`, for every fixed offspring probability law. -/
theorem poisson_control {ψ : ℕ → ℝ≥0} (h₀ : ψ 0 = 0) :
    Representable start (controlledStep (fun z => poissonMeasure (ψ z)) ν) := by
  apply of_infinitelyDivisible (fun z => Measure.isInfinitelyDivisible_poissonMeasure (ψ z))
  rw [h₀, poissonMeasure_zero]

/-- At the degenerate Poisson offspring rate zero, every probability control admits a
size-dependent representation: the next population is always zero. -/
theorem zero_poisson_offspring (φ : ℕ → Measure ℕ) [∀ z, IsProbabilityMeasure (φ z)] :
    Representable start (controlledStep φ (poissonMeasure 0)) := by
  have := controlled_probability φ (poissonMeasure 0)
  refine representable_iff.mpr fun z _ => ⟨Measure.dirac 0, inferInstance, ?_⟩
  have hzero : (poissonMeasure 0).convPow = fun _ => Measure.dirac 0 := by
    funext k
    simp [poissonMeasure_zero, Measure.convPow_dirac]
  rw [controlledStep, hzero, Measure.bind_const]
  simp [Measure.convPow_dirac]

/-- If a family can be nonempty, a Poisson control admits a size-dependent representation
only if its rate at zero is zero. This holds for every starting size. -/
theorem poisson_control_necessary {ψ : ℕ → ℝ≥0} (hn : ν.real {0} < 1)
    (h : Representable start (controlledStep (fun z => poissonMeasure (ψ z)) ν)) : ψ 0 = 0 := by
  have := controlled_probability (fun z => poissonMeasure (ψ z)) ν
  have he := zero_absorbing h (by rw [controlled_zero, pgf_poissonMeasure]; exact Real.exp_pos _)
  rw [controlled_zero, pgf_poissonMeasure, Real.exp_eq_one_iff, mul_eq_zero] at he
  exact NNReal.coe_eq_zero.mp (he.resolve_right (sub_neg.mpr hn).ne)

/-- Negative binomial count with nonnegative real shape `r` and success probability `q ∈ (0,1]`,
using the mean `r (1-q)/q` when `r > 0` and the point mass at zero when `r = 0`. -/
def negativeBinomial (r : ℝ≥0) (q : unitInterval) : Measure ℕ :=
  if r = 0 then Measure.dirac 0 else negBinomialMeasure r (r * (1 - (q : ℝ)) / q)

private lemma nb_mean (r : ℝ≥0) (q : unitInterval) : 0 ≤ (r : ℝ) * (1 - (q : ℝ)) / q :=
  div_nonneg (mul_nonneg r.coe_nonneg (sub_nonneg.mpr q.property.2)) q.property.1

/-- The negative binomial count law is normalized. At `q = 0`, outside the model's domain,
the totalized mean convention also gives a probability measure. -/
instance negativeBinomial_probability (r : ℝ≥0) (q : unitInterval) :
    IsProbabilityMeasure (negativeBinomial r q) := by
  rw [negativeBinomial]
  split
  · infer_instance
  · rename_i h
    exact isProbabilityMeasure_negBinomialMeasure (NNReal.coe_pos.mpr (pos_of_ne_zero h))
      (nb_mean r q)

private lemma nb_base_pos {q : unitInterval} (hq : 0 < (q : ℝ)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < 1 - (1 - (q : ℝ)) * s := by
  have := mul_le_of_le_one_right (sub_nonneg.mpr q.property.2) hs.2
  linarith

private lemma nb_pgf (r : ℝ≥0) {q : unitInterval} (hq : 0 < (q : ℝ))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pgf id (negativeBinomial r q) s = ((q : ℝ) / (1 - (1 - (q : ℝ)) * s)) ^ (r : ℝ) := by
  by_cases hr : r = 0
  · simp [hr, negativeBinomial, pgf]
  have hr' : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hr)
  rw [negativeBinomial, ite_eq_right hr]
  have ha : 0 < 1 + (r * (1 - (q : ℝ)) / q) / r * (1 - s) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_nonneg (nb_mean r q) hr'.le)
      (sub_nonneg.mpr hs.2))
  have e := pgf_nbOffspring hr' (nb_mean r q) hs
  rw [nbOffspring, nbPgf, Real.rpow_neg ha.le, ← Real.inv_rpow ha.le] at e
  rw [e]
  congr 1
  rw [inv_eq_one_div, div_eq_div_iff ha.ne' (nb_base_pos hq hs).ne']
  field_simp
  ring

/-- For `0 < q ≤ 1`, the negative binomial law of real shape `r ≥ 0` is infinitely divisible
on the nonnegative integers. -/
theorem negativeBinomial_infinitelyDivisible (r : ℝ≥0) {q : unitInterval} (hq : 0 < (q : ℝ)) :
    (negativeBinomial r q).IsInfinitelyDivisible := by
  intro n hn
  have := Measure.isProbabilityMeasure_convPow (ν := negativeBinomial (r / n) q) n
  refine ⟨negativeBinomial (r / n) q, inferInstance, eq_of_pgf fun s hs => ?_⟩
  rw [pgf_convPow _ _ hs.1, nb_pgf _ hq hs, nb_pgf _ hq hs, NNReal.coe_div, NNReal.coe_natCast,
    ← Real.rpow_mul_natCast (div_pos hq (nb_base_pos hq hs)).le,
    div_mul_cancel₀ _ (by exact_mod_cast (show n ≠ 0 by omega))]

/-- A negative binomial control of shape `ψ z` and fixed `0 < q ≤ 1` admits a size-dependent
representation for every fixed offspring law if `ψ 0 = 0` or `q = 1`. -/
theorem negativeBinomial_control {ψ : ℕ → ℝ≥0} {q : unitInterval} (hq : 0 < (q : ℝ))
    (h₀ : ψ 0 = 0 ∨ (q : ℝ) = 1) :
    Representable start (controlledStep (fun z => negativeBinomial (ψ z) q) ν) := by
  apply of_infinitelyDivisible (fun z => negativeBinomial_infinitelyDivisible (ψ z) hq)
  refine eq_of_pgf fun s hs => ?_
  rw [nb_pgf _ hq hs, pgf, integral_dirac]
  rcases h₀ with h | h <;> simp [h]

/-- If `0 < q < 1` and a family can be nonempty, a negative binomial control admitting
a size-dependent representation must have shape zero at population size zero. -/
theorem negativeBinomial_control_necessary {ψ : ℕ → ℝ≥0} {q : unitInterval}
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1) (hn : ν.real {0} < 1)
    (h : Representable start (controlledStep (fun z => negativeBinomial (ψ z) q) ν)) :
    ψ 0 = 0 := by
  have := controlled_probability (fun z => negativeBinomial (ψ z) q) ν
  have hs : ν.real {0} ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, hn.le⟩
  have hpos := div_pos hq (nb_base_pos hq hs)
  have he := zero_absorbing h (by
    rw [controlled_zero, nb_pgf _ hq hs]
    exact Real.rpow_pos_of_pos hpos _)
  rw [controlled_zero, nb_pgf _ hq hs] at he
  by_contra hne
  have hlt : (q : ℝ) / (1 - (1 - (q : ℝ)) * ν.real {0}) < 1 := by
    rw [div_lt_one (nb_base_pos hq hs)]
    linarith [mul_pos (sub_pos.mpr hq') (sub_pos.mpr hn)]
  exact (Real.rpow_lt_one hpos.le hlt (NNReal.coe_pos.mpr (pos_of_ne_zero hne))).ne he

end Domains.Biology.PopulationDynamics.ControlledBranching
