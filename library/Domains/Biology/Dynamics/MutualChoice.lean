/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Mutual choice in a haploid population

Each individual has a phenotype and a heritable probability of seeking its own phenotype.
An encounter pays only if both independent requests succeed. A label by itself carries no
fitness advantage. The comparison of the two rewards concerns successful interactions,
not the expected fitness of the two phenotypes.

The population consists of `n` haploid individuals. One time step is one Moran replacement,
not a generation. Asexual reproduction copies a single parent, with separate probabilities
per birth for redrawing its preference or its phenotype. The formula allows any admissible
rates, including small ones. It specifies a single update conditional on the current population.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.MutualChoice

open MeasureTheory ProbabilityTheory

/-- An observable phenotype from `m` labels and the probability of seeking that same phenotype. -/
abbrev Person (m : ℕ) := Fin m × unitInterval

variable {m n : ℕ}

/-- Mass of one request under `ProbabilityTheory.bernoulliMeasure` with parameter `p`.
`true` means seeking the same phenotype and `false` a different phenotype. -/
def seek (p : unitInterval) (i : Bool) : ℝ := (bernoulliMeasure true false p).real {i}

/-- Both partners request the type of encounter offered by the pair of labels. -/
def success (x y : Person m) (i j : Bool) : Bool :=
  (i == decide (x.1 = y.1)) && (j == decide (x.1 = y.1))

/-- The probability of mutual acceptance, summing over the two independent requests. -/
def interaction (x y : Person m) : ℝ :=
  ∑ i : Bool, ∑ j : Bool, if success x y i j then seek x.2 i * seek y.2 j else 0

/-- Successful encounters pay `a` for equal phenotypes and `b` for different phenotypes.
A failed encounter pays zero. -/
def payoff (x y : Person m) (a b : ℝ) (i j : Bool) : ℝ :=
  if success x y i j then (if x.1 = y.1 then a else b) else 0

/-- Expected payoff of an encounter under the product law of the two requests. -/
def expect (x y : Person m) (a b : ℝ) : ℝ :=
  ∑ i : Bool, ∑ j : Bool, seek x.2 i * seek y.2 j * payoff x y a b i j

/-- Average encounter payoff for individual `i` against the population composition,
with the partner sampled uniformly from all `n` positions, including `i`. -/
def average (X : Fin n → Person m) (a b : ℝ) (i : Fin n) : ℝ :=
  (∑ j, expect (X i) (X j) a b) / n

/-- Fitness `exp(β * πᵢ)` for the individual's mean payoff `πᵢ` against the population. -/
def fitness (X : Fin n → Person m) (a b β : ℝ) (i : Fin n) : ℝ :=
  Real.exp (β * average X a b i)

/-- Mutually exclusive preference and phenotype mutation probabilities per birth, with
parent-dependent redraw laws for the two traits. A redraw may return the parental value. -/
structure Mutations (m : ℕ) where
  /-- Probability of redrawing the preference. -/
  u : unitInterval
  /-- Probability of redrawing the phenotype. -/
  v : unitInterval
  /-- The remaining probability is assigned to inheritance without mutation. -/
  bound : u.val + v.val ≤ 1
  /-- Preference law following a preference mutation. -/
  change : Person m → ProbabilityMeasure unitInterval
  /-- Phenotype law following a phenotype mutation. -/
  label : Person m → ProbabilityMeasure (Fin m)

/-- At each birth, copy parent `x` without a redraw with probability `1 - u - v`, redraw
only the preference with probability `u`, or redraw only the phenotype with probability `v`.
The final traits can also coincide with the parent's after a redraw. -/
def offspring (x : Person m) (M : Mutations m) : Measure (Person m) :=
  ENNReal.ofReal (1 - M.u.val - M.v.val) • Measure.dirac x +
  ENNReal.ofReal M.u.val • (M.change x).toMeasure.map (fun p => (x.1, p)) +
  ENNReal.ofReal M.v.val • (M.label x).toMeasure.map (fun g => (g, x.2))

/-- One step of the haploid asexual matching model. Independent requests determine the
encounter payoffs `a` and `b` for successful matches of equal and different phenotypes,
respectively. For `n > 0` the parent is sampled proportionally to exponential fitness,
then its offspring replaces a uniformly sampled individual. For `n = 0` the sum is zero.

Source: F. Fu, M. A. Nowak, N. A. Christakis, J. H. Fowler, *The evolution of homophily*,
Scientific Reports 2 (2012), 845, https://doi.org/10.1038/srep00845 (PMC3496167), Model
section and Results, Table 1 (not read; unverified) -/
def next (X : Fin n → Person m) (a b β : ℝ) (M : Mutations m) : Measure (Fin n → Person m) :=
  ∑ i, ∑ j : Fin n, ENNReal.ofReal (fitness X a b β i / (∑ k, fitness X a b β k) / n) •
    (offspring (X i) M).map (Function.update X j)

private lemma offspring_mass (x : Person m) (M : Mutations m) : offspring x M Set.univ = 1 := by
  have hb : 0 ≤ 1 - M.u.val - M.v.val := by rw [sub_sub]; exact sub_nonneg.mpr M.bound
  have hp : Measurable (fun p : unitInterval => (x.1, p)) := measurable_const.prodMk measurable_id
  have hg : Measurable (fun g : Fin m => (g, x.2)) := measurable_id.prodMk measurable_const
  simp only [offspring, add_apply, smul_apply, smul_eq_mul, measure_univ,
    Measure.map_apply hp MeasurableSet.univ, Measure.map_apply hg MeasurableSet.univ,
    Set.preimage_univ, mul_one]
  rw [← ENNReal.ofReal_add hb M.u.property.1,
    ← ENNReal.ofReal_add (add_nonneg hb M.u.property.1) M.v.property.1]
  convert ENNReal.ofReal_one using 2
  ring

private lemma next_mass (X : Fin n → Person m) (a b β : ℝ) (M : Mutations m) (hn : 0 < n) :
    next X a b β M Set.univ = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let f := fitness X a b β
  have hf (i) : 0 < f i := Real.exp_pos _
  have ht := Finset.sum_pos (s := Finset.univ) (fun i _ => hf i) Finset.univ_nonempty
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp (i : Fin n) : 0 < f i / (∑ k, f k) / n := div_pos (div_pos (hf i) ht) hnR
  simp only [next, sum_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_update X) MeasurableSet.univ, Set.preimage_univ,
    offspring_mass, mul_one]
  change (∑ i, ∑ _j : Fin n, ENNReal.ofReal (f i / (∑ k, f k) / n)) = 1
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (hp _).le)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun _ _ => (hp i).le))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hnR.ne', ← Finset.sum_div, div_self ht.ne', ENNReal.ofReal_one]

/-- For independent requests with same-phenotype probabilities `p` and `q`, equal labels
give interaction probability `p * q`, and unequal labels give `(1 - p) * (1 - q)`.
The expected payoff weights these cases by `a` and `b` using the equality indicator.
Payoffs of successful encounters between like and unlike phenotypes compare exactly as `a`
and `b`. For any nonempty haploid population, any real `β` and any admissible mutation laws,
positivity of fitness and unit mass of the update are derived here.

Source: F. Fu, M. A. Nowak, N. A. Christakis, J. H. Fowler, *The evolution of homophily*,
Scientific Reports 2 (2012), 845, https://doi.org/10.1038/srep00845 (PMC3496167), Model
section and Results, Table 1 (not read; unverified) -/
theorem matching (x y : Person m) (a b : ℝ) :
    let d : ℝ := if x.1 = y.1 then 1 else 0
    interaction x y = (if x.1 = y.1 then x.2.val * y.2.val else (1 - x.2.val) * (1 - y.2.val)) ∧
    expect x y a b = d * x.2.val * y.2.val * a + (1 - d) * (1 - x.2.val) * (1 - y.2.val) * b ∧
    (∀ u v : Person m, u.1 = v.1 → ∀ w : Person m, u.1 ≠ w.1 →
      (payoff u v a b true true > payoff u w a b false false ↔ a > b) ∧
      (payoff u v a b true true < payoff u w a b false false ↔ a < b) ∧
      (payoff u v a b true true = payoff u w a b false false ↔ a = b)) ∧
    ∀ (X : Fin n → Person m) (β : ℝ) (M : Mutations m), 0 < n →
      (∀ i, 0 < fitness X a b β i) ∧ next X a b β M Set.univ = 1 := by
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : x.1 = y.1 <;>
      simp [interaction, success, seek, h,
        bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  · by_cases h : x.1 = y.1 <;>
      simp [expect, payoff, success, seek, d, h,
        bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  · intro u v huv w huw
    simp [payoff, success, ← huv, huw]
  · intro X β M hn
    exact ⟨fun _ => Real.exp_pos _, next_mass X a b β M hn⟩

end Domains.Biology.Dynamics.MutualChoice
