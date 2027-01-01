/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.ThreeTypes.Ergodicity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Dirichlet limit of the invariant laws of a three-state cycle

In the cyclic Lotka–Volterra chain a particle at `i` jumps to `i+1` at rate `a` plus the
number of particles already at `i+1`. For `a > 0`, `unique_stationary` identifies the
stationary count law. `weakDirichlet` gives the weak limit of its image under division by
the population size. The measures live in the ambient coordinate space and are concentrated
on the simplex for every positive population size and at the limit.

## References

* Julien Barré, Bastien Fernandez and Grégoire Panel, *Slow-fast dynamics in stochastic
  Lotka–Volterra systems*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques
  61 (2025), 1878–1896, <https://doi.org/10.1214/24-aihp1467>, arXiv:2205.04370v1 (2022),
  <https://doi.org/10.48550/arXiv.2205.04370>, Section 2.1, Proposition 2.1 and appendix
  (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationDynamics.ThreeTypes

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped BoundedContinuousFunction

variable {a : ℝ}

/-- Atomic law assigning the normalized gamma weights to the fractions `x/n`. For `n > 0`
this is the stationary law of the fractions. The unused term at `n = 0` is a point mass at zero. -/
def invariantLaw (ha : 0 < a) (n : ℕ) : ProbabilityMeasure Frequencies :=
  ⟨Measure.sum (fun x : State n => ENNReal.ofReal (mass a n x.val) • Measure.dirac (frac n x.val)),
    by
      have hs : HasSum (fun x : State n => mass a n x.val) 1 := by
        have h := hasSum_fintype (fun x : State n => mass a n x.val)
        rwa [sum_coe_sort (grid n) (mass a n), sum_mass ha] at h
      exact hs.isProbabilityMeasure_sum_dirac (fun x =>
        div_nonneg (raw_pos ha x.val).le (normal_pos ha n).le)⟩

/-- At positive population sizes the invariant law for `a > 0` is concentrated on
nonnegative vectors of total mass one. -/
theorem invariantLaw_simplex (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ p ∂(invariantLaw ha n : Measure Frequencies),
      (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, p i = 1 := by
  rw [invariantLaw, ProbabilityMeasure.coe_mk, Measure.ae_sum_iff]
  intro x
  apply Measure.ae_smul_measure
  rw [ae_dirac_eq, eventually_pure]
  exact frac_simplex hn x.property

/-- Integrating a bounded continuous test against the invariant law for `a > 0` gives the
finite expectation under the symmetric Dirichlet–multinomial distribution. -/
theorem integral_invariantLaw (ha : 0 < a) (n : ℕ) (f : Frequencies →ᵇ ℝ) :
    (∫ v, f v ∂(invariantLaw ha n : Measure Frequencies)) =
      ∑ x ∈ grid n, f (frac n x) * dirichletMultinomialReal n (fun _ => a) x := by
  rw [invariantLaw, ProbabilityMeasure.coe_mk, integral_sum_dirac (by simp), tsum_fintype,
    ← sum_coe_sort (grid n) (fun x => f (frac n x) * dirichletMultinomialReal n (fun _ => a) x)]
  refine sum_congr rfl fun x _ => ?_
  have h₀ : 0 ≤ mass a n x.val := div_nonneg (raw_pos ha x.val).le (normal_pos ha n).le
  rw [smul_eq_mul, ENNReal.toReal_ofReal h₀, mass_eq ha x.property, mul_comm]

/-- Symmetric Dirichlet probability law on the three-state simplex with common parameter `a > 0`. -/
def symmetric (ha : 0 < a) : ProbabilityMeasure Frequencies :=
  ⟨dirichletMeasure (fun _ : Fin 3 => a), isProbabilityMeasure_dirichletMeasure (fun _ => ha)⟩

/-- In the first two coordinates of the open simplex, the density of the symmetric law with
`a > 0` is `(p₀ p₁ p₂)^(a-1)` divided by the multivariate beta function. The density is
set to zero off the open triangle, including on its boundary. -/
theorem symmetric_density (ha : 0 < a) :
    (symmetric ha : Measure Frequencies) = ((volume : Measure (Fin 2 → ℝ)).withDensity
      (fun v => if (∀ i, 0 < v i) ∧ ∑ i, v i < 1 then
        ENNReal.ofReal ((∏ i, simplexCompletion v i) ^ (a - 1)) /
          ENNReal.ofReal (multiBeta (fun _ : Fin 3 => a)) else 0)).map simplexCompletion := by
  rw [symmetric, ProbabilityMeasure.coe_mk, dirichletMeasure]
  congr 2
  funext v
  rw [dirichletDensity]
  split
  · rename_i hv
    rw [simplexCompletion, Fin.prod_snoc, Real.mul_rpow (prod_nonneg fun i _ => (hv.1 i).le)
      (sub_nonneg.mpr hv.2.le), Real.finsetProd_rpow univ v (fun i _ => (hv.1 i).le)]
  · exact ENNReal.zero_div

/-- For every positive switching rate `a`, the stationary laws of the state fractions
converge weakly to the symmetric Dirichlet law of parameter `a` as population size tends
to infinity. In particular the limit holds also for `0 < a < 1`. -/
theorem weakDirichlet (ha : 0 < a) :
    Tendsto (invariantLaw ha) atTop (𝓝 (symmetric ha)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  simp_rw [integral_invariantLaw]
  exact mixture_limit (a := fun _ : Fin 3 => a) (fun _ => ha) f

end Domains.Biology.PopulationDynamics.ThreeTypes
