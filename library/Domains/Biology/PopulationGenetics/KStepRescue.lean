/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The probability of `k`-step evolutionary rescue

Osmond, Otto and Martin (2020) consider a population of `N₀` asexual wild-type individuals with
growth rate `m₀ < 0`, so that it declines to extinction. Mutations of a genotype with growth rate
`m` produce mutants with growth rate `m'` with density `f(m' | m)`, given by a scaled noncentral
`χ²` density in Fisher's geometric model. The population is *rescued* when the descendants of some
lineage establish. With `Λ_k(m)` the rate at which a genotype with growth rate `m` produces
`k`-step rescue lineages, `p(m, Λ)` the probability that a lineage doomed to extinction produces a
rescue lineage at rate `Λ`, and `p_est` the probability that a lineage establishes, the
probability of rescue is `1 - (1 - p₀)^{N₀}` with `p₀ = p(m₀, ∑_{i ≥ 1} Λ_i(m₀))` and the rates
satisfy a recursion.

## Main definitions

* `noncentralChiSqPDF n c x`: the density at `x` of the noncentral `χ²` law with `n` degrees of
  freedom and noncentrality `c`.
* `mutantPDF n lam mmax m m'`: the density `f(m' | m)` of the growth rate of a mutant (Eq. 1).
* `rescueProb m Λ`: the probability `p(m, Λ)` (Eq. 3).
* `establishmentProb m`: the probability `p_est(m)` (Eq. 4).
* `Params`: the parameters `n`, `λ`, `m_max` and `U`.
* `stepRate P k m₀`: the rate `Λ_{k+1}(m₀)` of `(k + 1)`-step rescue (Eqs. 5–7).
* `foundersRescueProb N₀ p₀`: the probability of rescue `1 - (1 - p₀)^{N₀}` (Eq. 2).
* `rescueProbability N₀ m₀ L`: the probability of rescue `1 - (1 - p(m₀, L))^{N₀}` of the page,
  with `L` the total rate `∑_{i ≥ 1} Λ_i(m₀)`.
* `IsFellerProcess m x₀ P Z`: the Feller branching diffusion with growth rate `m` started at `x₀`,
  through its martingale problem.

## Main results

* `rescueProb_eq_of_ne`: for `m ≠ 0`, `p(m, Λ) = 1 - exp (|m| (1 - √(1 + 2Λ / m²)))`.
* `rescueProb_nonneg`, `rescueProb_le_one`: `p(m, Λ) ∈ [0, 1]` for `Λ ≥ 0`.
* `one_sub_exp_neg_le_foundersRescueProb`: `1 - exp (-N₀ p₀) ≤ 1 - (1 - p₀)^{N₀}`, the
  approximation of Eq. 2.

## Modelling choices

* The noncentral `χ²` density is the Poisson mixture of the central `χ²` densities, the
  `tsum` over the Poisson number `j` of the weights `e^{-c/2} (c / 2)^j / j!` times the `χ²`
  densities with `n + 2j` degrees of freedom (`gammaPDFReal` with shape `(n + 2j) / 2` and rate
  `1 / 2`); the series converges for `c ≥ 0` and `x > 0` and is meant for these arguments.
* `rescueProb m Λ` is written `1 - exp (|m| - √(m² + 2Λ))`, which equals the page's
  `1 - exp (|m| (1 - √(1 + 2Λ / m²)))` for `m ≠ 0` and is continuous at `m = 0`, where the
  page's expression is not defined.
* The recursion `stepRate` has the index shifted: `stepRate P 0` is the rate `Λ₁` of one-step
  rescue and `stepRate P k` the rate `Λ_{k+1}`; the integrals are Lebesgue integrals over the
  growth rates, and the total rate `∑_{i ≥ 1} Λ_i(m₀)` of the page is not defined as a `tsum` (a
  divergent series would be `0`): `rescueProbability` takes a number `L`, to be used with
  `HasSum (fun k => stepRate P k m₀) L`; no summability of the series is asserted.
* The page's identification of the probability that the population is rescued with
  `rescueProbability N₀ m₀ L` is the diffusion approximation of the source and is not stated as a
  theorem; the page's Eqs. 1–7 are definitions here, and the theorem stated in `WantedExt` is the
  exact diffusion statement behind Eqs. 3 and 4.
* The noncentral `χ²` density is defined directly, since the repository has the central laws
  only (`ProbabilityTheory.chiSquareMeasure`); the generator below is the one of
  `MathlibExt.Probability.FellerBranchingDiffusion` (`b x f'' + r x f'`) with `b = 1/2` and
  `r = m`.

## References

* M. M. Osmond, S. P. Otto and G. Martin, *Genetic paths to evolutionary rescue and the
  distribution of fitness effects along them*, Genetics 214 (2020), 493–510,
  <https://doi.org/10.1534/genetics.119.302890>; read as the PMC copy PMC7017017 (published online
  December 2019): Eqs. (1)–(7) of the sections "Probability of rescue" and "Mathematical Analysis".
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.KStepRescue

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The **density of the noncentral `χ²` law** with `n` degrees of freedom and noncentrality `c`
at `x`: the Poisson mixture `∑_j e^{-c/2} (c / 2)^j / j! · f_{χ²_{n + 2j}}(x)` of central `χ²`
densities (Abramowitz and Stegun 26.4.25), with the central `χ²_k` density the Gamma density of
shape `k / 2` and rate `1 / 2`. It is meant for `c ≥ 0`. -/
noncomputable def noncentralChiSqPDF (n : ℕ) (c x : ℝ) : ℝ :=
  ∑' j : ℕ, Real.exp (-(c / 2)) * (c / 2) ^ j / (j.factorial : ℝ) *
    gammaPDFReal (((n : ℝ) + 2 * j) / 2) (1 / 2) x

/-- The **density `f(m' | m)` of the growth rate of a mutant** with growth rate `m'` of a genotype
with growth rate `m` in Fisher's geometric model with `n` phenotypic dimensions, mutational
variance `lam` in each dimension and maximal growth rate `mmax`:
`f(m' | m) = (2 / λ) f_{χ²_n}(2 (m_max - m') / λ; 2 (m_max - m) / λ)`.

Source: Osmond, Otto and Martin (2020), Eq. 1. -/
noncomputable def mutantPDF (n : ℕ) (lam mmax m m' : ℝ) : ℝ :=
  2 / lam * noncentralChiSqPDF n (2 * (mmax - m) / lam) (2 * (mmax - m') / lam)

/-- The **probability `p(m, Λ)`** that a single copy of a genotype with growth rate `m`, fated for
extinction, which produces rescue genotypes at rate `Λ`, rescues the population:
`1 - exp (|m| - √(m² + 2Λ))`, equal to `1 - exp (|m| (1 - √(1 + 2Λ / m²)))` for `m ≠ 0`.

Source: Osmond, Otto and Martin (2020), Eq. 3. -/
noncomputable def rescueProb (m Λ : ℝ) : ℝ :=
  1 - Real.exp (|m| - Real.sqrt (m ^ 2 + 2 * Λ))

/-- The **establishment probability** `p_est(m)` of a lineage with growth rate `m`, ignoring
further mutation: `1 - e^{-2m}` for `m > 0` and `0` for `m ≤ 0`.

Source: Osmond, Otto and Martin (2020), Eq. 4. -/
noncomputable def establishmentProb (m : ℝ) : ℝ :=
  if 0 < m then 1 - Real.exp (-(2 * m)) else 0

/-- The **parameters** of Fisher's geometric model of the mutants: the number `n` of phenotypic
dimensions, the mutational variance `lam > 0` along each dimension, the maximal growth rate
`mmax > 0` and the mutation probability `U ≥ 0` per genome and generation.

Source: Osmond, Otto and Martin (2020), Table 1 and the section "Fisher's geometric model". -/
structure Params where
  /-- The number of phenotypic dimensions. -/
  n : ℕ
  /-- The mutational variance along each dimension. -/
  lam : ℝ
  /-- The maximal growth rate. -/
  mmax : ℝ
  /-- The mutation probability per genome. -/
  U : ℝ
  /-- The number of dimensions is positive. -/
  n_pos : 0 < n
  /-- The mutational variance is positive. -/
  lam_pos : 0 < lam
  /-- The maximal growth rate is positive. -/
  mmax_pos : 0 < mmax
  /-- The mutation probability is nonnegative. -/
  U_nonneg : 0 ≤ U

/-- The **rate `Λ_{k+1}(m₀)` of `(k + 1)`-step rescue** of a genotype with growth rate `m₀`:
`stepRate P 0 m₀ = U ∫_0^{m_max} f(m | m₀) p_est(m) dm` (one step, Eq. 5) and
`stepRate P (k + 1) m₀ = U ∫_{-∞}^{m_max} f(m | m₀) (1 - p_est(m)) p(m, Λ_{k+1}(m)) dm`
(Eqs. 6 and 7: a first-step mutant that does not establish and whose lineage produces
`(k + 1)`-step rescue lineages).

Source: Osmond, Otto and Martin (2020), Eqs. 5–7. -/
noncomputable def stepRate (P : Params) : ℕ → ℝ → ℝ
  | 0 => fun m₀ => P.U * ∫ m in Ioc 0 P.mmax, mutantPDF P.n P.lam P.mmax m₀ m * establishmentProb m
  | k + 1 => fun m₀ => P.U * ∫ m in Iic P.mmax,
      mutantPDF P.n P.lam P.mmax m₀ m * (1 - establishmentProb m) * rescueProb m (stepRate P k m)

/-- The **probability of rescue** `1 - (1 - p₀)^{N₀}` of a population of `N₀` independent
founders, each with the probability `p₀` of having rescuing descendants.

Source: Osmond, Otto and Martin (2020), Eq. 2. -/
noncomputable def foundersRescueProb (N₀ : ℕ) (p₀ : ℝ) : ℝ :=
  1 - (1 - p₀) ^ N₀

/-- The **probability of rescue** `1 - (1 - p(m₀, L))^{N₀}` of the page: `N₀` founders of growth
rate `m₀`, each with the probability `p₀ = p(m₀, L)` of having rescuing descendants, where `L` is
the total rate `∑_{i ≥ 1} Λ_i(m₀)` of production of rescue genotypes (to be used with
`HasSum (fun k => stepRate P k m₀) L`).

Source: Osmond, Otto and Martin (2020), Eqs. 2 and 3, and the text after Eq. 3. -/
noncomputable def rescueProbability (N₀ : ℕ) (m₀ L : ℝ) : ℝ :=
  foundersRescueProb N₀ (rescueProb m₀ L)

/-! ### Elementary properties -/

/-- For `m ≠ 0`, `p(m, Λ) = 1 - exp (|m| (1 - √(1 + 2Λ / m²)))` (derived here). -/
theorem rescueProb_eq_of_ne {m : ℝ} (hm : m ≠ 0) (Λ : ℝ) :
    rescueProb m Λ = 1 - Real.exp (|m| * (1 - Real.sqrt (1 + 2 * Λ / m ^ 2))) := by
  unfold rescueProb
  congr 2
  have hm2 : 0 < m ^ 2 := by positivity
  have habs : |m| = Real.sqrt (m ^ 2) := (Real.sqrt_sq_eq_abs m).symm
  have h : |m| * Real.sqrt (1 + 2 * Λ / m ^ 2) = Real.sqrt (m ^ 2 + 2 * Λ) := by
    rw [habs, ← Real.sqrt_mul hm2.le]
    congr 1
    field_simp
  rw [mul_sub, mul_one, h]

/-- `p(m, 0) = 0`. -/
theorem rescueProb_zero (m : ℝ) : rescueProb m 0 = 0 := by
  simp [rescueProb, Real.sqrt_sq_eq_abs]

/-- `p(m, Λ) ≥ 0` for `Λ ≥ 0`. -/
theorem rescueProb_nonneg (m : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 ≤ rescueProb m Λ := by
  unfold rescueProb
  have h : |m| ≤ Real.sqrt (m ^ 2 + 2 * Λ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have := Real.exp_le_one_iff.2 (sub_nonpos.2 h)
  linarith

/-- `p(m, Λ) ≤ 1`. -/
theorem rescueProb_le_one (m Λ : ℝ) : rescueProb m Λ ≤ 1 := by
  unfold rescueProb
  linarith [Real.exp_pos (|m| - Real.sqrt (m ^ 2 + 2 * Λ))]

/-- `0 ≤ p_est(m) ≤ 1`. -/
theorem establishmentProb_mem_Icc (m : ℝ) : establishmentProb m ∈ Icc (0 : ℝ) 1 := by
  unfold establishmentProb
  split_ifs with h
  · refine ⟨?_, by linarith [Real.exp_pos (-(2 * m))]⟩
    have : Real.exp (-(2 * m)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  · exact ⟨le_rfl, zero_le_one⟩

/-- The approximation `P ≈ 1 - exp (-N₀ p₀)` of the probability of rescue is a lower bound
(derived here). -/
theorem one_sub_exp_neg_le_foundersRescueProb (N₀ : ℕ) {p₀ : ℝ} (h1 : p₀ ≤ 1) :
    1 - Real.exp (-(N₀ * p₀)) ≤ foundersRescueProb N₀ p₀ := by
  unfold foundersRescueProb
  have h : (1 - p₀) ^ N₀ ≤ Real.exp (-(N₀ * p₀)) := by
    have h2 : 1 - p₀ ≤ Real.exp (-p₀) := by linarith [Real.add_one_le_exp (-p₀)]
    calc (1 - p₀) ^ N₀ ≤ (Real.exp (-p₀)) ^ N₀ := pow_le_pow_left₀ (by linarith) h2 N₀
      _ = Real.exp (-(N₀ * p₀)) := by rw [← Real.exp_nat_mul]; ring_nf
  linarith

/-- Without a source of rescue genotypes, the probability of rescue is `0`. -/
theorem rescueProbability_zero_rate (N₀ : ℕ) (m₀ : ℝ) : rescueProbability N₀ m₀ 0 = 0 := by
  simp [rescueProbability, foundersRescueProb, rescueProb_zero]

/-! ### Feller's branching diffusion -/

/-- A function `f : ℝ → ℝ` is a **test function** when it is twice continuously differentiable
with `f`, `f'` and `f''` bounded. -/
def IsTestFunction (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ (∃ C, ∀ x, |deriv f x| ≤ C) ∧
    ∃ C, ∀ x, |deriv (deriv f) x| ≤ C

/-- The **generator** `x f''(x) / 2 + m x f'(x)` of Feller's branching diffusion with growth rate
`m` and offspring variance `1`. -/
noncomputable def fellerGenerator (m : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x / 2 * deriv (deriv f) x + m * x * deriv f x

/-- `Z` is **Feller's branching diffusion** with growth rate `m` started at `x₀` on the probability
space `(Ω, P)`: a process with continuous nonnegative paths, `Z 0 = x₀` almost surely, such that
`f(Z_t) - ∫₀ᵗ (A f)(Z_s) ds` is a martingale for the natural filtration of `Z`, for every test
function `f`, with the generator `A f(x) = x f''(x) / 2 + m x f'(x)`: the diffusion
`dZ = m Z dt + √Z dW`, which models a lineage with growth rate `m` and variance `1` in the
diffusion approximation.

Source: Osmond, Otto and Martin (2020), Mathematical Analysis, after Eq. 2 (the diffusion
approximation of the demography, after Martin et al. 2013). -/
structure IsFellerProcess {Ω : Type*} [MeasurableSpace Ω] (m x₀ : ℝ) (P : Measure Ω)
    (Z : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Each `Z t` is measurable. -/
  measurable : ∀ t, StronglyMeasurable (Z t)
  /-- The paths are continuous. -/
  continuous : ∀ w, Continuous fun t => Z t w
  /-- The paths are nonnegative. -/
  nonneg : ∀ t w, 0 ≤ Z t w
  /-- The process starts at `x₀`. -/
  initial : ∀ᵐ w ∂P, Z 0 w = x₀
  /-- The martingale problem of the generator. -/
  martingale : ∀ f, IsTestFunction f →
    Martingale (fun (t : ℝ≥0) (w : Ω) =>
      f (Z t w) - ∫ s in (0 : ℝ)..t, fellerGenerator m f (Z s.toNNReal w))
      (Filtration.natural Z measurable) P

end Domains.Biology.PopulationGenetics.KStepRescue
