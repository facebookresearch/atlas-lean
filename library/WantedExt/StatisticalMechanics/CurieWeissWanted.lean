/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.FiniteEnsembles
public import PhyslibExt.CondensedMatter.IsingModel.Gibbs
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

open scoped BigOperators
open MeasureTheory Chemistry.FiniteEnsembles

namespace WantedExt.StatisticalMechanics

/-- **The zero-field Curie–Weiss Hamiltonian is minus the squared spin sum divided by $2N$.**
For $N≥1$ spins $σ_i∈\{-1,1\}$, write $S=\sum_i σ_i$. The empirical magnetisation is
$m=S/N=-1+2k/N$ for some integer $0≤k≤N$, and $H=-S^2/(2N)=-Nm^2/2$.
The uniform reference probability $ν$ gives each configuration mass $2^{-N}$.
For every real $t$, $Z(t)=\sum_σ e^{-tH(σ)}$, $\widetilde Z(t)=2^{-N}Z(t)=\int e^{tNm^2/2}\,dν$,
and $p(t)=N^{-1}\log\widetilde Z(t)=N^{-1}\log Z(t)-\log 2$, with $p(0)=0$.
At $β>0$, the Gibbs mass is $μ(σ)=e^{-βH(σ)}/Z(β)=2^{-N}e^{βNm(σ)^2/2}/\widetilde Z(β)$.
For every real observable $f$, its expectation is $\int f\,dμ=\sum_σ μ(σ)f(σ)$.

Source: S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge
University Press (2017), Chapter 2, Definition 2.1 (background), https://doi.org/10.1017/9781316882603.

Source: R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer
(1985), Chapter IV, §IV.4 (background), https://doi.org/10.1007/978-1-4613-8533-2. -/
public def_wanted curieWeiss (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (hβ : 0 < β) :
    let Ω := StatMech.ConfigSpace (Fin N)
    Σ m : Ω → ℝ,
    Σ H : Ω → ℝ,
    Σ ν : Measure Ω,
    Σ Z : ℝ → ℝ,
    Σ Ztilde : ℝ → ℝ,
    Σ p : ℝ → ℝ,
    Σ μ : PMF Ω,
    {expectation : (Ω → ℝ) → ℝ //
      (∀ σ : Ω, m σ = (∑ i, StatMech.Ising.spin σ i) / (N : ℝ)) ∧
      (∀ σ : Ω, ∃ k : ℕ, k ≤ N ∧ m σ = -1 + 2 * (k : ℝ) / (N : ℝ)) ∧
      (∀ σ : Ω, H σ = -((∑ i, StatMech.Ising.spin σ i) ^ 2) / (2 * (N : ℝ)) ∧
        H σ = -((N : ℝ) / 2) * m σ ^ 2) ∧
      ν = Measure.uniformOfFinset Finset.univ ∧
      IsProbabilityMeasure ν ∧
      (∀ σ : Ω, (ν {σ}).toReal = ((2 : ℝ) ^ N)⁻¹) ∧
      Z = partitionFunction H ∧
      (∀ t : ℝ, Z t = ∑ σ : Ω, Real.exp (-t * H σ)) ∧
      (∀ t : ℝ, Ztilde t = ((2 : ℝ) ^ N)⁻¹ * Z t ∧
        Ztilde t = ∫ σ, Real.exp (t * (N : ℝ) / 2 * m σ ^ 2) ∂ν) ∧
      (∀ t : ℝ, p t = Real.log (Ztilde t) / (N : ℝ) ∧
        p t = Real.log (Z t) / (N : ℝ) - Real.log 2) ∧
      p 0 = 0 ∧
      (∀ σ : Ω, μ σ = ENNReal.ofReal (boltzmannProb H β σ) ∧
        (μ.toMeasure {σ}).toReal = Real.exp (-β * H σ) / Z β ∧
        (μ.toMeasure {σ}).toReal =
          ((2 : ℝ) ^ N)⁻¹ * Real.exp (β * (N : ℝ) / 2 * m σ ^ 2) / Ztilde β) ∧
      (∀ f : Ω → ℝ, expectation f = ∫ σ, f σ ∂μ.toMeasure ∧
        expectation f = ∑ σ : Ω, (μ σ).toReal * f σ)}

end WantedExt.StatisticalMechanics
