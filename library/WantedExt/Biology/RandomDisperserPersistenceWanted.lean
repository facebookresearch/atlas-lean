/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Probability.Process.HittingTime
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import MathlibExt.Probability.BranchingProcess.MultitypeGaltonWatson
public import MathlibExt.Probability.Distributions.Multinomial
public import MathlibExt.Probability.ErgodicMarkovChain
public import MathlibExt.Probability.FiniteMarkovChainConstruction

public section

namespace WantedExt.Biology.RandomDisperserPersistence

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability MathlibExt.Probability.MultitypeGaltonWatson
open MathlibExt.Probability.FiniteMarkovChain MathlibExt.Probability.MarkovChainConstruction
open scoped ENNReal

/-- **Random-disperser criterion for persistence of source–sink metapopulations.**
Bansaye and Lambert's criteria concern a population started by one individual in patch 1
(index 0). On a finite nonempty set of patches, individuals reproduce independently with
patch-specific offspring counts $N_i$ of means $m_i$ and finite $N_i\log^+ N_i$ moments.
Each child independently disperses according to the parent's row of the irreducible,
aperiodic stochastic matrix $D$. Assume $(m_i d_{ij})$ is primitive in each environment
and in at least one environment the offspring count in patch 1 is not almost surely one.

* In a constant environment they claim positive survival probability exactly when
  $m_1\mathbb E[\prod_{0<k<T}m_{X_k}]>1$, with $T$ the first positive return of the
  $D$-chain $X$ started at 1. The expectation may be infinite. Off the almost-sure event of
  return, take the product to be one and the time spent away to be zero.
* If $M=m_1>1$ and all other patches (at least one) have mean $m<1$, they give the test
  $M(1-p)+eMp>1$, with $p$ the probability of leaving 1. Conditional on leaving, the sink
  duration $S=T-1$ gives $e=\mathbb E[m^S]=\sum_{k\ge1}m^k\mathbb P(S=k)$.
* With two patches and alternating offspring laws, let the patch means be $(M_1,m_1)$ for
  even parent generations and $(M_2,m_2)$ for odd ones, and put $p=d_{12}$, $q=d_{21}$.
  They claim positive survival probability at even generations exactly when

    $$M_1M_2(1-p)^2+(M_1m_2+m_1M_2)pq+m_1m_2(1-q)^2>\min(2,1+M_1M_2m_1m_2(1-p-q)^2).$$

  They claim $p=q=1/2$, $m_1=m_2=m$ and $m(M_1+M_2)>4$ suffice, and survival is possible
  even with $M_1M_2\le1$ and $m_1m_2\le1$.

Source: [V. Bansaye and A. Lambert, *Past, growth and persistence of source-sink
metapopulations* (§1, Theorem 2.1, Proposition 2.2, Theorem 4.1 and following remark)
(not read; unverified)][bansaye2011past]. -/
theorem_wanted randomDisperser_persistence :
    let mean := fun ν : Measure ℕ => (GaltonWatson.mean ν).toReal
    let regular := fun {r : ℕ} (D : StochasticMatrix r) (N : Fin (r + 1) → Measure ℕ) =>
      (∀ i, IsProbabilityMeasure (N i) ∧
        Integrable (fun n : ℕ => (n : ℝ) * Real.posLog n) (N i)) ∧
      (Matrix.of fun i j => mean (N i) * D.prob i j).IsPrimitive
    let offspring := fun {r : ℕ} (D : StochasticMatrix r) (N : Fin (r + 1) → Measure ℕ) i =>
      (N i).bind fun n => (multinomial n (D.prob i) (D.nonneg i) (D.row_sum i)).toMeasure
    (∀ (r : ℕ) (D : StochasticMatrix r) (N : Fin (r + 1) → Measure ℕ),
      D.IsErgodic → regular D N → N 0 {1} ≠ 1 →
      let μ := markovChainMeasure (finiteChainKernel D) (Measure.dirac 0)
      let T := hittingAfter (fun k (x : ℕ → Fin (r + 1)) => x k) {0} 1
      let survives := extinctionProb (offspring D N) 0 < 1
      (survives ↔ 1 < GaltonWatson.mean (N 0) *
        ∫⁻ x, ∏ k ∈ Finset.Ioo 0 ((T x).untopD 0), GaltonWatson.mean (N (x k)) ∂μ) ∧
      (∀ m : ℝ, 0 < r → 1 < mean (N 0) → m < 1 → (∀ i, i ≠ 0 → mean (N i) = m) →
        let M := mean (N 0)
        let p := ∑ j ∈ Finset.univ.erase 0, D.prob 0 j
        let μ' := ProbabilityTheory.cond μ {x | x 1 ≠ 0}
        let S := fun x => (T x).untopD 0 - 1
        let e := ∫ x, m ^ S x ∂μ'
        HasSum (fun k : ℕ => m ^ (k + 1) * μ'.real {x | S x = k + 1}) e ∧
          (survives ↔ 1 < M * (1 - p) + e * M * p))) ∧
    (let periodic := fun (D : StochasticMatrix 1) (N₁ N₂ : Fin 2 → Measure ℕ) =>
       D.IsErgodic ∧ regular D N₁ ∧ regular D N₂ ∧ (N₁ 0 {1} ≠ 1 ∨ N₂ 0 {1} ≠ 1)
     let persists := fun (D : StochasticMatrix 1) (N₁ N₂ : Fin 2 → Measure ℕ) =>
       extinctionProb (fun i => (offspring D N₁ i).bind (offspringSum (offspring D N₂))) 0 < 1
     (∀ D N₁ N₂, periodic D N₁ N₂ →
       let M₁ := mean (N₁ 0)
       let M₂ := mean (N₂ 0)
       let m₁ := mean (N₁ 1)
       let m₂ := mean (N₂ 1)
       let p := D.prob 0 1
       let q := D.prob 1 0
       (persists D N₁ N₂ ↔
         min 2 (1 + M₁ * M₂ * m₁ * m₂ * (1 - p - q) ^ 2) <
           M₁ * M₂ * (1 - p) ^ 2 + (M₁ * m₂ + m₁ * M₂) * p * q + m₁ * m₂ * (1 - q) ^ 2) ∧
       (p = 1 / 2 → q = 1 / 2 → m₁ = m₂ → 4 < m₁ * (M₁ + M₂) → persists D N₁ N₂)) ∧
     ∃ D N₁ N₂, periodic D N₁ N₂ ∧ mean (N₁ 0) * mean (N₂ 0) ≤ 1 ∧
       mean (N₁ 1) * mean (N₂ 1) ≤ 1 ∧ persists D N₁ N₂)

end WantedExt.Biology.RandomDisperserPersistence
