/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import MathlibExt.Probability.MinimalCTMC
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary

/-! # Species abundance in the neutral birth–death–immigration process -/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal

namespace Biology.NeutralSpeciesAbundance

/-- **Species abundance at equilibrium.** Immigrants arrive at rate $\alpha>0$, each founding
a new species. Independently, each individual dies at rate $\mu\ge0$ and gives birth at rate
$r\ge0$. With probability $\epsilon$ the newborn starts a species; otherwise it joins its
parent's species. The states are finitely supported vectors of counts $c_k$ of species of size
$k\ge1$, including the empty population. Write $C=\sum_k c_k$ and $N=\sum_k k c_k$.
Stationarity means that the minimal chain started in the given law has that law at every
nonnegative time. The following claims are attributed to Dessalles, D'Orsogna and Chou.

Without mutation ($\epsilon=0$), a stationary law exists exactly when $r<\mu$. For $0<r<\mu$,
put $p=r/\mu$, $a=\alpha/r$, $m=(\alpha/\mu)/(1-p)$ and $\theta_k=a p^k/k$. The stationary
mass is $(1-p)^a a^C p^N \prod_{k\ge1} 1/(k^{c_k} c_k!)$, in detailed balance with the rates.
The $c_k$ are independent Poisson variables of means $\theta_k$ and $C$ is Poisson of mean
$a\log(1/(1-p))$. For every real function $f$ on the nonnegative integers and $k\ge1$,
$c_k f(N)$ and $f(N+k)$ are integrable together and $E[c_k f(N)]=\theta_k E[f(N+k)]$
(both integrals are zero if undefined).

For $0<r<\mu$ and every $0\le\epsilon\le1$, a stationary law exists. Under any such law $N$
is negative binomial with shape $a$ and success probability $1-p$, mean $m$ and variance
$m/(1-p)$. For $\epsilon<1$, let $x=r(1-\epsilon)/\mu$. The size distribution across species,
$E[c_k]/E[C]$, gives mass $-x^k/(k\log(1-x))$ to $k\ge1$, and
$E[C]=m\log(1/(1-x))(1-x)/x$. At $\epsilon=1$, $C=N$ almost surely and $E[C]=m$, the left
limit of this formula.

Source: [R. Dessalles, M. D'Orsogna and T. Chou, *Exact steady-state distributions of
multispecies birth–death–immigration processes: effects of mutations and carrying capacity on
diversity* (arXiv, §§3–4)][dessalles2018diversity] (not read; unverified). -/
theorem_wanted stationary_species_abundance {α r μ : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hμ : 0 ≤ μ) :
    letI : MeasurableSpace (ℕ+ →₀ ℕ) := ⊤
    let C (c : ℕ+ →₀ ℕ) := c.sum fun _ n => n
    let N (c : ℕ+ →₀ ℕ) := c.sum fun k n => k.val * n
    let e (k : ℕ+) := Finsupp.single k (1 : ℕ)
    let exitRate (c : ℕ+ →₀ ℕ) := α + (r + μ) * N c
    let Q (ε : ℝ) := Matrix.of fun c d : ℕ+ →₀ ℕ =>
      if d = c then -exitRate c else
        (if d = c + e 1 then α + r * ε * N c else 0) +
        c.sum fun k n =>
          let rest := c - e k
          let smaller := if k = 1 then rest else rest + e (k - 1)
          (k.val : ℝ) * n * ((if d = rest + e (k + 1) then r * (1 - ε) else 0) +
            (if d = smaller then μ else 0))
    let stationary (ε : ℝ) (π : ProbabilityMeasure (ℕ+ →₀ ℕ)) :=
      ∃ ν, HasMinimalCTMCInputLaw (Q ε) (fun c => (exitRate c).toNNReal) π ν ∧
        ∀ t : ℝ≥0, ∀ c, ν {ω | minimalCTMCPath ω t = Sum.inl c} = (π : Measure (ℕ+ →₀ ℕ)) {c}
    ((∃ π, stationary 0 π) ↔ r < μ) ∧
    (0 < r → r < μ →
      let p := r / μ
      let a := α / r
      let m := (α / μ) / (1 - p)
      let θ (k : ℕ+) := a / k.val * p ^ k.val
      let x (ε : ℝ) := r * (1 - ε) / μ
      let richness (ε : ℝ) := m * Real.log (1 / (1 - x ε)) * (1 - x ε) / x ε
      Tendsto richness (𝓝[<] 1) (𝓝 m) ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, (∃ π, stationary ε π) ∧
        ∀ π, stationary ε π →
          let P := (π : Measure (ℕ+ →₀ ℕ))
          let meanC := ∫ c, (C c : ℝ) ∂P
          (∀ n, P.real {c | N c = n} = negBinomialPMF a (1 - p) n) ∧
          (∫ c, (N c : ℝ) ∂P) = m ∧
          variance (fun c => (N c : ℝ)) P = (α / μ) / (1 - p) ^ 2 ∧
          (ε < 1 → meanC = richness ε ∧ ∀ k : ℕ+,
            (∫ c, (c k : ℝ) ∂P) / meanC = -(x ε ^ k.val) / (k.val * Real.log (1 - x ε))) ∧
          (ε = 1 → (∀ᵐ c ∂P, C c = N c) ∧ meanC = m) ∧
          (ε = 0 →
            (∀ c, P.real {c} = (1 - p) ^ a * a ^ C c * p ^ N c *
              c.prod fun k n => 1 / ((k.val : ℝ) ^ n * n.factorial)) ∧
            IsDetailedBalance (fun c => P.real {c}) (Q 0) ∧
            iIndepFun (fun k (c : ℕ+ →₀ ℕ) => c k) P ∧
            (∀ k, HasLaw (fun c : ℕ+ →₀ ℕ => c k) (poissonMeasure (θ k).toNNReal) P) ∧
            HasLaw C (poissonMeasure (a * Real.log (1 / (1 - p))).toNNReal) P ∧
            ∀ (k : ℕ+) (f : ℕ → ℝ),
              let weighted (c : ℕ+ →₀ ℕ) := (c k : ℝ) * f (N c)
              let shifted (c : ℕ+ →₀ ℕ) := f (N c + k.val)
              (Integrable weighted P ↔ Integrable shifted P) ∧
              (∫ c, weighted c ∂P) = θ k * ∫ c, shifted c ∂P))

end Biology.NeutralSpeciesAbundance
