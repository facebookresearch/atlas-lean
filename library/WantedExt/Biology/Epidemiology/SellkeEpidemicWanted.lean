/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SellkeEpidemic

/-!
# Generalized Sellke construction and final size of a degree-heterogeneous epidemic

The target concerns the joint state process, the almost-sure final size, the Markov chain of
degree counts for exponential periods, and the finite-degree mean limit and its instability.
-/

@[expose] public section

namespace Biology.Epidemiology.Sellke

open MeasureTheory
open scoped NNReal

/-- **Generalized Sellke construction and final size of a degree-heterogeneous epidemic.**
House states the following results for a population of $N$ individuals with independent integer
degrees $K_i ≥ 0$ of law $D$, independent infectious periods $T_i$ of law $Γ$ on $[0,∞)$ and an
independently chosen initial infective set (possibly fixed); all others start susceptible.
Given the degrees and initial set, unordered pairs have independent Poisson contacts at rates
$τ K_i K_j$ for $τ ≥ 0$, and susceptibles have independent exponential resistances of rates
$K_i$ (infinite resistance for degree zero). These two families and the periods are conditionally
independent. Initial infectives have resistance zero and infection time zero. Infection at $a$
lasts on $[a,a+T_i)$, then removal is permanent; a zero period means immediate removal.

The two models admit a joint realisation and give the same law of state paths: infection by
contact with an already infective individual, or at the infimum of times when $Λ(t)>Q_i$
(empty infimum $∞$), where $Λ(t)$ is $τ$ times the sum of degrees weighted by time spent
infectious up to $t$. In any nondecreasing resistance order with initial infectives first,
the limiting removed count in the latter model is almost surely the least $0 ≤ i ≤ N$ with
$Q_{i+1} > τ ∑_{j=1}^i K_j T_j$, taking $Q_{N+1}=∞$ and the empty sum to be zero.

For exponential periods of rate $γ>0$ and $m≤N$ uniformly chosen initial infectives, the counts
$(S_k,I_k)$ by degree form a continuous-time Markov chain. Changes $(-1,1)$ and $(0,-1)$ in
class $k$ have rates $τ k S_k ∑_l l I_l$ and $γ I_k$, respectively. For a fixed degree law
supported on $0,…,L-1$, fixed $m$ and $β=τ N$, the expected fractions at each fixed time
converge as $N$ grows to the solution from $(d,0)$, $d_k=D\{k\}$, of
$s'_k=-β k s_k ∑_l l ι_l$, $ι'_k=-s'_k-γ ι_k$. The disease-free state $(d,0)$ is an
equilibrium. For $r=β 𝔼_D[K^2]-γ>0$ it is Lyapunov unstable in the feasible region
$s_k,ι_k ≥ 0$, $s_k+ι_k ≤ d_k$. The growth rate $r$ is expressed as an eigenvalue of the
linearisation and the rate of growth of its degree-weighted infective component.

Source: [T. House, *Non-Markovian stochastic epidemics in extremely heterogeneous populations*
(arXiv:1403.2878, §§2.1–2.3, Definitions 1–3, Lemma 1, Theorems 1–3 and
growth rate)][house2014heterogeneous] (not read; unverified). -/
theorem_wanted generalizedSellke (D : Measure ℕ) [IsProbabilityMeasure D] :
    (∀ (N : ℕ) (τ : ℝ≥0) (Γ : Measure ℝ≥0) [IsProbabilityMeasure Γ]
        (ρ : Measure (Finset (Fin N))) [IsProbabilityMeasure ρ],
      (∃ X : Trial N, X.Follows D Γ τ ρ) ∧
      ∀ X : Trial N, X.Follows D Γ τ ρ → X.SameLawAndSize τ) ∧
    ∀ γ : ℝ≥0, 0 < γ →
      (∀ (N m : ℕ) (τ : ℝ≥0), m ≤ N → ∀ X : Trial N, X.MarkovModel D τ γ m →
        X.IsCountChain τ γ) ∧
      ∀ (L : ℕ) (β : ℝ≥0), D (Set.Iio L) = 1 →
        (∀ m, MeanLimit D β γ m L) ∧ Growth D β γ L

end Biology.Epidemiology.Sellke
