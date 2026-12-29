/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.SupercriticalPowerLawMutants

/-!
# Mutant subpopulation sizes in supercritical branching populations

Brouard's limit theorems for the branching process with mutation of
`Domains.Biology.CancerGenomics.SupercriticalPowerLawMutants`, in the power-law mutation regime
`n^{ℓ(v, u)} μ^{(n)}(v, u) → μ(v, u)`. Each statement provides one probability space carrying
processes `Z n` with the law `processLaw` of the model for every `n`, an auxiliary one-type
process `Z₀` with the wild type's rates, and the almost-sure limit `W` of `e^{-λ(wt) t} Z₀(t)`,
which has law `wLaw (λ(wt) / α(wt))`; the convergences hold in probability on that space.

* `stochasticExponents_of_growth_le`: on a finite graph satisfying `IsPowerLawModel` with
  `α(v) > 0` for every trait `v` with an outgoing edge and `λ(v) ≤ λ(wt)` for every trait `v`,
  and for `0 < T₁ < T₂`, the stochastic exponents `X^{(n)}_v(t)` converge to
  `1_{W > 0} λ(wt) (t - t(v))_+`, uniformly over traits `v` and times `t ∈ [T₁, T₂]`.
* `stochasticExponents_path`: on the path `0 → 1 → 2 → ⋯` with all labels at least some
  constant `c > 0`, positive division rates, nonnegative death rates, `λ(0) > 0` and mutation
  probabilities in `[0, 1]` in the power-law regime with positive coefficients, for every `N` and
  `0 < T₁ < T₂`, the exponents of the traits `i ≤ N` converge to
  `1_{W > 0} λ_max(i) (t - t̃(i))_+`, uniformly over those traits and `t ∈ [T₁, T₂]`; the path is
  truncated at `N + 1`.
* `firstOrderSizes`: on a finite graph satisfying `IsPowerLawModel` with `λ(v) ≤ λ(wt)` for
  every trait `v`, for every trait `v ≠ wt`, `Z^{(n)}_v(𝔱^{(n)}_t + s)` divided by
  `n^{t - t(v)} log^{θ(v)} n e^{λ(wt) s}` converges to `W ∑_{γ ∈ A(v)} w_γ(t)`, and the same at
  the hitting times of `n^t` by the wild type and by the total population with `W` replaced by
  `1_{W > 0}`, uniformly on compact subsets of `(t(v), ∞) × ℝ`.

## References

* V. Brouard, *Genetic composition of supercritical branching populations under power law
  mutation rates*, Ann. Appl. Probab. 35 (2025), 3717–3772,
  <https://doi.org/10.1214/25-aap2160>; numbering of arXiv:2309.12055v3: Theorems 2.7 and 2.9,
  Corollaries 2.10 and 2.12, Definition 4.2 and equation (4.6).
-/

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.SupercriticalPowerLawMutants

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.SupercriticalPowerLawMutantsWanted

/-- **Stochastic exponents under non-increasing growth rates.** Let `V` be a finite type of
traits with decidable equality, and let the landscape `L` and the mutation probabilities `p`
satisfy `L.IsPowerLawModel p`: no edge from a trait to itself, every trait is the end of a walk
from `wt`, edge labels are positive, `α ≥ 0`, `β ≥ 0`, `λ(wt) > 0`, `p n v u ≥ 0` on edges,
`∑_{u : adj v u} p n v u ≤ 1`, `μ(v, u) > 0` on edges and `n^{ℓ(v, u)} p n v u → μ(v, u)` for
every edge. Assume `α(v) > 0` for every trait `v` with an outgoing edge and `λ(v) ≤ λ(wt)` for
every trait `v`, and let `0 < T₁ < T₂`. Then there are a probability space `(Ω, P)`, processes
`Z n` with law `L.processLaw (p n)` for every `n`, a process `Z₀` with the law of the one-type
landscape `L.wildTypeOnly` with mutation probabilities `0`, and a random variable `W` with
`e^{-λ(wt) t} Z₀(t) → W` almost surely and law `wLaw (λ(wt) / α(wt))`, such that for every
`ε > 0` the probability that `|X^{(n)}_v(t) - 1_{W > 0} λ(wt) (t - t(v))_+| ≥ ε` for some trait
`v` and some `t ∈ [T₁, T₂]` tends to `0`.

The source allows `α(v) = 0` and `μ(v, u) = 0`. The condition on the traits with an outgoing edge
and the condition `μ(v, u) > 0` are added here.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Theorem 2.9
and Corollary 2.12, with `W` from Definition 4.2 and equation (4.6). -/
public theorem_wanted stochasticExponents_of_growth_le {V : Type*} [Fintype V] [DecidableEq V]
    (L : Landscape V) (p : ℕ → V → V → ℝ) (hL : L.IsPowerLawModel p)
    (hbirth : ∀ v u, L.adj v u → 0 < L.birth v)
    (hgrowth : ∀ v, L.growth v ≤ L.growth L.wt) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℕ → Ω → ℝ → V → ℕ)
      (Z₀ : Ω → ℝ → Unit → ℕ) (W : Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ n, P.map (Z n) = L.processLaw (p n)) ∧
      P.map Z₀ = L.wildTypeOnly.processLaw (fun _ _ => 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t => Real.exp (-(L.growth L.wt * t)) * Z₀ ω t ()) atTop
        (𝓝 (W ω))) ∧
      P.map W = wLaw (L.growth L.wt / L.birth L.wt) ∧
      ∀ ε > 0, Tendsto (fun n => P {ω | ∃ v, ∃ t ∈ Set.Icc T₁ T₂,
        ε ≤ |L.stochExponent n (Z n ω) v t - (if 0 < W ω then 1 else 0) * L.exponentLimit v t|})
        atTop (𝓝 0)

/-- **Stochastic exponents on the mono-directional path.** Let `ℓ, α, β, μ : ℕ → ℝ` be the
labels of the edges `(i, i + 1)`, the division rates, the death rates and the limiting
coefficients of the traits of the path `0 → 1 → 2 → ⋯`, and `p n i ∈ [0, 1]` the probability
that a daughter of a trait-`i` cell mutates to `i + 1`. Assume some `c > 0` has `c ≤ ℓ i` for
every `i` (`inf_i ℓ(i, i + 1) > 0`), `α i > 0`, `β i ≥ 0`, `λ(0) = α 0 - β 0 > 0`, `μ i > 0`
and `n^{ℓ i} p n i → μ i` for every `i`. Let `N` be a natural number and `0 < T₁ < T₂`. Then for
the truncated path landscape on `Fin (N + 2)` there are a probability space `(Ω, P)`,
processes `Z n` with law `processLaw` of that landscape and mutation probabilities `p n` for
every `n`, a process `Z₀` with the law of its one-type landscape `wildTypeOnly` with mutation
probabilities `0`, and a random variable `W` with `e^{-λ(0) t} Z₀(t) → W` almost surely and
law `wLaw (λ(0) / α(0))`, such that for every `ε > 0` the probability that
`|X^{(n)}_i(t) - 1_{W > 0} λ_max(i) (t - t̃(i))_+| ≥ ε` for some trait `i ≤ N` and some
`t ∈ [T₁, T₂]` tends to `0`, where `λ_max(i) = max_{j ≤ i} λ(j)` and
`t̃(i) = ∑_{j < i} ℓ(j) λ(0) / λ_max(j)`.

The source allows `α i = 0` and `μ i = 0`. The conditions `α i > 0` and `μ i > 0` are added here.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Theorem 2.9
and Corollary 2.10, with `W` from Definition 4.2 and equation (4.6). -/
public theorem_wanted stochasticExponents_path (ℓ α β μ : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (hℓ : ∃ c > 0, ∀ i, c ≤ ℓ i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 ≤ β i)
    (hgrowth : 0 < α 0 - β 0) (hp : ∀ n i, 0 ≤ p n i ∧ p n i ≤ 1) (hμ : ∀ i, 0 < μ i)
    (hscale : ∀ i, Tendsto (fun n : ℕ => (n : ℝ) ^ ℓ i * p n i) atTop (𝓝 (μ i)))
    (N : ℕ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℕ → Ω → ℝ → Fin (N + 2) → ℕ)
      (Z₀ : Ω → ℝ → Unit → ℕ) (W : Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∀ n, P.map (Z n) = (pathLandscape ℓ α β μ N).processLaw (fun i _ => p n i)) ∧
      P.map Z₀ = (pathLandscape ℓ α β μ N).wildTypeOnly.processLaw (fun _ _ => 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t => Real.exp (-((α 0 - β 0) * t)) * Z₀ ω t ()) atTop
        (𝓝 (W ω))) ∧
      P.map W = wLaw ((α 0 - β 0) / α 0) ∧
      ∀ ε > 0, Tendsto (fun n => P {ω | ∃ i : Fin (N + 2), (i : ℕ) ≤ N ∧
        ∃ t ∈ Set.Icc T₁ T₂, ε ≤ |(pathLandscape ℓ α β μ N).stochExponent n (Z n ω) i t -
          (if 0 < W ω then 1 else 0) * pathExponentLimit ℓ (fun j => α j - β j) i t|})
        atTop (𝓝 0)

/-- **First-order sizes of the mutant subpopulations.** Let `V` be a finite type of traits
with decidable equality, and let the landscape `L` and the mutation probabilities `p` satisfy
`L.IsPowerLawModel p`: no edge from a trait to itself, every trait is the end of a walk from
`wt`, edge labels are positive, `α ≥ 0`, `β ≥ 0`, `λ(wt) > 0`, `p n v u ≥ 0` on edges,
`∑_{u : adj v u} p n v u ≤ 1`, `μ(v, u) > 0` on edges and `n^{ℓ(v, u)} p n v u → μ(v, u)` for
every edge. Assume `λ(v) ≤ λ(wt)` for every trait `v`. Then there are a probability space
`(Ω, P)`, processes `Z n` with law `L.processLaw (p n)` for every `n`, a process `Z₀` with the
law of the one-type landscape `L.wildTypeOnly` with mutation probabilities `0`, and a random
variable `W` with `e^{-λ(wt) t} Z₀(t) → W` almost surely and law `wLaw (λ(wt) / α(wt))`, such
that for every trait `v ≠ wt`, every compact set `K ⊆ (t(v), ∞) × ℝ` and every `ε > 0`, the
probability that some `(t, s) ∈ K` has the distance between
`Z^{(n)}_v(𝔱^{(n)}_t + s) / (n^{t - t(v)} log^{θ(v)} n e^{λ(wt) s})` and
`W ∑_{γ ∈ A(v)} w_γ(t)` at least `ε` tends to `0`, and so do
the corresponding probabilities with `𝔱^{(n)}_t` replaced by the
hitting time `η^{(n)}_t` of `n^t` by the wild type, or by the hitting time `σ^{(n)}_t` of `n^t`
by the total population, and `W` replaced by `1_{W > 0}`; a hitting time of a level that is
never reached is `0`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Theorem 2.7,
with `W` from Definition 4.2 and equation (4.6). -/
public theorem_wanted firstOrderSizes {V : Type*} [Fintype V] [DecidableEq V]
    (L : Landscape V) (p : ℕ → V → V → ℝ) (hL : L.IsPowerLawModel p)
    (hgrowth : ∀ v, L.growth v ≤ L.growth L.wt) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℕ → Ω → ℝ → V → ℕ)
      (Z₀ : Ω → ℝ → Unit → ℕ) (W : Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ n, P.map (Z n) = L.processLaw (p n)) ∧
      P.map Z₀ = L.wildTypeOnly.processLaw (fun _ _ => 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t => Real.exp (-(L.growth L.wt * t)) * Z₀ ω t ()) atTop
        (𝓝 (W ω))) ∧
      P.map W = wLaw (L.growth L.wt / L.birth L.wt) ∧
      ∀ v, v ≠ L.wt → ∀ K : Set (ℝ × ℝ), IsCompact K →
        K ⊆ Set.Ioi (L.minLength v) ×ˢ Set.univ → ∀ ε > 0,
        Tendsto (fun n => P {ω | ∃ q ∈ K,
          ε ≤ |(Z n ω (L.timeScale n q.1 + q.2) v : ℝ) / L.sizeScale v n q.1 q.2 -
            W ω * L.admissibleWeight v q.1|}) atTop (𝓝 0) ∧
        Tendsto (fun n => P {ω | ∃ q ∈ K,
          ε ≤ |(Z n ω (L.wildTypeHitting n (Z n ω) q.1 + q.2) v : ℝ) /
              L.sizeScale v n q.1 q.2 -
            (if 0 < W ω then 1 else 0) * L.admissibleWeight v q.1|}) atTop (𝓝 0) ∧
        Tendsto (fun n => P {ω | ∃ q ∈ K,
          ε ≤ |(Z n ω (totalHitting n (Z n ω) q.1 + q.2) v : ℝ) /
              L.sizeScale v n q.1 q.2 -
            (if 0 < W ω then 1 else 0) * L.admissibleWeight v q.1|}) atTop (𝓝 0)

end WantedExt.Biology.CancerGenomics.SupercriticalPowerLawMutantsWanted
