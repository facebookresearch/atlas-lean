/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.Probability.ProbabilityGeneratingFunction

/-!
# Generating-function martingales of a Galton–Watson process

The filtration records the population counts through each generation.

## References

* [R. Lyons and Y. Peres, *Probability on Trees and Networks* (corrected paperback,
  version of 19 August 2026, §5.1, pp. 134–135 and 137)][lyonsPeres2026trees].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.GaltonWatson

/-- Let `L (n, i)` be jointly independent measurable natural-valued random variables with
common law `ν` under `μ`. Independence implies that `μ` is a probability measure, so `ν` is
one as well. Both indices start at zero. From one ancestor, generation `n + 1` has size
$Z_{n+1} = \sum_{i < Z_n} L(n,i)$, with an empty sum equal to zero.

Each count is strongly measurable. Write $\mathcal G_n = \sigma(Z_0,\ldots,Z_n)$ and
$f(s) = \int s^k\,d\nu(k)$. For every $n \ge 0$ and $s \in [0,1]$,
$\mathbb E_\mu[s^{Z_{n+1}} \mid \mathcal G_n] = f(s)^{Z_n}$ almost surely.
For every deterministic sequence in $[0,1]$ satisfying $f(s_{n+1}) = s_n$ for all $n$,
$(s_n^{Z_n})_n$ is a martingale for this filtration and takes values in $[0,1]$ everywhere.
Here $0^0 = 1$.

The source uses (5.2) for a particular inverse-iterate sequence in the supercritical case.
It does not prove the sequence assertion in this generality.

Source: [R. Lyons and Y. Peres, *Probability on Trees and Networks* (corrected paperback,
version of 19 August 2026, §5.1, p. 134, (5.1), p. 135, proof of Proposition 5.2, (5.2),
and p. 137, proof of the Seneta–Heyde theorem)][lyonsPeres2026trees]. -/
theorem_wanted condExp_pow_and_martingale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure ℕ} {L : ℕ × ℕ → Ω → ℕ}
    (hL : ∀ j, Measurable (L j)) (hindep : iIndepFun L μ)
    (hlaw : ∀ j, μ.map (L j) = ν) {Z : ℕ → Ω → ℕ}
    (hzero : ∀ ω, Z 0 ω = 1)
    (hsucc : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), L (n, i) ω) :
    ∃ hZ : (∀ n, StronglyMeasurable (Z n)),
      let 𝒢 := Filtration.natural (β := fun _ : ℕ => ℕ) Z hZ
      (∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc 0 1 →
        μ[(fun ω => s ^ Z (n + 1) ω) | 𝒢 n] =ᵐ[μ] fun ω => pgf id ν s ^ Z n ω) ∧
      ∀ s : ℕ → ℝ, (∀ n, s n ∈ Set.Icc 0 1) → (∀ n, pgf id ν (s (n + 1)) = s n) →
        Martingale (fun n ω => s n ^ Z n ω) 𝒢 μ ∧
          ∀ n ω, s n ^ Z n ω ∈ Set.Icc 0 1

end MathlibExt.Probability.GaltonWatson
