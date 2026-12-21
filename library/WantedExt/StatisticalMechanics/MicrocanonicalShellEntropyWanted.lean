/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.LDPSpeed

/-! # Microcanonical energy-shell measure and Boltzmann entropy density -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace WantedExt.StatisticalMechanics

/-- **Microcanonical energy-shell measure and Boltzmann entropy density.** Sequences are indexed
by `ℕ`: index `n` here is the page's `n + 1`. The shell measure is defined at every index with a
valid shell; only the entropy and large-deviation limits ignore a finite initial segment. Take
measure spaces `(Ω n, ν n)` with `ν n` σ-finite (probability and finite measures included), scales
`V n > 0` with `V n → ∞`, measurable Hamiltonians `H n` and mean energies `h n = H n / V n`. The
energy shell at energy density `u` of half-width `δ` is
$\Sigma_{n,\delta}(u) = \{\omega : |h_n(\omega) - u| \le \delta\}$. The specification has four
parts.

* `microcanonical n u δ` takes proofs that `δ > 0` and
  $0 < \nu_n(\Sigma_{n,\delta}(u)) < \infty$. On that domain it returns the normalized restriction
  of `ν n` to the shell, Mathlib's conditioned measure `ν n[|Σ]`, which gives a measurable `A`
  the mass $\nu_n(A \cap \Sigma)/\nu_n(\Sigma)$. There is no measure output outside that domain.
* `upper u` and `lower u` are the limits as `δ ↓ 0` of the lim sup and the lim inf in `n` of the
  growth rate $V_n^{-1} \log \nu_n(\Sigma_{n,\delta}(u))$, taken in $[-\infty, \infty]$ with
  $\log 0 = -\infty$ and $\log \infty = \infty$ (`ENNReal.log`).
* `entropy` is `some s` exactly when `lower u = s u` and `upper u = s u` for every `u`, and
  `none` otherwise: `s` is the microcanonical Boltzmann entropy density, in units with
  $k_B = 1$.
* If every `ν n` is a probability measure and the laws of the `h n` satisfy the large deviation
  principle at speed `V` with a rate function `I : ℝ → [0, ∞]` (`SatisfiesLDPAtSpeed`), then
  `entropy = some (-I)`: the entropy density exists and $I(u) = -s(u)$.

The underscored hypotheses are the page's setting, and the type can be formed without them. A
construction needs `_hV`, which makes the growth rates monotone in `δ` so that both limits exist,
and `_hH`, which makes each shell the preimage of a closed interval under the measurable `h n`, as
the last part needs. The last part does not need `_hprob`, and no part needs `_hVlim` or `_hν`.

Source: H. Touchette, "Equivalence and nonequivalence of ensembles: Thermodynamic, macrostate,
and measure levels", J. Stat. Phys. 159 (2015), 987–1016, §2, read in arXiv:1403.6608v2. Section
II.B gives the microcanonical measure as the prior conditioned on the thickened shell
$[u - r, u + r]$, $r > 0$ (Eqs. (5)–(7)). Section II.E gives the entropy
$s(u) = \lim_{r \to 0} \lim_{N \to \infty} N^{-1} \ln P_N\{h_N \in [u - r, u + r]\}$
(Eq. (18)) and states that this definition amounts to a large deviation principle for $h_N$ under
the prior (Eq. (20)). Touchette works at scale `N` and assumes the limits exist; the scale `V n`,
the separate upper and lower densities and the measure-space setting are this formulation's, as
on the page. The source does not prove the last part. -/
public def_wanted microcanonicalShellEntropy
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (ν : ∀ n, Measure (Ω n))
    [_hν : ∀ n, SigmaFinite (ν n)] (V : ℕ → ℝ) (_hV : ∀ n, 0 < V n)
    (_hVlim : Tendsto V atTop atTop) (H : ∀ n, Ω n → ℝ) (_hH : ∀ n, Measurable (H n)) :
    let h : ∀ n, Ω n → ℝ := fun n ω => H n ω / V n
    let shell : ∀ n, ℝ → ℝ → Set (Ω n) := fun n u δ => {ω | |h n ω - u| ≤ δ}
    let growth : ℝ → ℝ → ℕ → EReal := fun u δ n =>
      ((V n : ℝ) : EReal)⁻¹ * ENNReal.log (ν n (shell n u δ))
    let ShellMeasure := ∀ (n : ℕ) (u δ : ℝ), 0 < δ → 0 < ν n (shell n u δ) →
      ν n (shell n u δ) < ∞ → Measure (Ω n)
    { spec : ShellMeasure × (ℝ → EReal) × (ℝ → EReal) × Option (ℝ → EReal) //
      let (microcanonical, upper, lower, entropy) := spec
      (∀ n u δ (hδ : 0 < δ) (hpos : 0 < ν n (shell n u δ)) (hfin : ν n (shell n u δ) < ∞),
        microcanonical n u δ hδ hpos hfin = ProbabilityTheory.cond (ν n) (shell n u δ)) ∧
      (∀ u, Tendsto (fun δ => limsup (growth u δ) atTop) (𝓝[>] 0) (𝓝 (upper u))) ∧
      (∀ u, Tendsto (fun δ => liminf (growth u δ) atTop) (𝓝[>] 0) (𝓝 (lower u))) ∧
      (∀ s, entropy = some s ↔ ∀ u, lower u = s u ∧ upper u = s u) ∧
      (∀ (_hprob : ∀ n, IsProbabilityMeasure (ν n)) (I : ℝ → ℝ≥0∞),
        MathlibExt.Probability.LargeDeviationPrinciple.SatisfiesLDPAtSpeed V
          (fun n => (ν n).map (h n)) I →
        entropy = some (fun u => -(I u : EReal))) }

end WantedExt.StatisticalMechanics
