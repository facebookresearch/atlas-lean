/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.AncestralInitiationGraph
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Decay of linkage disequilibrium across a selective sweep -/

@[expose] public section

namespace WantedExt.Biology.LinkageDisequilibriumDecayWanted

open MeasureTheory Filter Topology Convexity
open WantedExt.Biology.AncestralInitiationGraphWanted
open scoped BigOperators

/-- **Decay of linkage disequilibrium across a selective sweep.** Consider three ordered
biallelic sites $\{0,1,2\}$, a selected site $i_\bullet$, and neutral sites $L<R$, both
different from $i_\bullet$.
Allele zero at $i_\bullet$ has advantage $s>0$. The initial law $\nu$ is a probability law,
and each crossover rate $\varrho_i$, for $i\ne i_\bullet$, is nonnegative. Let $C_i$ be the
crossover tail extending away from the selected site. A crossover separates the neutral
sites when exactly one of $L,R$ belongs to $C_i$. Define $\varrho_{\rm s}$ as the sum of
these rates, and $\varrho_{\rm ns}$ as the sum of the remaining crossover rates.
Let $\omega$ and $\omega^{\rm ns}$ be continuous probability-valued solutions of the
selection–recombination equation from $\nu$, the latter with precisely the separating
rates set to zero. The equation holds on $t\ge0$, with a right derivative at zero.
Write $\omega^{(0)}$ for the pure-selection flow and
$\mathrm{Cor}(\mu)=\mu_{\{L,R\}}((1,1))-\mu_{\{L\}}(1)\mu_{\{R\}}(1)$.

For every $t\ge0$,
$\mathrm{Cor}(\omega_t)=e^{-(\varrho_{\rm s}t)}\mathrm{Cor}(\omega^{\rm ns}_t)$.
If $i_\bullet=1$, then $\varrho_{\rm ns}=0$.
Suppose a fit haplotype $x^{\rm mut}$ has positive initial mass and every other fit
haplotype has zero mass. Then $\omega^{(0)}_t$ converges coordinatewise to
$\delta_{x^{\rm mut}}$. If $\varrho_{\rm ns}=0$, then
$\mathrm{Cor}(\omega^{\rm ns}_t)\to0$. If $\varrho_{\rm ns}>0$, define
$J_U=\int_0^\infty \varrho_{\rm ns}e^{-(\varrho_{\rm ns}\tau)}
\omega^{(0)}_{U,\tau}(\mathbf{1}_U)\,d\tau$; then
$\mathrm{Cor}(\omega^{\rm ns}_t)\to J_{\{L,R\}}-J_{\{L\}}J_{\{R\}}$.
Under the same single-background assumption, $i_\bullet=1$ implies
$\mathrm{Cor}(\omega_t)\to0$. All limits are as $t\to\infty$; the integrals are
Lebesgue integrals over positive times. Positivity and nonmonotonic dependence in particular
examples are outside this statement.

Source: F. Alberti, C. Herrmann and E. Baake, "Selection, recombination, and the ancestral
initiation graph", Theoretical Population Biology 142 (2021), 46–56,
https://doi.org/10.1016/j.tpb.2021.08.001; arXiv:2101.10080, Section 4,
Lemma 4.1 and Proposition 4.2, https://doi.org/10.48550/arXiv.2101.10080. -/
public theorem_wanted cor_eq_exp_mul_and_tendsto
    (selected L R : Fin 3) (hLR : L < R)
    (hL : L ≠ selected) (hR : R ≠ selected)
    (s : ℝ) (hs : 0 < s)
    (ρ : Fin 3 → ℝ) (hρ : ∀ i, i ≠ selected → 0 ≤ ρ i)
    (ν : StdSimplex ℝ (Haplotype 3))
    (ω ωns : ℝ → Haplotype 3 → ℝ)
    (hω : IsSolution selected s ρ ν ω) :
    let separates : Fin 3 → Prop := fun i =>
      ¬ (L ∈ tail selected i ↔ R ∈ tail selected i)
    let ρs : ℝ := ∑ i ∈ Finset.univ.erase selected, if separates i then ρ i else 0
    let ρns : ℝ := ∑ i ∈ Finset.univ.erase selected, if separates i then 0 else ρ i
    let Cor : (Haplotype 3 → ℝ) → ℝ := fun μ =>
      marginal {L, R} μ (fun _ => true) -
        marginal {L} μ (fun _ => true) * marginal {R} μ (fun _ => true)
    let ω0 : ℝ → Haplotype 3 → ℝ := fun t => selectionFlow selected s t ν.weights
    let J : Finset (Fin 3) → ℝ := fun U =>
      ∫ τ in Set.Ioi (0 : ℝ),
        ρns * Real.exp (-(ρns * τ)) * marginal U (ω0 τ) (fun _ => true)
    ∀ (hωns : IsSolution selected s (fun i => if separates i then 0 else ρ i) ν ωns),
      (∀ t : ℝ, 0 ≤ t → Cor (ω t) = Real.exp (-(ρs * t)) * Cor (ωns t)) ∧
      (selected = 1 → ρns = 0) ∧
      (∀ xmut : Haplotype 3, xmut selected = false → 0 < ν.weights xmut →
        (∀ x : Haplotype 3, x selected = false → x ≠ xmut → ν.weights x = 0) →
        (∀ x : Haplotype 3,
          Tendsto (fun t => ω0 t x) atTop (𝓝 (if x = xmut then 1 else 0))) ∧
        (ρns = 0 → Tendsto (fun t => Cor (ωns t)) atTop (𝓝 0)) ∧
        (0 < ρns →
          Tendsto (fun t => Cor (ωns t)) atTop (𝓝 (J {L, R} - J {L} * J {R}))) ∧
        (selected = 1 → Tendsto (fun t => Cor (ω t)) atTop (𝓝 0)))

end WantedExt.Biology.LinkageDisequilibriumDecayWanted
