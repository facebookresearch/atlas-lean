/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraph

/-!
# Duality and ancestral types for the mutation–selection equation with pairwise interaction

For the eASG process of
`Domains.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraph` and the solution
`y(·; y₀)` of the mutation–selection equation with pairwise interaction
(`Domains.Biology.PopulationGenetics.MutationSelectionInteraction`):

* `exists_easgProcess`: the eASG process exists from every tree;
* `easg_duality`: `H(α, y(t; y₀)) = E_α[H(a_t, y₀)]` (Theorem 2.10);
* `exists_pasgProcess`, `pasg_duality`: the same for the pruned ASG (Corollary 2.17);
* `stratification_preserves_H`, `sasg_duality`: the stratification preserves the type probability
  (equation (2.5)), and the duality for the stratified ASG `s(ā_t)` (Theorem 2.22);
* `sasg_equilibrium_representation`: from a single line, `ℋ(𝒯_t, y₀)` converges almost surely, to a
  Bernoulli variable of parameter `y_∞(y₀)` if `y₀` is not an unstable equilibrium in `(0, 1)`,
  and the smallest and largest equilibria are the probabilities that the stratified ASG is
  absorbed in `{0}`, resp. never absorbed in `Δ` (Theorem 2.25; Corollary 2.26, which identifies
  `ℋ_∞` on the basins of `y_min` and `y_max`, is not stated separately);
* `ancestral_type_distribution`, `ancestral_type_distribution_at_equilibrium`: for `ν₀ = 0`, the
  ancestral type distribution `g_r(y₀)` and its limit (Theorem 2.32 and Corollary 2.33).

## References

* E. Baake, F. Cordero and S. Hummel, *Lines of descent in the deterministic mutation–selection
  model with pairwise interaction*, Ann. Appl. Probab. 32 (2022), 2400–2447,
  <https://doi.org/10.1214/21-AAP1736>; read as the preprint arXiv:1812.00872v3, whose numbering is
  used; the published text was not checked.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraphWanted

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Domains.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraph
open Domains.Biology.PopulationGenetics.MutationSelectionInteraction
open MathlibExt.Dynamics.EquilibriumStability

/-- **Existence of the eASG process.** For nonnegative `s`, `γ`, positive `u` and `ν₀ ∈ [0, 1]`,
from every tree there is a probability space with an eASG process started at that tree.

Source: Baake, Cordero and Hummel (2022), Definition 2.9. -/
theorem_wanted exists_easgProcess {s γ u ν₀ : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hu : 0 < u)
    (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1) (α₀ : Xi) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (a : ℝ≥0 → Ω → Xi), IsEASGProcess s γ u ν₀ P a ∧ ∀ ω, a 0 ω = α₀

/-- **Duality of the eASG** (Theorem 2.10). For nonnegative `s`, `γ`, positive `u`,
`ν₀ ∈ [0, 1]`, an eASG process `a` started at the tree `α₀`, and the solution `y` of the
mutation–selection equation with `y(0) = y₀ ∈ [0, 1]`, `H(α₀, y(t)) = E[H(a_t, y₀)]` for every
`t ≥ 0`.

Source: Baake, Cordero and Hummel (2022), Theorem 2.10. -/
theorem_wanted easg_duality {s γ u ν₀ : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hu : 0 < u)
    (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a : ℝ≥0 → Ω → Xi) (ha : IsEASGProcess s γ u ν₀ P a) (α₀ : Xi)
    (h0 : ∀ᵐ ω ∂P, a 0 ω = α₀) {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (0 : ℝ) 1) {y : ℝ → ℝ}
    (hy : IsSolution s γ u ν₀ y) (hy0 : y 0 = y₀) (t : ℝ≥0) :
    α₀.H (y t) = ∫ ω, (a t ω).H y₀ ∂P

/-- **Existence of the pASG process.** For nonnegative `s`, `γ`, positive `u` and `ν₀ ∈ [0, 1]`,
from every pruned tree there is a probability space with a pASG process started at that tree.

Source: Baake, Cordero and Hummel (2022), Section 2.5. -/
theorem_wanted exists_pasgProcess {s γ u ν₀ : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hu : 0 < u)
    (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1) {ᾱ : Xi} (hᾱ : IsPruned ᾱ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (a : ℝ≥0 → Ω → Xi), IsPASGProcess s γ u ν₀ P a ∧ ∀ ω, a 0 ω = ᾱ

/-- **Duality of the pASG** (Corollary 2.17). For nonnegative `s`, `γ`, positive `u`,
`ν₀ ∈ [0, 1]`, a pASG process `ā` started at the pruned tree `ᾱ`, and the solution `y` of the
mutation–selection equation with `y(0) = y₀ ∈ [0, 1]`, `H(ᾱ, y(t)) = E[H(ā_t, y₀)]` for every
`t ≥ 0`.

Source: Baake, Cordero and Hummel (2022), Corollary 2.17. -/
theorem_wanted pasg_duality {s γ u ν₀ : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hu : 0 < u)
    (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a : ℝ≥0 → Ω → Xi) (ha : IsPASGProcess s γ u ν₀ P a) {ᾱ : Xi}
    (hᾱ : IsPruned ᾱ) (h0 : ∀ᵐ ω ∂P, a 0 ω = ᾱ) {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (0 : ℝ) 1) {y : ℝ → ℝ}
    (hy : IsSolution s γ u ν₀ y) (hy0 : y 0 = y₀) (t : ℝ≥0) :
    ᾱ.H (y t) = ∫ ω, (a t ω).H y₀ ∂P

/-- **The stratification preserves the type probability** (equation (2.5)): for a pruned tree
`ᾱ` and every real `z`, `H(ᾱ, z) = ℋ(s(ᾱ), z)` (both sides are polynomials in `z`).

Source: Baake, Cordero and Hummel (2022), equation (2.5), a consequence of Lemma 4.9. -/
theorem_wanted stratification_preserves_H {ᾱ : Xi} (hᾱ : IsPruned ᾱ) (z : ℝ) :
    ᾱ.H z = Ups.H ᾱ.strat z

/-- **Duality of the sASG** (Theorem 2.22). Under the hypotheses of `pasg_duality`, the
stratified ASG `𝒯_t = s(ā_t)` satisfies `ℋ(s(ᾱ), y(t)) = E[ℋ(𝒯_t, y₀)]` for every `t ≥ 0`.

Source: Baake, Cordero and Hummel (2022), Theorem 2.22. -/
theorem_wanted sasg_duality {s γ u ν₀ : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hu : 0 < u)
    (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a : ℝ≥0 → Ω → Xi) (ha : IsPASGProcess s γ u ν₀ P a) {ᾱ : Xi}
    (hᾱ : IsPruned ᾱ) (h0 : ∀ᵐ ω ∂P, a 0 ω = ᾱ) {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (0 : ℝ) 1) {y : ℝ → ℝ}
    (hy : IsSolution s γ u ν₀ y) (hy0 : y 0 = y₀) (t : ℝ≥0) :
    Ups.H ᾱ.strat (y t) = ∫ ω, Ups.H (a t ω).strat y₀ ∂P

/-- **Stochastic representation of equilibria** (Theorem 2.25). Let `ā` be a
pASG process started at a single line (`leaf`), so that the stratified ASG `𝒯_t = s(ā_t)` starts
at one line. For every `y₀ ∈ [0, 1]`, `ℋ(𝒯_t, y₀)` converges almost surely, as `t → ∞`, to a
random variable `ℋ_∞(y₀) ∈ [0, 1]`; if `y₀` is not an unstable equilibrium in `(0, 1)`,
`ℋ_∞(y₀)` has the Bernoulli law with parameter `y_∞(y₀) = lim_t y(t; y₀)`; and the smallest and
largest equilibria `y_min ≤ y_max` in `[0, 1]` are the probability that `𝒯` is absorbed in the
state `{0}` (the root of weight `0`) and the probability that it is never absorbed in the
cemetery state `Δ`.

The rate `u` is positive, as in the source: for `s = γ = u = 0` the process is constant, `ℋ`
is constant in time and the Bernoulli clause fails.

Source: Baake, Cordero and Hummel (2022), Theorem 2.25, including its last sentence on `y_min`
and `y_max`. -/
theorem_wanted sasg_equilibrium_representation {s γ u ν₀ : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ)
    (hu : 0 < u) (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a : ℝ≥0 → Ω → Xi) (ha : IsPASGProcess s γ u ν₀ P a)
    (h0 : ∀ᵐ ω ∂P, a 0 ω = Xi.leaf) :
    (∀ y₀ ∈ Icc (0 : ℝ) 1, ∃ Hinf : Ω → ℝ, Measurable Hinf ∧ (∀ ω, Hinf ω ∈ Icc (0 : ℝ) 1) ∧
      ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => Ups.H (a t ω).strat y₀) atTop (𝓝 (Hinf ω))) ∧
    (∀ y₀ ∈ Icc (0 : ℝ) 1, ¬ IsUnstableInteriorEquilibrium s γ u ν₀ y₀ →
      ∀ y : ℝ → ℝ, IsSolution s γ u ν₀ y → y 0 = y₀ → ∀ yinf : ℝ, Tendsto y atTop (𝓝 yinf) →
      ∀ Hinf : Ω → ℝ, Measurable Hinf →
        (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => Ups.H (a t ω).strat y₀) atTop (𝓝 (Hinf ω))) →
        P {ω | Hinf ω = 1} = ENNReal.ofReal yinf ∧ P {ω | Hinf ω = 0} = ENNReal.ofReal (1 - yinf)) ∧
    (∀ ymin ymax : ℝ, IsLeast {y | y ∈ Icc (0 : ℝ) 1 ∧ field s γ u ν₀ y = 0} ymin →
      IsGreatest {y | y ∈ Icc (0 : ℝ) 1 ∧ field s γ u ν₀ y = 0} ymax →
      P {ω | ∃ t : ℝ≥0, (a t ω).strat = some WTree.zero} = ENNReal.ofReal ymin ∧
      P {ω | ∀ t : ℝ≥0, (a t ω).strat ≠ none} = ENNReal.ofReal ymax)

/-- **Ancestral type distribution** (Theorem 2.32). Let `ν₀ = 0` and `a` be an eASG process
started at a single line, and `y` the solution of the mutation–selection equation with
`y(0) = y₀ ∈ [0, 1]`. The probability `g_r(y₀) = E[H⋆(a_r, y₀)]` that the ancestor, `r` time
units back, of an individual sampled today has the unfit type, when the unfit frequency at that
past time is `y₀`, is
`y₀ exp (-∫₀^r (1 - y(ξ)) (s + γ (1 - y(ξ))) dξ)`, and `g_∞(y₀) = lim_{r → ∞} g_r(y₀)` exists.

Source: Baake, Cordero and Hummel (2022), Theorem 2.32 (with the definition of `g_r` of
Section 2.8). -/
theorem_wanted ancestral_type_distribution {s γ u : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hu : 0 < u)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ≥0 → Ω → Xi) (ha : IsEASGProcess s γ u 0 P a) (h0 : ∀ᵐ ω ∂P, a 0 ω = Xi.leaf)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (0 : ℝ) 1) {y : ℝ → ℝ} (hy : IsSolution s γ u 0 y)
    (hy0 : y 0 = y₀) :
    (∀ r : ℝ≥0, ∫ ω, (a r ω).Hstar y₀ ∂P =
      y₀ * Real.exp (-∫ ξ in (0 : ℝ)..r, (1 - y ξ) * (s + γ * (1 - y ξ)))) ∧
    ∃ L : ℝ, Tendsto (fun r : ℝ≥0 => ∫ ω, (a r ω).Hstar y₀ ∂P) atTop (𝓝 L)

/-- **Long-term ancestral type distribution at equilibrium** (Corollary 2.33). Let `ν₀ = 0`,
`γ > 0`, `u > 0` and `a` an eASG process started at a single line, and write
`g_∞(z) = lim_r E[H⋆(a_r, z)]`. Then `g_∞(y_∞(1)) = 1`, and for `y₀ ∈ [0, 1)`, with
`y_∞(y₀) = lim_t y(t; y₀)`: in `Θ₁`, `g_∞(y_∞(y₀)) = 1`; in `Θ₂ᵃ`, `g_∞(y_∞(y₀)) = 0`; in
`Θ₂ᵇ ∪ Θ₃`, `g_∞(y_∞(y₀)) = 0` if `y₀ ≤ ȳ₊` and `= 1` if `y₀ > ȳ₊`. The case `γ = 0` is not
stated: the regions `Θ₁, Θ₂ᵃ, Θ₂ᵇ, Θ₃` and the thresholds of
`Domains.Biology.PopulationGenetics.MutationSelectionInteraction` are those of the source only for
`γ > 0`.

Source: Baake, Cordero and Hummel (2022), Corollary 2.33. -/
theorem_wanted ancestral_type_distribution_at_equilibrium {s γ u : ℝ} (hs : 0 ≤ s) (hγ : 0 < γ)
    (hu : 0 < u) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ≥0 → Ω → Xi) (ha : IsEASGProcess s γ u 0 P a) (h0 : ∀ᵐ ω ∂P, a 0 ω = Xi.leaf) :
    (∀ y : ℝ → ℝ, IsSolution s γ u 0 y → y 0 = 1 → ∀ yinf : ℝ, Tendsto y atTop (𝓝 yinf) →
      Tendsto (fun r : ℝ≥0 => ∫ ω, (a r ω).Hstar yinf ∂P) atTop (𝓝 1)) ∧
    ∀ y₀ ∈ Ico (0 : ℝ) 1, ∀ y : ℝ → ℝ, IsSolution s γ u 0 y → y 0 = y₀ →
      ∀ yinf : ℝ, Tendsto y atTop (𝓝 yinf) →
      (ThetaOne s γ u → Tendsto (fun r : ℝ≥0 => ∫ ω, (a r ω).Hstar yinf ∂P) atTop (𝓝 1)) ∧
      (ThetaTwoA s γ u → Tendsto (fun r : ℝ≥0 => ∫ ω, (a r ω).Hstar yinf ∂P) atTop (𝓝 0)) ∧
      (ThetaTwoB s γ u ∨ ThetaThree s γ u →
        (y₀ ≤ yPlus s γ u →
          Tendsto (fun r : ℝ≥0 => ∫ ω, (a r ω).Hstar yinf ∂P) atTop (𝓝 0)) ∧
        (yPlus s γ u < y₀ →
          Tendsto (fun r : ℝ≥0 => ∫ ω, (a r ω).Hstar yinf ∂P) atTop (𝓝 1)))

end WantedExt.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraphWanted
