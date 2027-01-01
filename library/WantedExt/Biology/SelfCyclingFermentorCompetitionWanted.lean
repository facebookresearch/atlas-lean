/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.SelfCyclingFermentorDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Competition in the nutrient-driven self-cycling fermentor

The competition results for `n` species on one nutrient in the nutrient-driven self-cycling
fermentor, stated on the model of `Domains.Biology.Dynamics.SelfCyclingFermentor`.

## References

* [S. R. Smith?, T. Meadows and G. S. K. Wolkowicz, *Competition in the nutrient-driven
  self-cycling fermentation process*][smith2024selfcycling]
-/

@[expose] public section

namespace WantedExt.Biology.SelfCyclingFermentorCompetitionWanted

open Filter Set Polynomial Domains.Biology.Dynamics.SelfCyclingFermentor
open scoped BigOperators Topology

-- A periodic solution of period `T` in which only species `ℓ` is present: it starts at
-- `s(0) = s̄⁺` with `x_ℓ(0) > 0` and every other biomass zero, and has exactly one decanting
-- event in `(0, T]`.
@[nolint docBlame]
def IsSingleSpeciesOrbit {n : ℕ} (f : Fin n → ℝ → ℝ) (d : Fin n → ℝ) (r sIn sBar : ℝ)
    (ℓ : Fin n) (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ) (T : ℝ) : Prop :=
  IsPeriodicSolution f d r sIn sBar s x T ∧ s 0 = postDecant r sIn sBar ∧ 0 < x ℓ 0 ∧
    (∀ j, j ≠ ℓ → x j 0 = 0) ∧ (decantTimes s sBar ∩ Ioc 0 T).ncard = 1

-- The Floquet multipliers of the periodic solution `(s, x)` of period `T` are `a`, `b` and `c`,
-- read at the state it visits at time `τ`: the time-`T` map `flow T`, on the states with
-- nonnegative biomasses, has a derivative `M` there whose characteristic polynomial is
-- `(X - a)(X - b)(X - c)`.
@[nolint docBlame]
def HasFloquetMultipliers {n : ℕ} (f : Fin n → ℝ → ℝ) (d : Fin n → ℝ) (r sIn sBar : ℝ)
    (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ) (T τ a b c : ℝ) : Prop :=
  ∃ M : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ)),
    HasFDerivWithinAt (flow f d r sIn sBar T) M {q | ∀ i, 0 ≤ q.2 i} (state s x τ) ∧
      (M : (ℝ × (Fin n → ℝ)) →ₗ[ℝ] (ℝ × (Fin n → ℝ))).charpoly =
        (X - C a) * (X - C b) * (X - C c)

-- `Λ` is the third Floquet multiplier `Λⱼₖ` of a periodic solution in which only species `j` is
-- present, besides `1` and `1 - r`, read at a time strictly inside its first period (with two
-- species, `k` is the other one).
@[nolint docBlame]
def IsInvasionMultiplier {n : ℕ} (f : Fin n → ℝ → ℝ) (d : Fin n → ℝ) (r sIn sBar : ℝ)
    (j : Fin n) (Λ : ℝ) : Prop :=
  ∃ (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ) (T : ℝ), IsSingleSpeciesOrbit f d r sIn sBar j s x T ∧
    ∃ τ ∈ Ioo 0 T, HasFloquetMultipliers f d r sIn sBar s x T τ 1 (1 - r) Λ

/-- **Coexistence of competitors in the nutrient-driven self-cycling fermentor.** Let
`0 < r < 1`, `0 < s̄ < s_in` and `dⱼ ≥ 0`, let each response `fⱼ : ℝ → ℝ` be `C¹` and
non-decreasing with `fⱼ(0) = 0` and `fⱼ(s̄) > 0`, let `λⱼ` satisfy `fⱼ(λⱼ) = dⱼ`, and assume
`μ_min > 0`, where `s̄⁺ = r s_in + (1 - r) s̄`, `μⱼ = ∫_{s̄}^{s̄⁺} (1 - dⱼ / fⱼ(s)) ds`,
`λ_max = maxⱼ λⱼ` and
`μ_min = ∫_{s̄}^{λ_max} minⱼ(fⱼ - dⱼ) / minⱼ fⱼ ds + ∫_{λ_max}^{s̄⁺} minⱼ(fⱼ - dⱼ) / maxⱼ fⱼ ds`.
Solutions start at `s(0) = s̄⁺` and are taken on `t ≥ 0`.

1. Single species: if `μ_ℓ > 0`, there is a periodic solution, of some period `T`, with only
   species `ℓ` present, with exactly one decanting event per period, at `T`, where
   `x_ℓ(T⁻) = μ_ℓ / r` and `x_ℓ(T) = x_ℓ(0) = (1 - r) μ_ℓ / r`. Every periodic solution with only
   species `ℓ` present visits the same set of states, and that set is orbitally stable and
   attracts every solution with only species `ℓ` present.
2. Exclusion: if `fₖ(s) - dₖ < fⱼ(s) - dⱼ` for all `s ∈ (s̄, s̄⁺)`, then `xₖ(t) → 0` for every
   solution with every `xᵢ(0) ≥ 0` and `xⱼ(0) > 0`.
3. Two species (`n = 2`, `j ≠ k`):
   * every periodic solution with only species `j` present and one decanting event per period
     `T` has Floquet multipliers `1`, `1 - r` and a third one `Λⱼₖ`;
   * persistence: if `|Λⱼₖ| > 1` and `|Λₖⱼ| > 1`, every solution with `xⱼ(0) > 0` and
     `xₖ(0) > 0` has `liminf xⱼ > 0` and `liminf xₖ > 0`;
   * with `dⱼ = dₖ = 0`: `s + xⱼ + xₖ → s_in` for every solution with `xⱼ(0), xₖ(0) ≥ 0`, not
     both zero; on the set `s + xⱼ + xₖ = s_in`, exactly one holds: there is a periodic solution
     with both species present and one decanting event per period, every solution with both
     species present converges to the set of states of each periodic solution with only species
     `j` present, or the same with `k`; and if `|Λⱼₖ| > 1` and `|Λₖⱼ| > 1`, every
     solution with `xⱼ(0) > 0` and `xₖ(0) > 0` converges to the set of states of a periodic
     solution with both biomasses positive and one decanting event per period;
   * with `dⱼ = dₖ = 0` and Monod responses `fᵢ(s) = mᵢ s / (Kᵢ + s)` on `[0, ∞)`
     (`mᵢ, Kᵢ > 0`),
     `Λⱼₖ = (1 / (1 - r))^(mₖ(Kⱼ + s_in) / (mⱼ(Kₖ + s_in)) - 1)
       ((Kₖ + s̄⁺) / (Kₖ + s̄))^(mₖ(Kⱼ - Kₖ) / (mⱼ(Kₖ + s_in)))`,
     and if `|Λⱼₖ| > 1` and `|Λₖⱼ| > 1`, the curves `fⱼ` and `fₖ` cross in `(s̄, s̄⁺)`.

The Floquet multipliers of a periodic solution of period `T` are read as the roots of the
characteristic polynomial of the derivative of the time-`T` map, on the states with nonnegative
biomasses, at a state the solution visits at a time `τ ∈ (0, T)`. Convergence to a set of states
means that the distance from `(s(t), x(t))` to that set tends to `0`. Orbital stability means that
for every `ε > 0` some `δ > 0` keeps every solution with only species `ℓ` present and
`|x_ℓ(0) - (1 - r) μ_ℓ / r| < δ` within distance `ε` of the set for all `t ≥ 0`. A species is
present when its initial biomass is positive. The integrals in `μ_min` are oriented, and `λⱼ` may
be any solution of `fⱼ(λⱼ) = dⱼ`. The case `n = 0` is vacuous. These readings, and the
formulation of solutions, are this statement's conventions.

Sources: [S. R. Smith?, T. Meadows and G. S. K. Wolkowicz, *Competition in the nutrient-driven
self-cycling fermentation process* (§2, model (2.1), the assumptions on the parameters and the
responses, the definitions of `λⱼ`, `s̄⁺`, `μⱼ` and `μ_min` (2.2), assumed throughout, pp. 2–3;
Proposition 2, the single-species clause, which the source attributes to Smith and Wolkowicz,
p. 3; Proposition 3, the exclusion clause, and the remark after it that the response curves must
cross for coexistence, p. 3; §3, the Floquet multipliers `1`, `1 - r` and `Λⱼₖ`, and Theorem 1,
the persistence clause, p. 4; Lemma 1, Theorem 2 and Corollary 1, the clauses with
`dⱼ = dₖ = 0`, p. 4; equation (3.4), p. 5, and Appendix B, (B.5) and (B.6), pp. 10–12, the Monod
multiplier)][smith2024selfcycling]; preprint version [S. R. Smith?, T. Meadows and
G. S. K. Wolkowicz, *Competition in the nutrient-driven self-cycling fermentation process*
(Propositions 2 and 3, Theorem 1, Lemma 1, Theorem 2, Corollary 1, equation (3.4) and
Appendix B)][smith2024selfcyclingarxiv]. -/
theorem_wanted coexistence_in_selfCyclingFermentor {n : ℕ} (f : Fin n → ℝ → ℝ)
    (d lam : Fin n → ℝ) (r sIn sBar : ℝ)
    (hr₀ : 0 < r) (hr₁ : r < 1) (hsBar : 0 < sBar) (hsIn : sBar < sIn)
    (hd : ∀ j, 0 ≤ d j)
    (hf : ∀ j, ContDiff ℝ 1 (f j)) (hmono : ∀ j, Monotone (f j)) (hf₀ : ∀ j, f j 0 = 0)
    (hpos : ∀ j, 0 < f j sBar)
    (hlam : ∀ j, f j (lam j) = d j)
    (hμ : 0 < minCycleGrowth f d (⨆ j, lam j) r sIn sBar) :
    -- Single species.
    (∀ ℓ, 0 < cycleGrowth f d r sIn sBar ℓ →
      ∃ (sₒ : ℝ → ℝ) (xₒ : Fin n → ℝ → ℝ) (T : ℝ),
        IsSingleSpeciesOrbit f d r sIn sBar ℓ sₒ xₒ T ∧
        xₒ ℓ 0 = (1 - r) * cycleGrowth f d r sIn sBar ℓ / r ∧
        T ∈ decantTimes sₒ sBar ∧
        Tendsto (xₒ ℓ) (𝓝[<] T) (𝓝 (cycleGrowth f d r sIn sBar ℓ / r)) ∧
        (∀ (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ) (T' : ℝ), IsPeriodicSolution f d r sIn sBar s x T' →
          s 0 = postDecant r sIn sBar → (∀ j, j ≠ ℓ → x j 0 = 0) → 0 < x ℓ 0 →
          stateOrbit s x = stateOrbit sₒ xₒ) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ), IsSolution f d r sIn sBar s x →
          s 0 = postDecant r sIn sBar → (∀ j, j ≠ ℓ → x j 0 = 0) → 0 < x ℓ 0 →
          |x ℓ 0 - xₒ ℓ 0| < δ →
          ∀ t ∈ Ici (0 : ℝ), Metric.infDist (state s x t) (stateOrbit sₒ xₒ) < ε) ∧
        ∀ (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ), IsSolution f d r sIn sBar s x →
          s 0 = postDecant r sIn sBar → (∀ j, j ≠ ℓ → x j 0 = 0) → 0 < x ℓ 0 →
          Tendsto (fun t => Metric.infDist (state s x t) (stateOrbit sₒ xₒ)) atTop (𝓝 0)) ∧
    -- Exclusion.
    (∀ j k, j ≠ k → (∀ s ∈ Ioo sBar (postDecant r sIn sBar), f k s - d k < f j s - d j) →
      ∀ (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ), IsSolution f d r sIn sBar s x →
        s 0 = postDecant r sIn sBar → (∀ i, 0 ≤ x i 0) → 0 < x j 0 →
        Tendsto (x k) atTop (𝓝 0)) ∧
    -- Two species.
    (n = 2 → ∀ j k, j ≠ k →
      (∀ (sₒ : ℝ → ℝ) (xₒ : Fin n → ℝ → ℝ) (T : ℝ), IsSingleSpeciesOrbit f d r sIn sBar j sₒ xₒ T →
        ∀ τ ∈ Ioo 0 T, ∃ Λ, HasFloquetMultipliers f d r sIn sBar sₒ xₒ T τ 1 (1 - r) Λ) ∧
      (∀ Λjk Λkj, IsInvasionMultiplier f d r sIn sBar j Λjk →
        IsInvasionMultiplier f d r sIn sBar k Λkj → 1 < |Λjk| → 1 < |Λkj| →
        ∀ (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ), IsSolution f d r sIn sBar s x →
          s 0 = postDecant r sIn sBar → 0 < x j 0 → 0 < x k 0 →
          (∃ c > 0, ∀ᶠ t in atTop, c ≤ x j t) ∧ ∃ c > 0, ∀ᶠ t in atTop, c ≤ x k t) ∧
      (d j = 0 → d k = 0 →
        (∀ (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ), IsSolution f d r sIn sBar s x →
          s 0 = postDecant r sIn sBar → 0 ≤ x j 0 → 0 ≤ x k 0 → x j 0 + x k 0 ≠ 0 →
          Tendsto (fun t => s t + x j t + x k t) atTop (𝓝 sIn)) ∧
        (let coexist : Prop :=
            ∃ (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ) (T : ℝ),
              IsPeriodicSolution f d r sIn sBar s x T ∧ s 0 = postDecant r sIn sBar ∧
              s 0 + x j 0 + x k 0 = sIn ∧ 0 < x j 0 ∧ 0 < x k 0 ∧
              (decantTimes s sBar ∩ Ioc 0 T).ncard = 1
          let wins : Fin n → Prop := fun a =>
            ∀ (sₒ : ℝ → ℝ) (xₒ : Fin n → ℝ → ℝ) (T : ℝ),
              IsSingleSpeciesOrbit f d r sIn sBar a sₒ xₒ T →
              ∀ (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ), IsSolution f d r sIn sBar s x →
                s 0 = postDecant r sIn sBar → s 0 + x j 0 + x k 0 = sIn →
                0 < x j 0 → 0 < x k 0 →
                Tendsto (fun t => Metric.infDist (state s x t) (stateOrbit sₒ xₒ)) atTop
                  (𝓝 0)
          (coexist ∧ ¬ wins j ∧ ¬ wins k) ∨ (¬ coexist ∧ wins j ∧ ¬ wins k) ∨
            (¬ coexist ∧ ¬ wins j ∧ wins k)) ∧
        (∀ Λjk Λkj, IsInvasionMultiplier f d r sIn sBar j Λjk →
          IsInvasionMultiplier f d r sIn sBar k Λkj → 1 < |Λjk| → 1 < |Λkj| →
          ∀ (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ), IsSolution f d r sIn sBar s x →
            s 0 = postDecant r sIn sBar → 0 < x j 0 → 0 < x k 0 →
            ∃ (sₒ : ℝ → ℝ) (xₒ : Fin n → ℝ → ℝ) (T : ℝ),
              IsPeriodicSolution f d r sIn sBar sₒ xₒ T ∧
              (∀ t ∈ Ici (0 : ℝ), 0 < xₒ j t ∧ 0 < xₒ k t) ∧
              (decantTimes sₒ sBar ∩ Ioc 0 T).ncard = 1 ∧
              Tendsto (fun t => Metric.infDist (state s x t) (stateOrbit sₒ xₒ)) atTop
                (𝓝 0)) ∧
        ∀ m K : Fin n → ℝ, (∀ i, 0 < m i) → (∀ i, 0 < K i) →
          (∀ i, ∀ s ∈ Ici (0 : ℝ), f i s = m i * s / (K i + s)) →
          (∀ (sₒ : ℝ → ℝ) (xₒ : Fin n → ℝ → ℝ) (T : ℝ),
            IsSingleSpeciesOrbit f d r sIn sBar j sₒ xₒ T → ∀ τ ∈ Ioo 0 T,
              HasFloquetMultipliers f d r sIn sBar sₒ xₒ T τ 1 (1 - r)
                ((1 / (1 - r)) ^ (m k * (K j + sIn) / (m j * (K k + sIn)) - 1) *
                  ((K k + postDecant r sIn sBar) / (K k + sBar)) ^
                    (m k * (K j - K k) / (m j * (K k + sIn))))) ∧
          ∀ Λjk Λkj, IsInvasionMultiplier f d r sIn sBar j Λjk →
            IsInvasionMultiplier f d r sIn sBar k Λkj → 1 < |Λjk| → 1 < |Λkj| →
            ∃ s ∈ Ioo sBar (postDecant r sIn sBar), f j s = f k s))

end WantedExt.Biology.SelfCyclingFermentorCompetitionWanted
