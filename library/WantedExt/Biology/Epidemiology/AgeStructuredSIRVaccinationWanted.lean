/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AgeStructuredSIRVaccination

/-!
# Well-posedness of the nonlocal age-structured SIR model with vaccination campaigns

Colombo and Garavello (2019, Theorems 2.1 and 2.2) prove, under the hypotheses below, that the
nonlocal age-structured SIR model of `Domains.Biology.Epidemiology.AgeStructuredSIRVaccination`,
with age-targeted or time-targeted vaccination, has a unique nonnegative solution that depends
Lipschitz continuously on the initial datum in `L¹` and on the vaccination control in `L^∞`.

## Hypotheses beyond those printed in the source

The source states its Theorems 2.1 and 2.2 under its hypotheses (λ), (dr) and (IB) alone. Its
proofs apply its Theorem 3.1 (local existence and stability) and its Corollary 3.3 (nonnegativity
and existence on the whole interval `[0, T]`), whose hypotheses (POS), (NEG) and (EQ) it checks
for the model. The proof of Corollary 3.3 reads nonnegativity off the characteristic formula, and
obtains existence on the whole interval `[0, T]` from uniform bounds on the `L¹` and `L^∞` norms
and on the total variation of `Σ_i u_i(t)`, which it derives from (NEG) and (EQ) through its
Lemma 4.5 (SP.2)–(SP.3). For this model the balance terms add up to `-d_S S - d_I I - d_R R`
(`sourceS_add_sourceI_add_sourceR`). The statement below assumes `λ ≥ 0` and
`d_S, d_I, d_R, r_I ≥ 0` for all of its clauses.

## The time-targeted policy

Theorem 2.2 of the source asserts a solution in `C^{0,1}([0, T]; L¹)` for the time-targeted policy
as well; its proof applies Theorem 3.1 on each interval `[t̄_k, t̄_{k+1}]`. The statement below
asserts Lipschitz continuity in time on each slab between consecutive campaign times. The source
also writes the time-targeted control as `ν ∈ BV(𝕀; [0, 1]^N)`, but each `ν_k` is a function of
age, of bounded variation in age here.

## Lipschitz dependence

The constant of the stability estimate of Theorem 3.1 depends on the `L¹` norms and the total
variations of the data and on the parameters, among them the bound (3.12) on the total variation
of the boundary maps. The statement gives, for each bound `K` on the `L¹` norms and the total
variations of the initial profiles and on the total variations of the controls, one Lipschitz
constant for all data and controls within that bound.

Sources: R. M. Colombo and M. Garavello, *Well posedness and control in a nonlocal SIR model*,
Appl. Math. Optim. 84 (2021), 737–771, doi:10.1007/s00245-020-09660-9; preprint
arXiv:1910.07389, Theorems 2.1, 2.2 and 3.1, Corollary 3.3 and §4.4 (numbers refer to the
preprint).
-/

-- Why the statement assumes `λ ≥ 0` and `d_S, d_I, d_R, r_I ≥ 0`. By
-- `sourceS_add_sourceI_add_sourceR`, (NEG), the nonpositivity of the sum of the balance terms on
-- nonnegative densities, holds when `d_S, d_I, d_R ≥ 0`, and fails otherwise. Nonnegativity needs
-- `λ ≥ 0` and `r_I ≥ 0`: with `λ = -1`, all rates `0`, `S₀ = 𝟙_{[0, 1]}`, `I₀ = 𝟙_{[2, 3]}`,
-- `R₀ = 0` and zero inflows, `I < 0` near ages in `(0, 1)` for small `t > 0`.
--
-- Why the time-targeted policy gets Lipschitz continuity only on each slab. At a campaign time
-- `t̄_k` the profile of the susceptibles jumps by `ν_k S(t̄_k-, ·)` in `L¹`, so no solution of the
-- jump conditions is continuous in time unless the campaign vaccinates nobody.
--
-- Why the Lipschitz constant depends on the total variation of the controls. The boundary maps
-- of the age-targeted policy contain the control, so the bound (3.12) on their total variation
-- involves that of the control; the restarted profiles of the time-targeted policy contain it too.

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRVaccinationWanted

open MeasureTheory Set
open Domains.Biology.Epidemiology.AgeStructuredSIRVaccination

/-- **Well-posedness of the nonlocal age-structured SIR model with age- or time-targeted
vaccination** (Colombo and Garavello 2019, Theorems 2.1 and 2.2). Let `T > 0`. Let the rates `m`
satisfy their hypotheses (λ) and (dr): `TransmissionBounds Λinf ΛL` for the kernel `λ`,
and `RateBounds T Rinf RL R1` for each of `d_S, d_I, d_R, r_I`. Assume moreover `λ(a, a') ≥ 0`
for `a, a' ≥ 0` and `d_S, d_I, d_R, r_I ≥ 0` on `[0, T] × [0, ∞)`. Let the inflows `S_b, I_b, R_b`
at age `0` be nonnegative, integrable and of bounded variation on `[0, T]` (`IsInflow T`). Then:

* **age-targeted policy.** For all vaccination ages `0 < ā₀ < ⋯ < ā_{N-1}`:
  * for all initial profiles `S₀, I₀, R₀` that are nonnegative, integrable and of bounded
    variation on `[0, ∞)` (`IsInitialProfile`), and every control `η` with values in `[0, 1]` and
    of bounded variation on `[0, T]` (`IsAgeControl T`), there is a solution `(S, I, R)`
    (`IsAgeTargetedSolution`) with `S, I, R ∈ C^{0,1}([0, T]; L¹([0, ∞)))`, that is
    `‖S(t) - S(t')‖_{L¹} + ‖I(t) - I(t')‖_{L¹} + ‖R(t) - R(t')‖_{L¹} ≤ L |t - t'|` on `[0, T]` for
    some `L`, and
    `S, I, R ≥ 0` on `[0, T] × [0, ∞)`, and every solution agrees with it, for every
    `t ∈ [0, T]`, at almost every age `a ≥ 0`;
  * for every `K` there is `L` such that for all initial profiles `S₀, I₀, R₀, S₀', I₀', R₀'` with
    `L¹` norms and total variations at most `K`, all controls `η, η'` whose components have total
    variations at most `K` on `[0, T]`, all solutions `(S, I, R)` and `(S', I', R')` for
    `(S₀, I₀, R₀, η)` and `(S₀', I₀', R₀', η')`, every `ε` with `|η_j - η'_j| ≤ ε` almost
    everywhere on `[0, T]` for every `j`, and every `t ∈ [0, T]`,
    `‖(S, I, R)(t) - (S', I', R')(t)‖_{L¹} ≤ L (‖(S₀, I₀, R₀) - (S₀', I₀', R₀')‖_{L¹} + ε)`;
* **time-targeted policy.** For all campaign times `0 < t̄₀ < ⋯ < t̄_{N-1} ≤ T`, the same holds
  with controls `ν` with values in `[0, 1]` and of bounded variation on `[0, ∞)`
  (`IsTimeControl`), solutions `IsTimeTargetedSolution`, total variations of the controls taken
  on `[0, ∞)`, `|ν_k - ν'_k| ≤ ε` almost everywhere on `[0, ∞)`, and with `S, I, R` Lipschitz
  continuous in time in `L¹([0, ∞))` on each slab between consecutive campaign times
  (`slab T times k`) instead of on `[0, T]`.

Here `‖·‖_{L¹}` is the norm of `L¹([0, ∞))` (`eLpNorm · 1 (volume.restrict (Ici 0))`), and
`‖(S, I, R)‖_{L¹} = ‖S‖_{L¹} + ‖I‖_{L¹} + ‖R‖_{L¹}`.

Colombo and Garavello print the conclusion under (λ) and (dr) alone, and assert
`C^{0,1}([0, T]; L¹)` for the time-targeted policy too; their proofs give the statement above.

Source: R. M. Colombo and M. Garavello, *Well posedness and control in a nonlocal SIR model*,
Appl. Math. Optim. 84 (2021), 737–771; arXiv:1910.07389, Theorems 2.1 and 2.2. -/
public theorem_wanted well_posed {T Λinf ΛL Rinf RL R1 : ℝ} (hT : 0 < T) (m : Rates)
    (hκ : TransmissionBounds Λinf ΛL m.transmission)
    (hdS : RateBounds T Rinf RL R1 m.deathS) (hdI : RateBounds T Rinf RL R1 m.deathI)
    (hdR : RateBounds T Rinf RL R1 m.deathR) (hrI : RateBounds T Rinf RL R1 m.recovery)
    (hκ0 : ∀ a a', 0 ≤ a → 0 ≤ a' → 0 ≤ m.transmission a a')
    (hsign : ∀ t ∈ Icc 0 T, ∀ a, 0 ≤ a → 0 ≤ m.deathS t a ∧ 0 ≤ m.deathI t a ∧
      0 ≤ m.deathR t a ∧ 0 ≤ m.recovery t a)
    {Sb Ib Rb : ℝ → ℝ} (hSb : IsInflow T Sb) (hIb : IsInflow T Ib) (hRb : IsInflow T Rb) :
    (∀ (N : ℕ) (ages : Fin N → ℝ), IsVaccinationAges ages →
      (∀ (S₀ I₀ R₀ : ℝ → ℝ) (η : Fin N → ℝ → ℝ), IsInitialProfile S₀ → IsInitialProfile I₀ →
        IsInitialProfile R₀ → IsAgeControl T η →
        ∃ S I R : ℝ → ℝ → ℝ, IsAgeTargetedSolution T m Sb Ib Rb ages η S₀ I₀ R₀ S I R ∧
          (∃ L : ℝ, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T,
            eLpNorm (S t - S t') 1 (volume.restrict (Ici 0)) +
              eLpNorm (I t - I t') 1 (volume.restrict (Ici 0)) +
              eLpNorm (R t - R t') 1 (volume.restrict (Ici 0)) ≤ ENNReal.ofReal (L * |t - t'|)) ∧
          (∀ t ∈ Icc 0 T, ∀ a, 0 ≤ a → 0 ≤ S t a ∧ 0 ≤ I t a ∧ 0 ≤ R t a) ∧
          ∀ S' I' R' : ℝ → ℝ → ℝ, IsAgeTargetedSolution T m Sb Ib Rb ages η S₀ I₀ R₀ S' I' R' →
            ∀ t ∈ Icc 0 T, S' t =ᵐ[volume.restrict (Ici 0)] S t ∧
              I' t =ᵐ[volume.restrict (Ici 0)] I t ∧ R' t =ᵐ[volume.restrict (Ici 0)] R t) ∧
      ∀ K : ℝ, ∃ L : ℝ, ∀ (S₀ I₀ R₀ S₀' I₀' R₀' : ℝ → ℝ) (η η' : Fin N → ℝ → ℝ)
        (S I R S' I' R' : ℝ → ℝ → ℝ) (ε : ℝ),
        IsInitialProfileBoundedBy K S₀ → IsInitialProfileBoundedBy K I₀ →
        IsInitialProfileBoundedBy K R₀ → IsInitialProfileBoundedBy K S₀' →
        IsInitialProfileBoundedBy K I₀' → IsInitialProfileBoundedBy K R₀' →
        IsAgeControl T η → IsAgeControl T η' →
        (∀ j, eVariationOn (η j) (Icc 0 T) ≤ ENNReal.ofReal K) →
        (∀ j, eVariationOn (η' j) (Icc 0 T) ≤ ENNReal.ofReal K) →
        IsAgeTargetedSolution T m Sb Ib Rb ages η S₀ I₀ R₀ S I R →
        IsAgeTargetedSolution T m Sb Ib Rb ages η' S₀' I₀' R₀' S' I' R' →
        (∀ j, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), |η j t - η' j t| ≤ ε) →
        ∀ t ∈ Icc 0 T,
          eLpNorm (S t - S' t) 1 (volume.restrict (Ici 0)) +
              eLpNorm (I t - I' t) 1 (volume.restrict (Ici 0)) +
              eLpNorm (R t - R' t) 1 (volume.restrict (Ici 0)) ≤
            ENNReal.ofReal L * (eLpNorm (S₀ - S₀') 1 (volume.restrict (Ici 0)) +
              eLpNorm (I₀ - I₀') 1 (volume.restrict (Ici 0)) +
              eLpNorm (R₀ - R₀') 1 (volume.restrict (Ici 0)) + ENNReal.ofReal ε)) ∧
    (∀ (N : ℕ) (times : Fin N → ℝ), IsCampaignTimes T times →
      (∀ (S₀ I₀ R₀ : ℝ → ℝ) (ν : Fin N → ℝ → ℝ), IsInitialProfile S₀ → IsInitialProfile I₀ →
        IsInitialProfile R₀ → IsTimeControl ν →
        ∃ S I R : ℝ → ℝ → ℝ, IsTimeTargetedSolution T m Sb Ib Rb times ν S₀ I₀ R₀ S I R ∧
          (∀ k, ∃ L : ℝ, ∀ t ∈ slab T times k, ∀ t' ∈ slab T times k,
            eLpNorm (S t - S t') 1 (volume.restrict (Ici 0)) +
              eLpNorm (I t - I t') 1 (volume.restrict (Ici 0)) +
              eLpNorm (R t - R t') 1 (volume.restrict (Ici 0)) ≤ ENNReal.ofReal (L * |t - t'|)) ∧
          (∀ t ∈ Icc 0 T, ∀ a, 0 ≤ a → 0 ≤ S t a ∧ 0 ≤ I t a ∧ 0 ≤ R t a) ∧
          ∀ S' I' R' : ℝ → ℝ → ℝ,
            IsTimeTargetedSolution T m Sb Ib Rb times ν S₀ I₀ R₀ S' I' R' →
            ∀ t ∈ Icc 0 T, S' t =ᵐ[volume.restrict (Ici 0)] S t ∧
              I' t =ᵐ[volume.restrict (Ici 0)] I t ∧ R' t =ᵐ[volume.restrict (Ici 0)] R t) ∧
      ∀ K : ℝ, ∃ L : ℝ, ∀ (S₀ I₀ R₀ S₀' I₀' R₀' : ℝ → ℝ) (ν ν' : Fin N → ℝ → ℝ)
        (S I R S' I' R' : ℝ → ℝ → ℝ) (ε : ℝ),
        IsInitialProfileBoundedBy K S₀ → IsInitialProfileBoundedBy K I₀ →
        IsInitialProfileBoundedBy K R₀ → IsInitialProfileBoundedBy K S₀' →
        IsInitialProfileBoundedBy K I₀' → IsInitialProfileBoundedBy K R₀' →
        IsTimeControl ν → IsTimeControl ν' →
        (∀ k, eVariationOn (ν k) (Ici 0) ≤ ENNReal.ofReal K) →
        (∀ k, eVariationOn (ν' k) (Ici 0) ≤ ENNReal.ofReal K) →
        IsTimeTargetedSolution T m Sb Ib Rb times ν S₀ I₀ R₀ S I R →
        IsTimeTargetedSolution T m Sb Ib Rb times ν' S₀' I₀' R₀' S' I' R' →
        (∀ k, ∀ᵐ a ∂(volume.restrict (Ici 0)), |ν k a - ν' k a| ≤ ε) →
        ∀ t ∈ Icc 0 T,
          eLpNorm (S t - S' t) 1 (volume.restrict (Ici 0)) +
              eLpNorm (I t - I' t) 1 (volume.restrict (Ici 0)) +
              eLpNorm (R t - R' t) 1 (volume.restrict (Ici 0)) ≤
            ENNReal.ofReal L * (eLpNorm (S₀ - S₀') 1 (volume.restrict (Ici 0)) +
              eLpNorm (I₀ - I₀') 1 (volume.restrict (Ici 0)) +
              eLpNorm (R₀ - R₀') 1 (volume.restrict (Ici 0)) + ENNReal.ofReal ε))

end WantedExt.Biology.Epidemiology.AgeStructuredSIRVaccinationWanted
