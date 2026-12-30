/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.HerdImmunityFinalSize

/-!
# Social-distancing strategies that approach the herd-immunity final size

The controlled SIR model `Ṡ = -ℛ(τ) S I`, `İ = ℛ(τ) S I - I` (time in units of the infectious
period), its integral-form solutions `IsSolution 1 1 ℛ S I`, the admissible controls `Ω_ℛ`
(`HerdImmunityFinalSize.controlSet`), the herd-immunity level `S* = min {1, 1 / R̄}`
(`HerdImmunityFinalSize.herdImmunity`) and the final susceptible fraction
`Φ_R(S, I) = SIRSingleSwitchIntervention.finalSusceptible R S I` of the constant-`R` flow are those
of `Domains.Biology.Epidemiology.HerdImmunityFinalSize`, which states and proves the equilibrium
set and final-size results of Sereno et al. (2021), Sections 2 and 3. This file adds the peak
prevalence of the constant-`R` flow (`peakPrevalence`), the single-interval constant distancing
(`singleIntervalControl`), and the control strategies of the source's Section 4 as far as its
proofs establish them. The source's Theorem 4.3 (an optimal control of its problem `P_opt` exists,
approaches the objective and minimizes the social distancing index) is not stated, as the
source's proof does not establish it.

## Main results

* `goldilocks_distancing` (wanted): a goldilocks single-interval distancing approaches the
  epidemiological control objective as `τf → ∞` (Theorem 4.1, without its uniqueness claim).
* `wait_maintain_suspend` (wanted): so does a "wait, maintain, suspend" distancing, for every
  small enough initial prevalence, when `R_min ≤ 1` (Theorem 4.2).

## References

* J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
  "Minimizing the epidemic final size while containing the infected peak prevalence in SIR
  systems", arXiv:2111.05652v1 (2021), Section 3 (Definition 3.1) and Section 4 (Definition 4.1,
  Theorems 4.1–4.3, eqs. (3), (9) and (12)) with Appendix 2; published in Automatica 144 (2022),
  110496,
  https://doi.org/10.1016/j.automatica.2022.110496.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.FinalSizeOptimalDistancingWanted

open Real Set Filter
open scoped Topology
open Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize (IsSolution lockdownControl)
open Domains.Biology.Epidemiology.SIRSingleSwitchIntervention (finalSusceptible)
open Domains.Biology.Epidemiology.HerdImmunityFinalSize (herdImmunity controlSet)

/-- **Peak prevalence of the constant-`R` flow.** For `R > 0` and `S, I > 0`, the largest
infected fraction reached by the constant-`R` flow from `S` susceptible and `I` infected is `I`
when `R S ≤ 1` (the infected fraction only decreases) and `S + I - (1 + log (R S)) / R` otherwise,
the infected fraction at which the level curve of `S + I - (log S) / R` through `(S, I)` meets
`S = 1 / R`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
"Minimizing the epidemic final size while containing the infected peak prevalence in SIR
systems", arXiv:2111.05652v1 (2021), https://doi.org/10.48550/arXiv.2111.05652, eq. (3) and the
paragraph before it, as used in Section 4.1 to define `R̂si` (eq. (11)). -/
noncomputable def peakPrevalence (R S I : ℝ) : ℝ :=
  if R * S ≤ 1 then I else S + I - (1 + log (R * S)) / R

/-- **Single-interval constant distancing.** For `R̄ ≠ 0`, the reproduction number is the constant
`R` on the window `[τs, τf]` and the value `R̄` without intervention at every other time: `R̄` times
the bang-bang lockdown `FixedDurationLockdownFinalSize.lockdownControl (R / R̄)`, the scaling by
which `HerdImmunityFinalSize.controlSet` takes its controls from that module.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
"Minimizing the epidemic final size while containing the infected peak prevalence in SIR
systems", arXiv:2111.05652v1 (2021), https://doi.org/10.48550/arXiv.2111.05652, eq. (9). -/
noncomputable def singleIntervalControl (Rmax R τs τf : ℝ) (t : ℝ) : ℝ :=
  Rmax * lockdownControl (R / Rmax) τs τf t

/-- **Goldilocks single-interval distancing approaches the herd-immunity final size**
(Sereno et al., Theorem 4.1). Let `0 < R_min ≤ R̄`, let `S* = min {1, 1 / R̄}` and let `I_max > 0`
be the largest prevalence the health system accepts. Start from `(S(0), I(0)) = (1 - ε, ε)` with
`ε > 0` and `S(0) > S*`. A family of controls indexed by the end `τf` of the intervention window
approaches the epidemiological control objective (Definition 3.1) when, for every `η > 0` and every
large enough `τf`, the trajectory keeps `I(τ) ≤ I_max` for all `τ ≥ 0` and `S(τ)` ends within `η` of
`S*`.

Let `(S, I)` be the trajectory without intervention and let `τg ≥ 0` and `R_g ∈ [R_min, R̄]` be
such that from `(S(τg), I(τg))` the constant-`R_g` flow has final susceptible fraction `S*` and
peak prevalence `I_max` (Definition 4.1). Then the single-interval distancings with reproduction
number `R_g` on `[τg, τf]` approach the objective as `τf → ∞`.

The source's Theorem 4.1 also asserts that this goldilocks distancing is the only single-interval
distancing approaching the objective; that is not stated here, as the source's proof does not
establish it.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
"Minimizing the epidemic final size while containing the infected peak prevalence in SIR
systems", arXiv:2111.05652v1 (2021), https://doi.org/10.48550/arXiv.2111.05652,
Definitions 3.1 and 4.1 and Theorem 4.1, with its proof in Appendix 2. -/
theorem_wanted goldilocks_distancing (Rmin Rmax Imax : ℝ) (hRmin : 0 < Rmin) (hle : Rmin ≤ Rmax)
    (hImax : 0 < Imax) (ε τg Rg : ℝ) (S I : ℝ → ℝ) (hε : 0 < ε)
    (hS0 : herdImmunity Rmax < 1 - ε) (h : IsSolution 1 1 (fun _ => Rmax) S I) (hS : S 0 = 1 - ε)
    (hI : I 0 = ε) (hτg : 0 ≤ τg) (hRg : Rmin ≤ Rg) (hRgle : Rg ≤ Rmax)
    (hfinal : finalSusceptible Rg (S τg) (I τg) = herdImmunity Rmax)
    (hpeak : peakPrevalence Rg (S τg) (I τg) = Imax) :
    ∀ η > 0, ∀ᶠ τf in atTop, ∀ S' I' : ℝ → ℝ,
      IsSolution 1 1 (singleIntervalControl Rmax Rg τg τf) S' I' → S' 0 = 1 - ε → I' 0 = ε →
        (∀ τ, 0 ≤ τ → I' τ ≤ Imax) ∧ ∀ᶠ τ in atTop, |S' τ - herdImmunity Rmax| < η

/-- **"Wait, maintain, suspend" distancing approaches the herd-immunity final size**
(Sereno et al., Theorem 4.2). Let `0 < R_min ≤ R̄`, let `S* = min {1, 1 / R̄}` and let `I_max > 0`
be the largest prevalence the health system accepts. Start from `(S(0), I(0)) = (1 - ε, ε)` with
`ε > 0` and `S(0) > S*`. A family of controls indexed by the end `τf` of the intervention window
approaches the epidemiological control objective (Definition 3.1) when, for every `η > 0` and every
large enough `τf`, the trajectory keeps `I(τ) ≤ I_max` for all `τ ≥ 0` and `S(τ)` ends within `η` of
`S*`.

Suppose moreover `R_min ≤ 1` and `R̄ > 1`. Then for every small enough `ε > 0` there are times
`0 ≤ τs < τ1` and a constant `R ∈ [R_min, R̄]` such that the admissible controls equal to `R̄`
before `τs`, to `1 / S(τ)` on `[τs, τ1)` (holding the prevalence constant), to `R` on `[τ1, τf]`
and to `R̄` after `τf` (eq. (12)) approach the objective as `τf → ∞`.

The source states `0 < ε ≪ 1`; here it is "every small enough `ε`". The hypothesis `R_min ≤ 1`
makes the maintaining control `1 / S(τ)` admissible, which the source's proof uses without stating
it. As in the source's Theorem 4.2, `τs` is existential.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
"Minimizing the epidemic final size while containing the infected peak prevalence in SIR
systems", arXiv:2111.05652v1 (2021), https://doi.org/10.48550/arXiv.2111.05652,
Definition 3.1, eq. (12) and Theorem 4.2, with its proof in Appendix 2. -/
theorem_wanted wait_maintain_suspend (Rmin Rmax Imax : ℝ) (hRmin : 0 < Rmin)
    (hle : Rmin ≤ Rmax) (hImax : 0 < Imax) (hRmin1 : Rmin ≤ 1) (hRmax : 1 < Rmax) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ τs τ1 R : ℝ, 0 ≤ τs ∧ τs < τ1 ∧ Rmin ≤ R ∧ R ≤ Rmax ∧
      ∀ η > 0, ∀ᶠ τf in atTop, ∃ ρ S I : ℝ → ℝ,
        ρ ∈ controlSet Rmin Rmax τs τf ∧ IsSolution 1 1 ρ S I ∧ S 0 = 1 - ε ∧ I 0 = ε ∧
        (∀ t ∈ Ico τs τ1, ρ t = (S t)⁻¹) ∧ (∀ t ∈ Icc τ1 τf, ρ t = R) ∧
        (∀ τ, 0 ≤ τ → I τ ≤ Imax) ∧ ∀ᶠ τ in atTop, |S τ - herdImmunity Rmax| < η

end WantedExt.Biology.Epidemiology.FinalSizeOptimalDistancingWanted
