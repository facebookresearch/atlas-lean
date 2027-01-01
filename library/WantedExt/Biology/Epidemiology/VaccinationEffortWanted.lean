/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.VaccinationEffort

/-!
# Maximal protective vaccination effort

Statement targets for Penn and Donnelly, *Optimality of Maximal-Effort Vaccination*,
Bulletin of Mathematical Biology 85 (2023), doi:10.1007/s11538-023-01179-8, Theorems 1–3.
These are terminal comparisons for the same initial data and locally effective vaccine.
They neither compare finite-time burdens nor identify a priority ordering of groups.

The last two statements are Theorems 1 and 2 of Penn and Donnelly, *Asymptotic analysis of
optimal vaccination policies*, Bulletin of Mathematical Biology 85 (2023), article 15,
doi:10.1007/s11538-022-01114-3, on the same model, for one group of size `ε` with weight `1 / ε`.
The first takes a family of programs that leaves part of this group unvaccinated up to a fixed
time, and compares it with the programs that give the group the first `ε` doses instead: these
have the smaller objective once `ε` is small enough. The second takes families of optimal programs
and gives one of them for which the vaccinated share of the group tends to `1` at every fixed time
by which vaccine has been available. Neither says that vaccinating this group first is optimal at a
given `ε`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.VaccinationEffortWanted

open Domains.Biology.Epidemiology.VaccinationEffort MeasureTheory Set Filter
open Domains.Biology.Epidemiology.VaccinationPriority (doses redirect delayedCoverage objective
  availableRate)
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- Theorem 1. Let `P` and `Q` be admissible for the same valid model. If
`∫₀ᵗ P.rate g ≤ ∫₀ᵗ Q.rate g` for every group `g` and time `t ≥ 0`, then the terminal
burdens satisfy `burden w Q ≤ burden w P` for nonnegative group weights and severity multipliers
in `[0,1]`. No common aggregate capacity or supply bound is needed. -/
theorem_wanted burden_le_of_dominates (m : Model ι) (hm : m.Valid) (w : Weights ι)
    (P Q : Program ι) (hP : Admissible m P) (hQ : Admissible m Q) (h : Dominates Q P) :
    burden w Q ≤ burden w P

/-- Theorem 2. In a valid model of total size one, suppose a feasible
minimizer of `burden w` exists under capacity `A` and supply `B`. Assume `Effort A B χ`: on
`[0,∞)`, `A,B ≥ 0`, `B` is nondecreasing and differentiable, `χ` is bounded and locally
integrable, and, writing `X(t) = ∫₀ᵗ χ`, its rate equals `A(t)` if `X(t) < B(t)` and
`min(A(t), B′(t))` otherwise. The derivative is within the half-line.

There is a minimizer `Q` with `∑ g, ∫₀ᵗ Q.rate g = min(X(t), 1)` for every `t ≥ 0`.
If `χ` is continuous within the half-line at almost every point there, there is a minimizer
whose total rate at **every** `t ≥ 0` is `χ(t)` for `X(t) < 1` and zero for `X(t) ≥ 1`. -/
theorem_wanted exists_optimal_fullEffort (m : Model ι) (hm : m.Valid) (w : Weights ι)
    (A B χ : ℝ → ℝ) (hχ : Effort A B χ) (hmin : ∃ P, Optimal m A B (burden w) P) :
    (∃ Q, Optimal m A B (burden w) Q ∧
      ∀ t ≥ 0, ∑ g, doses (Q.rate g) t = min (doses χ t) 1) ∧
    ((∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ContinuousWithinAt χ (Ici 0) t) →
      ∃ Q, Optimal m A B (burden w) Q ∧ ∀ t ≥ 0,
        ∑ g, Q.rate g t = if doses χ t < 1 then χ t else 0)

/-- Theorem 3. In a valid model with `Effort A B χ`, suppose `P`
minimizes `J(V) = burden w V + F(V.finalDoses)` over feasible programs for an arbitrary
function `F` of the terminal group-dose vector. Write `T = ∑ g, P.finalDoses g` and
`X(t) = ∫₀ᵗ χ`. There exists a minimizer `Q` of the same objective with
`Q.finalDoses = P.finalDoses` and `∑ g, ∫₀ᵗ Q.rate g = min(X(t), T)` at every `t ≥ 0`.

If `χ` is continuous within `[0,∞)` almost everywhere there, there is a minimizer with that same
terminal vector whose total rate is `χ(t)` when `X(t) < T` and zero when `X(t) ≥ T`, for every
`t ≥ 0`. This convention assigns zero at a finite switch without changing any integral; the
cumulative formula also covers a target approached only as `t → ∞` (Appendix A.6). -/
theorem_wanted exists_optimal_stoppedEffort (m : Model ι) (hm : m.Valid) (w : Weights ι)
    (F : (ι → ℝ) → ℝ) (A B χ : ℝ → ℝ) (hχ : Effort A B χ) (P : Program ι)
    (hP : Optimal m A B (fun V => burden w V + F V.finalDoses) P) :
    let target := ∑ g, P.finalDoses g
    let J := fun V => burden w V + F V.finalDoses
    (∃ Q, Optimal m A B J Q ∧ Q.finalDoses = P.finalDoses ∧
      ∀ t ≥ 0, ∑ g, doses (Q.rate g) t = min (doses χ t) target) ∧
    ((∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ContinuousWithinAt χ (Ici 0) t) →
      ∃ Q, Optimal m A B J Q ∧ Q.finalDoses = P.finalDoses ∧ ∀ t ≥ 0,
        ∑ g, Q.rate g t = if doses χ t < target then χ t else 0)

/-- Theorem 1 of *Asymptotic analysis of optimal vaccination policies*, equations (30)–(37) and
Appendix A. Fix a model `m` whose rates satisfy `Model.Rates` (local effectiveness of
vaccination for sources and recipients and `0 < muU ≤ muV`: constraint (18) together with the
recipient comparisons the source's proofs use), and in which every group `g ≠ v` starts with
`initialS g + initialI g = size g`. For `σ ∈ (0, 1)` and `ε ≥ 0`, `m.smallGroup v σ ε` gives
group `v` size `ε`, initial susceptible mass `σ ε` and initial infected mass `(1 - σ) ε`, and
keeps every other datum of `m`. The objective is `objective v ε p κ`, the rescaled weighted final
size (21), (24): weight `1 / ε` on group `v`, the fixed weight `p g` on every other group, and
breakthrough multipliers `κ g ∈ [0, 1]`.

Let `P ε` be a feasible program under capacity `A` and supply `B` at each `ε > 0`, and `P 0`
an admissible program at `ε = 0`. Suppose that:
* all rates `(P ε).rate` with `ε ≥ 0` vanish after a common time `T` (uniformly bounded finite
  support);
* for fixed `α ∈ (0, 1)` and `τ, w > 0` and every `ε > 0`, `∫₀^τ (P ε).rate v < α ε` and
  `w < ∑ g, ∫₀^τ (P ε).rate g` (`delayedCoverage`, (31));
* `|∫₀ᵗ (P 0).rate g - ∫₀ᵗ (P ε).rate g| < ε` for every `ε > 0`, group `g` and `t ≥ 0`, (34);
* at every `ε > 0` every group has a positive infected mass at some time `t ≥ 0`, and at `ε = 0`
  exactly the groups other than `v` do (`Π(ε)` and `Π(0)`, (35));
* `betaVU v j < betaUU v j` for some `j ≠ v` (36): vaccination protects members of group `v`
  against infection from group `j` strictly (its `0 ≤ betaVU v j` is part of `Model.Rates`).

Let `Ũ = redirect v ε (P ε).rate` give every dose of `P ε` to group `v` until `ε` doses have
been given and then follow `P ε`, without its later doses to `v` ((32)–(33)), and let `Q ε` be
an admissible program with rate `Ũ` at each `ε > 0`: its trajectory and final sizes, which the
source takes to exist for every feasible policy (§2.2). Then `Ũ` satisfies the rate, supply and
group-size constraints at each `ε > 0`, and for all sufficiently small `ε > 0`, `Q ε` has
strictly smaller objective than `P ε`.

Source: M. J. Penn and C. A. Donnelly, *Asymptotic analysis of optimal vaccination policies*,
Bulletin of Mathematical Biology 85 (2023), article 15, doi:10.1007/s11538-022-01114-3,
Theorem 1, equations (30)–(37), and Appendix A, equations (A1)–(A8). -/
theorem_wanted objective_redirect_lt_of_delayedCoverage [DecidableEq ι] (m : Model ι)
    (hm : m.Rates) (v : ι) (hinit : ∀ g ≠ v, m.initialS g + m.initialI g = m.size g) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (p κ : ι → ℝ) (hκ : ∀ g, κ g ∈ Icc (0 : ℝ) 1) (A B : ℝ → ℝ)
    (P : ℝ → Program ι) (hP : ∀ ε > 0, Feasible (m.smallGroup v σ ε) A B (P ε))
    (hP₀ : Admissible (m.smallGroup v σ 0) (P 0))
    (hsupp : ∃ T, ∀ ε ≥ 0, ∀ g t, T < t → (P ε).rate g t = 0) {α τ w : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hτ : 0 < τ) (hw : 0 < w)
    (hdelay : ∀ ε > 0, delayedCoverage v α τ w ε (P ε).rate)
    (hclose : ∀ ε > 0, ∀ g, ∀ t ≥ 0, |doses ((P 0).rate g) t - doses ((P ε).rate g) t| < ε)
    (hinf : ∀ ε > 0, ∀ g, ∃ t ≥ 0, 0 < ((P ε).path t g).i)
    (hinf₀ : ∀ g, (∃ t ≥ 0, 0 < ((P 0).path t g).i) ↔ g ≠ v)
    (hcontact : ∃ j ≠ v, m.betaVU v j < m.betaUU v j) (Q : ℝ → Program ι)
    (hQ : ∀ ε > 0, Admissible (m.smallGroup v σ ε) (Q ε) ∧
      (Q ε).rate = redirect v ε (P ε).rate) :
    (∀ ε > 0, Domains.Biology.Epidemiology.VaccinationPriority.Feasible
      (m.smallGroup v σ ε).size A B (redirect v ε (P ε).rate)) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), objective v ε p κ (Q ε).finalSize < objective v ε p κ (P ε).finalSize

/-- Theorem 2 of *Asymptotic analysis of optimal vaccination policies*, equation (43), with
equations (38), (40) and (41) and Appendix B. Take the model, the shrunken group `v` and the
objective of `objective_redirect_lt_of_delayedCoverage`, now with `σ = 1`: group `v` starts with
susceptible mass `ε` and no infected mass. The weights `p g` are nonnegative costs (the source's
argument uses that the objective is nonnegative, equation (B232)). The capacity `A` is
integrable on each `[0, t]`, so that the available rate `χ = availableRate A B` of (38) is
defined. The step (B233) of the source's proof applies its Appendix D, Theorem 18, which
assumes the supply `B` differentiable and a bounded solution `χ'` of the maximal-effort rule
(D379), which compares `∫₀ᵗ χ'` rather than `∫₀ᵗ A` with `B`; here, as in `Effort A B χ'`, `B` is
also nondecreasing (§2.2), `χ'` is integrable on each `[0, t]`, and `A` and `B` are nonnegative
on `[0, ∞)`, as feasibility already forces. Suppose that:
* `betaVU v j < betaUU v j` for some `j ≠ v` (36); this follows from the next condition and
  `Model.Rates`, and is kept because the source states it;
* `0 < ∑ j ≠ v, (betaUU v j - betaVU v j) · initialI j` (40): at time zero the force of infection
  on unvaccinated members of group `v` exceeds that on vaccinated ones;
* at every `ε > 0` every group has a positive infected mass at some time under every feasible
  program, and at `ε = 0` exactly the groups other than `v` do (`Π(ε)` and `Π(0)` of
  Theorem 1);
* for every `ε > 0` a feasible program minimizes the objective, and these minimizers vanish
  after a common time.

Then some family of minimizers `Ū ε` satisfies `∫₀ᵗ (Ū ε).rate v / ε → 1` as `ε → 0⁺` at every
`t ≥ 0` with `∫₀ᵗ χ > 0`: in the limit the vulnerable group is vaccinated as fast as vaccine
becomes available.

Source: M. J. Penn and C. A. Donnelly, *Asymptotic analysis of optimal vaccination policies*,
Bulletin of Mathematical Biology 85 (2023), article 15, doi:10.1007/s11538-022-01114-3,
Theorem 2, equations (38)–(43), Appendix B, equations (B168)–(B237), and Appendix D,
Theorem 18, equations (D379)–(D380). -/
theorem_wanted exists_optimal_smallGroup_coverage_tendsto [DecidableEq ι] (m : Model ι)
    (hm : m.Rates) (v : ι) (hinit : ∀ g ≠ v, m.initialS g + m.initialI g = m.size g)
    (p κ : ι → ℝ) (hp : ∀ g, 0 ≤ p g) (hκ : ∀ g, κ g ∈ Icc (0 : ℝ) 1) (A B : ℝ → ℝ)
    (hA : ∀ t ≥ 0, IntervalIntegrable A volume 0 t) (hχ : ∃ χ, Effort A B χ)
    (hcontact : ∃ j ≠ v, m.betaVU v j < m.betaUU v j)
    (hforce : 0 < ∑ j ∈ Finset.univ.erase v, (m.betaUU v j - m.betaVU v j) * m.initialI j)
    (hinf : ∀ ε > 0, ∀ Q : Program ι, Feasible (m.smallGroup v 1 ε) A B Q →
      ∀ g, ∃ t ≥ 0, 0 < (Q.path t g).i)
    (hinf₀ : ∀ Q : Program ι, Feasible (m.smallGroup v 1 0) A B Q →
      ∀ g, (∃ t ≥ 0, 0 < (Q.path t g).i) ↔ g ≠ v)
    (hopt : ∃ T, ∃ U : ℝ → Program ι, ∀ ε > 0,
      Optimal (m.smallGroup v 1 ε) A B (fun Q => objective v ε p κ Q.finalSize) (U ε) ∧
        ∀ g t, T < t → (U ε).rate g t = 0) :
    ∃ U : ℝ → Program ι,
      (∀ ε > 0, Optimal (m.smallGroup v 1 ε) A B (fun Q => objective v ε p κ Q.finalSize) (U ε)) ∧
      ∀ t ≥ 0, 0 < doses (availableRate A B) t →
        Tendsto (fun ε => doses ((U ε).rate v) t / ε) (𝓝[>] 0) (𝓝 1)

end WantedExt.Biology.Epidemiology.VaccinationEffortWanted
