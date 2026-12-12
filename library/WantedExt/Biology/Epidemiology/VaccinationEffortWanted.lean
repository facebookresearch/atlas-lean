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
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.VaccinationEffortWanted

open Domains.Biology.Epidemiology.VaccinationEffort MeasureTheory Set
open Domains.Biology.Epidemiology.VaccinationPriority (doses)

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

end WantedExt.Biology.Epidemiology.VaccinationEffortWanted
