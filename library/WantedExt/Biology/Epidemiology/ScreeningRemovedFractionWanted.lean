/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ScreeningRemovedFraction

/-!
# The removed fraction under periodic screening is nonincreasing in turnaround

Target statement for the daily screening model of
`Domains.Biology.Epidemiology.ScreeningRemovedFraction`: for a fixed testing schedule, limit of
detection and self-isolation day, a longer sample-to-answer turnaround time removes no larger
fraction of one infected person's infectiousness.
-/

@[expose] public section

open Domains.Biology.Epidemiology.ScreeningRemovedFraction

namespace WantedExt.Biology.Epidemiology.ScreeningRemovedFractionWanted

/-- **The removed fraction is nonincreasing in turnaround.** Let one infected person have
nonnegative daily infectiousness `F t`, `t : ℤ`, not identically zero, and daily viral loads `V t`.
Test the person every `D ≥ 1` days, on the days `t ≡ φ (mod D)` with phase `φ < D`, by a test that
is positive on day `t` if and only if `L < V t`; a positive test leads to isolation `T` days later,
and the person self-isolates on day `tₛ` (`⊤` if never). Then, for fixed `φ`, `D`, `L` and `tₛ`,
the fraction `removedFraction F V L D φ T tₛ = (∑_{t ≥ t_iso} F t) / ∑_t F t` of infectiousness
removed, with `t_iso = min (τ_φ + T) tₛ`, is antitone in the turnaround time `T : ℕ`.

The sums are `∑'` over `ℤ`, so the fraction is `0` when `∑_t F t` is not a finite sum, a case the
statement covers too. The hypotheses `D ≥ 1`, `φ < D` and that `F` is not identically zero are the
setting of the source and are not needed for the conclusion, so their names start with `_`; the
phase being uniform on `{0, …, D - 1}` plays no role for a fixed `φ`.

D. B. Larremore et al., *Test sensitivity is secondary to frequency and turnaround time for
COVID-19 screening*, Science Advances 7 (2021), eabd5393, Materials and Methods, the section on
testing, isolation and sample-to-answer turnaround times, and Results, the section on the impact
of delayed test results (Fig. 4). -/
theorem_wanted removedFraction_antitone_turnaround {F V : ℤ → ℝ} (hF : ∀ t, 0 ≤ F t)
    (_hF₀ : ∃ t, F t ≠ 0) {D φ : ℕ} (_hD : 1 ≤ D) (_hφ : φ < D) (L : ℝ) (tₛ : WithTop ℤ) :
    Antitone fun T : ℕ ↦ removedFraction F V L D φ T tₛ

end WantedExt.Biology.Epidemiology.ScreeningRemovedFractionWanted
