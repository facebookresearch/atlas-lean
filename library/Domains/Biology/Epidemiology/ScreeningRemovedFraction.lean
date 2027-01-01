/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Fraction of infectiousness removed by periodic screening

The daily screening model of D. B. Larremore, B. Wilder, E. Lester, S. Shehata, J. M. Burke,
J. A. Hay, M. Tambe, M. J. Mina and R. Parker, *Test sensitivity is secondary to frequency and
turnaround time for COVID-19 screening*, Science Advances 7 (2021), eabd5393
(doi:10.1126/sciadv.abd5393), Materials and Methods, the section on testing, isolation and
sample-to-answer turnaround times.

## Model

Days are integers `t : ℤ`. One infected person has daily infectiousness `F t` and daily viral
load `V t`. A screening programme tests the person every `D` days, on the days `t ≡ φ (mod D)`,
and a test on day `t` is positive if and only if `L < V t`, where `L` is the limit of detection.
A positive test on day `t` leads to isolation on day `t + T`, where `T` is the sample-to-answer
turnaround time, and a symptomatic person also self-isolates on day `tₛ` (`tₛ = ⊤` for a person
who never does). Days that may be infinite are elements of `WithTop ℤ`, with `⊤` for `+∞`.

The first positive test is on day `τ_φ = min {t | L < V t, t ≡ φ (mod D)}`, with `min ∅ = ⊤`;
isolation starts on day `t_iso = min (τ_φ + T) tₛ`, and the fraction of infectiousness removed is
`r = (∑_{t ≥ t_iso} F t) / ∑_t F t`.

## Main definitions

* `firstPositiveTest V L D φ`: the day `τ_φ` of the first positive scheduled test.
* `isolationDay V L D φ T tₛ`: the isolation day `t_iso`.
* `removedFraction F V L D φ T tₛ`: the fraction `r` of infectiousness removed by isolation.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.ScreeningRemovedFraction

/-- **First positive scheduled test.** For a person with daily viral loads `V`, tested on the
days `t ≡ φ (mod D)` by a test that is positive on day `t` if and only if `L < V t`,
`firstPositiveTest V L D φ` is `τ_φ = min {t : ℤ | L < V t ∧ t ≡ φ (mod D)}`, taken in
`WithTop ℤ`: it is the least such day when the set is nonempty and bounded below, and `⊤`
(`+∞`) when the set is empty. A set unbounded below has no least element, and its value is then
`⊤` as well (the infimum convention of `WithTop`).

D. B. Larremore et al., Science Advances 7 (2021), eabd5393, Materials and Methods, the section
on testing, isolation and sample-to-answer turnaround times. -/
noncomputable def firstPositiveTest (V : ℤ → ℝ) (L : ℝ) (D φ : ℕ) : WithTop ℤ :=
  sInf ((↑) '' {t : ℤ | L < V t ∧ t ≡ (φ : ℤ) [ZMOD (D : ℤ)]})

/-- **Isolation day.** With turnaround time `T` days from a positive test to isolation and
self-isolation on day `tₛ` (`⊤` if it never happens), the person isolates on day
`t_iso = min (τ_φ + T) tₛ` in `WithTop ℤ`, where `τ_φ = firstPositiveTest V L D φ`; it is `⊤`
when neither a positive test nor self-isolation occurs.

D. B. Larremore et al., Science Advances 7 (2021), eabd5393, Materials and Methods, the section
on testing, isolation and sample-to-answer turnaround times. -/
noncomputable def isolationDay (V : ℤ → ℝ) (L : ℝ) (D φ T : ℕ) (tₛ : WithTop ℤ) : WithTop ℤ :=
  min (firstPositiveTest V L D φ + ((T : ℤ) : WithTop ℤ)) tₛ

/-- **Fraction of infectiousness removed.** With daily infectiousness `F`,
`removedFraction F V L D φ T tₛ` is `r = (∑_{t ≥ t_iso} F t) / ∑_t F t`, where
`t_iso = isolationDay V L D φ T tₛ` and the sums are the sums `∑'` over `ℤ`; the numerator is `0`
when `t_iso = ⊤`. The sum of a function that is not summable is `0` in Lean, so the value is `0`
when the total infectiousness `∑_t F t` is not a finite sum (and when it is `0`).

D. B. Larremore et al., Science Advances 7 (2021), eabd5393, Materials and Methods, the section
on testing, isolation and sample-to-answer turnaround times. -/
noncomputable def removedFraction (F V : ℤ → ℝ) (L : ℝ) (D φ T : ℕ) (tₛ : WithTop ℤ) : ℝ :=
  (∑' t : ℤ, if isolationDay V L D φ T tₛ ≤ (t : WithTop ℤ) then F t else 0) / ∑' t : ℤ, F t

end Domains.Biology.Epidemiology.ScreeningRemovedFraction
