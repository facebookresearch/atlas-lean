/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.PulseVaccinationDelaySIR

/-!
# Persistence and permanence in an SIR model with pulse vaccination and distributed delay

The SIR model with pulse vaccination and distributed time delay of Gao, Teng, Nieto and Torres
(2007), its infection-free periodic solution, the numbers `R*` and `R_* = (1 - θ) e^{-μh} R*`, the
eradication result for `R* < 1` (Theorem 1) and the thresholds of Corollaries 1–5 are in
`Domains.Biology.Epidemiology.PulseVaccinationDelaySIR`. The statements below are Theorems 2 and 3
for `R_* > 1`, for solutions with values in `[0, 1] × [0, 1]` on `[-h, ∞)`, the region in which
the source studies the model:

* `exists_eventually_le_infected` (Theorem 2): there is `q > 0` such that every such solution with
  `I(0) > 0` satisfies `I(t) ≥ q` for all large `t`.
* `exists_eventually_le_susceptible_infected` (Theorem 3): if moreover `μ > R₀`, there is `c > 0`
  such that every such solution with `I(0) > 0` eventually stays in `[c, 1] × [c, 1]`.

The lower bound for the susceptibles in Theorem 3 is
`Domains.Biology.Epidemiology.PulseVaccinationDelaySIR.Params.eventually_fixedPoint_sub_le`.

## References

* S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse
  vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007 (2007),
  64870, Section 3, Theorems 2 and 3 (Eq. (25)), Definitions 2 and 3 (Eq. (14)) and Eq. (13),
  doi:10.1155/2007/64870.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PulseVaccinationDelaySIRWanted

open Filter Set
open Domains.Biology.Epidemiology.PulseVaccinationDelaySIR

/-- **Theorem 2 (persistence of the infection).** For admissible parameters (`μ, R₀, h, τ > 0`,
`0 < θ < 1`, `f` a delay kernel on `[0, h]`) with `R_* = (1 - θ) e^{-μh} R* > 1`, there is `q > 0`
such that every solution with `0 ≤ S, I ≤ 1` on `[-h, ∞)` and `I(0) > 0` satisfies `I(t) ≥ q` for
all large `t`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Theorem 2 (Eq. (25)). -/
theorem_wanted exists_eventually_le_infected (p : Params) (hp : p.Admissible)
    (hR : 1 < p.persistenceNumber) :
    ∃ q > 0, ∀ S I : ℝ → ℝ, p.IsSolution S I → (∀ t, -p.h ≤ t → S t ∈ Icc 0 1) →
      (∀ t, -p.h ≤ t → I t ∈ Icc 0 1) → 0 < I 0 → ∀ᶠ t in atTop, q ≤ I t

/-- **Theorem 3 (permanence).** For admissible parameters (`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a
delay kernel on `[0, h]`), if `R_* > 1` and `μ > R₀`, there is `c > 0` such that every solution with
`0 ≤ S, I ≤ 1` on `[-h, ∞)` and `I(0) > 0` eventually satisfies `S(t) ≥ c` and `I(t) ≥ c`, that is,
it eventually stays in `[c, 1] × [c, 1]`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Theorem 3 and Definition 3. -/
theorem_wanted exists_eventually_le_susceptible_infected (p : Params) (hp : p.Admissible)
    (hR : 1 < p.persistenceNumber) (hμ : p.R₀ < p.μ) :
    ∃ c > 0, ∀ S I : ℝ → ℝ, p.IsSolution S I → (∀ t, -p.h ≤ t → S t ∈ Icc 0 1) →
      (∀ t, -p.h ≤ t → I t ∈ Icc 0 1) → 0 < I 0 → ∀ᶠ t in atTop, c ≤ S t ∧ c ≤ I t

end WantedExt.Biology.Epidemiology.PulseVaccinationDelaySIRWanted
