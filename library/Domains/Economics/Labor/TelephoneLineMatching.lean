/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Telephone-line matching process

Stevens models how unemployed workers and firms with vacancies meet by a "telephone line" queueing
process. There are `u` unemployed workers and `v` vacancies. Each worker sends applications at
Poisson rate `α`, each to a vacancy chosen at random, so applications arrive at each vacancy at
rate `α u / v`. At each instant a vacancy is either waiting for an application or processing one;
processing ends at Poisson rate `γ`, after which the vacancy waits again. An application that
reaches a waiting vacancy makes contact and starts its processing, while one that reaches a
processing vacancy fails. A contact becomes a match with probability `p`.

With `v₀` vacancies waiting, applications reach waiting vacancies at rate `α u v₀ / v`, the
contact rate, which is also the rate at which vacancies start processing; processing vacancies
finish at rate `γ (v - v₀)`. A steady state is a number `v₀ ∈ [0, v]` of waiting vacancies at
which these two flows balance, and the matching rate is `p α u v₀ / v`.

## Main definitions

* `Process`: the parameters `u, v, α, γ > 0` and `p ∈ (0, 1]` of a telephone-line matching
  process.
* `Process.arrivalRate`: the rate `α u / v` at which applications arrive at each vacancy.
* `Process.IsSteadyState`: `v₀ ∈ [0, v]` with `γ (v - v₀) = (α u / v) v₀`.
* `Process.contactRate`: the contact rate `α u v₀ / v`.
* `Process.matchingRate`: the matching rate `p α u v₀ / v`.

## Implementation notes

The definitions record only the rates and the flow balance of the process; the Poisson arrivals,
the random choice of vacancies and the busy lines are its reading, not part of the definitions.
The rates take any real `v₀`, and `IsSteadyState` adds the bounds `0 ≤ v₀ ≤ v`.

The version read is Stevens's 2002 discussion paper, whose numbering the `Source:` paragraphs
use. Its Section 3 defines the process, the arrival rate `α u / v`, the rate `α u v₀ / v` at which
applications reach the `v₀ ∈ [0, v]` open vacancies, and the steady state where that rate equals the
outflow `γ (v - v₀)` from processing. There the matching function is the rate of contacts
(footnote 3), and a contact becomes a match when the net surplus from the match is positive
(Section 2), that is when its productivity is at least the reservation value `y*` (equation (9)),
which happens with probability `Pr[y ≥ y*]` (equation (11)). Here that probability is a parameter
`p ∈ (0, 1]`. So the paper's matching rate `m = α u γ v / (α u + γ v)` (equation (18)) is its
meeting rate, which is `contactRate` at the steady state, while `matchingRate` multiplies the
contact rate by `p`.

## References

* M. Stevens, *New microfoundations for the aggregate matching function*, International Economic
  Review 48(3) (2007), 847–868.
* M. Stevens, *New microfoundations for the aggregate matching function, with empirical and
  theoretical implications*, University of Oxford, Department of Economics Discussion Paper
  Series, Number 95, March 2002, the version read: Section 2 (p. 7 and footnote 3; equations (9)
  and (11), p. 8) and Section 3 (pp. 9–10).
-/

namespace Domains.Economics.Labor.TelephoneLineMatching

/-- **Telephone-line matching process.** A telephone-line matching process is a tuple
`(u, v, α, γ, p)` of real numbers with `u > 0`, `v > 0`, `α > 0`, `γ > 0` and `0 < p ≤ 1`.

Source: introduced here, for the telephone-line matching technology of M. Stevens, "New
microfoundations for the aggregate matching function", International Economic Review 48(3) (2007),
847–868, numbering of University of Oxford Department of Economics Discussion Paper 95 (2002) (the
version read): Section 3 (p. 9), which is stated there for `u` unemployed workers sending
applications at Poisson rate `α` to `v` vacancies that process them at Poisson rate `γ`, with a
contact becoming a match when the net surplus from the match is positive (Section 2, p. 7), that is
when its productivity is at least the reservation value `y*` (equation (9), p. 8). -/
structure Process where
  /-- The number `u` of unemployed workers. -/
  u : ℝ
  /-- The number `v` of vacancies. -/
  v : ℝ
  /-- The application rate `α`. -/
  α : ℝ
  /-- The processing rate `γ`. -/
  γ : ℝ
  /-- The match probability `p`. -/
  p : ℝ
  u_pos : 0 < u
  v_pos : 0 < v
  α_pos : 0 < α
  γ_pos : 0 < γ
  p_pos : 0 < p
  p_le_one : p ≤ 1

namespace Process

variable (P : Process)

/-- **Arrival rate of applications at a vacancy.** For a telephone-line matching process
`P = (u, v, α, γ, p)`, the arrival rate of applications at a vacancy is `α u / v`.

Source: M. Stevens, "New microfoundations for the aggregate matching function", International
Economic Review 48(3) (2007), 847–868, numbering of University of Oxford Department of Economics
Discussion Paper 95 (2002) (the version read): Section 3 (p. 9). -/
noncomputable def arrivalRate : ℝ :=
  P.α * P.u / P.v

/-- **Steady state of a telephone-line matching process.** For a telephone-line matching process
`P = (u, v, α, γ, p)`, a real number `v₀` is a steady state when `0 ≤ v₀ ≤ v` and
`γ (v - v₀) = (α u / v) v₀`.

Source: M. Stevens, "New microfoundations for the aggregate matching function", International
Economic Review 48(3) (2007), 847–868, numbering of University of Oxford Department of Economics
Discussion Paper 95 (2002) (the version read): Section 3 (pp. 9–10). -/
def IsSteadyState (v₀ : ℝ) : Prop :=
  0 ≤ v₀ ∧ v₀ ≤ P.v ∧ P.γ * (P.v - v₀) = P.arrivalRate * v₀

/-- **Contact rate of a telephone-line matching process.** For a telephone-line matching process
`P = (u, v, α, γ, p)` and a real number `v₀`, the contact rate is `α u v₀ / v`.

Source: introduced here, for the rate `α u v₀ / v` at which applications reach open vacancies of
M. Stevens, "New microfoundations for the aggregate matching function", International Economic
Review 48(3) (2007), 847–868, numbering of University of Oxford Department of Economics Discussion
Paper 95 (2002) (the version read): Section 3 (p. 10), which is stated there for the number
`v₀ ∈ [0, v]` of open vacancies; there the matching function is the contact rate (footnote 3,
p. 7). -/
noncomputable def contactRate (v₀ : ℝ) : ℝ :=
  P.α * P.u * v₀ / P.v

/-- **Matching rate of a telephone-line matching process.** For a telephone-line matching process
`P = (u, v, α, γ, p)` and a real number `v₀`, the matching rate is `p α u v₀ / v`.

Source: introduced here, for `p` times the rate `α u v₀ / v` at which applications reach open
vacancies of M. Stevens, "New microfoundations for the aggregate matching function", International
Economic Review 48(3) (2007), 847–868, numbering of University of Oxford Department of Economics
Discussion Paper 95 (2002) (the version read): Section 3 (p. 10), which is stated there for the
number `v₀ ∈ [0, v]` of open vacancies; there a contact becomes a match when the net surplus from
the match is positive (Section 2, p. 7), that is when its productivity is at least the reservation
value `y*` (equation (9), p. 8), which happens with probability `Pr[y ≥ y*]` (equation (11),
p. 8). -/
noncomputable def matchingRate (v₀ : ℝ) : ℝ :=
  P.p * (P.α * P.u * v₀ / P.v)

end Process

end Domains.Economics.Labor.TelephoneLineMatching
