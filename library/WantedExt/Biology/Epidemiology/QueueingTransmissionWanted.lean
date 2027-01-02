/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Function

@[expose] public section

/-!
# The queueing-theoretic reproduction number of a service facility

Kang, Doroudi, Delasay and Wickeham study transmission in a service facility
whose customers arrive in a Poisson process and are served by an ergodic
queueing system in steady state. One arriving customer is infectious (the IC)
and the others are susceptible; infection status influences neither arrivals
nor services nor scheduling. By PASTA the IC finds the system in state `s`
with probability `π s`, with `n s` other customers present, and its
*sojourn-time overlap* with customer `i` present at its arrival is
`Wᵢ⁽ˢ⁾ = min (dᵢ, d) - a`, where `a` and `d` are the IC's arrival and
departure times. A customer is infected exactly when its overlap reaches its
*transmission threshold*, and the thresholds are i.i.d. and independent of
everything else.

Proposition 1 computes the expected number of customers the IC infects as
`2 ∑ s, π s ∑ i, P(Wᵢ⁽ˢ⁾ ≥ θ)`: the customers present at the IC's arrival
contribute the inner sum, and in steady state those arriving during its
sojourn contribute as much again, which is the factor `2`. Corollary 1
rewrites it through Laplace transforms when the thresholds are exponential,
and Propositions 2 and 3 evaluate it in M/M/1/FCFS and M/M/c/FCFS.

`ServiceFacility` is the model: customers indexed by `ℤ` in order of arrival
with the infectious customer as customer `0` arriving at time `0`, their
departure times, i.i.d. nonnegative thresholds independent of those times,
and point-shift invariance — re-centring the indices and the clock at any
customer leaves the law of the times unchanged, which is the Palm picture of
a stationary queue and is what makes the model satisfiable (a translation
invariant law of a single labelled arrival time would be a
translation-invariant probability measure on the line, of which there is
none).
`expected_infectedCount_eq` is Proposition 1 over that model, with the
infectious customer's own infections on the left and twice the contribution
of the customers present at its arrival on the right; the factor `2` is
content, not hypothesis, and follows by the mass transport of Appendix A.

The page's displayed formula is `facilityR0`, over the state law `π`, the
occupancies `n` and the infection probabilities `p`; Corollary 1 and the two
closed forms are stated in that form, with `mm1OverlapLaplace`,
`mmcOverlapLaplace`, `mmcStationary` and `erlangC` the quantities the source
gives.

Sources: Kang Kang, Sherwin Doroudi, Mohammad Delasay and Alexander Wickeham,
"A queueing-theoretic framework for evaluating transmission risks in service
facilities during a pandemic", Production and Operations Management 32(5)
(2023), 1453-1470, https://doi.org/10.1111/poms.13675; read in the numbering of arXiv:2103.13441v1: Section 3 (model), Section 4 (Proposition 1,
Corollary 1, Propositions 2 and 3, with Appendix A for the factor `2` and
Appendix B for the M/M/c transforms),
https://doi.org/10.48550/arXiv.2103.13441.
-/

namespace WantedExt.Biology.Epidemiology.QueueingTransmissionWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A service facility in steady state with one infectious customer, as on the
page, in the Palm picture of a stationary queue: customers are indexed by
`ℤ` in order of arrival, the infectious customer is customer `0` and arrives
at time `0`, the thresholds are i.i.d. and independent of the arrival and
departure times, and the law of those times is invariant under re-centring at
any customer. -/
structure ServiceFacility (P : Measure Ω) where
  /-- Arrival time of customer `k`, the customers being indexed by `ℤ` in
  order of arrival with the infectious customer as customer `0`. -/
  arrival : ℤ → Ω → ℝ
  /-- Departure time of customer `k`. -/
  departure : ℤ → Ω → ℝ
  /-- Transmission threshold of customer `k`. -/
  threshold : ℤ → Ω → ℝ
  arrival_measurable : ∀ k, Measurable (arrival k)
  departure_measurable : ∀ k, Measurable (departure k)
  threshold_measurable : ∀ k, Measurable (threshold k)
  /-- The infectious customer arrives at time `0`. -/
  arrival_zero : ∀ ω, arrival 0 ω = 0
  /-- The customers are indexed in order of arrival. -/
  arrival_mono : ∀ ω, Monotone fun k => arrival k ω
  /-- A customer leaves strictly after it arrives, as in the source's
  queues; with zero-length visits allowed, a customer present at the arrival
  of a zero-sojourn infectious customer would still count towards
  `presentInfectionMass` through a threshold at `0`. -/
  arrival_lt_departure : ∀ k ω, arrival k ω < departure k ω
  /-- Thresholds are nonnegative. -/
  threshold_nonneg : ∀ k ω, 0 ≤ threshold k ω
  /-- Only finitely many customers are in the system while the infectious
  customer stays. -/
  finite_overlap : ∀ ω,
    {k | arrival k ω < departure 0 ω ∧ 0 < departure k ω}.Finite
  /-- The law of a transmission threshold. -/
  thresholdLaw : Measure ℝ
  /-- The thresholds are identically distributed. -/
  threshold_law : ∀ k, P.map (threshold k) = thresholdLaw
  /-- The thresholds are independent. -/
  threshold_iIndep : iIndepFun threshold P
  /-- The thresholds are independent of the times of the queue, which is the
  page's assumption that infection status does not influence the queue. -/
  threshold_indep : ∀ k,
    IndepFun (threshold k)
      (fun ω => (fun j => arrival j ω, fun j => departure j ω)) P
  /-- Steady state, as the Palm picture of a stationary queue: re-centring the
  indices and the clock at any customer `j` leaves the law of the arrival and
  departure times unchanged. -/
  pointShiftInvariant : ∀ j : ℤ,
    P.map (fun ω => (fun k => arrival (k + j) ω - arrival j ω,
        fun k => departure (k + j) ω - arrival j ω)) =
      P.map (fun ω => (fun k => arrival k ω, fun k => departure k ω))

namespace ServiceFacility

variable {P : Measure Ω} (F : ServiceFacility P)

/-- The sojourn-time overlap of the infectious customer with customer `k`:
the length of the time both are in the system. -/
noncomputable def overlap (k : ℤ) (ω : Ω) : ℝ :=
  max 0 (min (F.departure k ω) (F.departure 0 ω) - max (F.arrival k ω) 0)

/-- The customers present when the infectious customer arrives: those with a
negative index still in the system. -/
noncomputable def presentSet (ω : Ω) : Set ℤ :=
  {k | k < 0 ∧ 0 < F.departure k ω}

/-- The customers the infectious customer infects: those whose overlap with it
is positive and reaches their threshold. -/
noncomputable def infectedSet (ω : Ω) : Set ℤ :=
  {k | k ≠ 0 ∧ 0 < F.overlap k ω ∧ F.threshold k ω ≤ F.overlap k ω}

/-- The number of customers the infectious customer infects. -/
noncomputable def infectedCount (ω : Ω) : ℝ≥0∞ :=
  (F.infectedSet ω).encard

/-- The expected number of infections among the customers present at the
infectious customer's arrival, written through the threshold law: each such
customer is infected with probability `P(θ ≤ Wᵢ)`. -/
noncomputable def presentInfectionMass (ω : Ω) : ℝ≥0∞ :=
  ∑' k : F.presentSet ω, F.thresholdLaw (Set.Iic (F.overlap k ω))

end ServiceFacility

/-- The page's displayed reproduction number
`R₀ = 2 ∑ s, π s ∑ i, p s i`, over the state law `π` seen by the infectious
customer, the number `n s` of other customers present in state `s` and the
infection probabilities `p s i = P(Wᵢ⁽ˢ⁾ ≥ θ)`. -/
noncomputable def facilityR0 {S : Type*} (π : S → ℝ) (n : S → ℕ)
    (p : (s : S) → Fin (n s) → ℝ) : ℝ :=
  2 * ∑' s : S, π s * ∑ i : Fin (n s), p s i

/-- **The reproduction number of a service facility** (Kang, Doroudi, Delasay
and Wickeham, Proposition 1). In steady state the expected number of customers
infected by one infectious customer is twice the expected number of infections
among the customers present at its arrival — the page's
`2 ∑ s, π s ∑ i, P(Wᵢ⁽ˢ⁾ ≥ θ)`, conditioning on the state the infectious
customer sees — for any threshold distribution.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 32(5) (2023), 1453-1470, Proposition 1 with Appendix A
(Section 4 of arXiv:2103.13441v1). -/
theorem_wanted expected_infectedCount_eq {P : Measure Ω}
    [IsProbabilityMeasure P] (F : ServiceFacility P) :
    ∫⁻ ω, F.infectedCount ω ∂P = 2 * ∫⁻ ω, F.presentInfectionMass ω ∂P

/-- **Exponential thresholds, pointwise** (Kang, Doroudi, Delasay and
Wickeham, Corollary 1). For an exponential threshold of rate `α` independent
of a nonnegative overlap `W`, the infection probability is `1 - E[e^(-α W)]`,
one minus the Laplace transform of the overlap at `α`.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 32(5) (2023), 1453-1470, Corollary 1 (Section 4 of
arXiv:2103.13441v1). -/
theorem_wanted prob_le_overlap_of_exponential {P : Measure Ω}
    [IsProbabilityMeasure P] (α : ℝ) (hα : 0 < α) (W θ : Ω → ℝ)
    (hW : ∀ ω, 0 ≤ W ω) (hWm : Measurable W) (hθ : P.map θ = expMeasure α)
    (hindep : IndepFun W θ P) :
    P.real {ω | θ ω ≤ W ω} = 1 - ∫ ω, Real.exp (-(α * W ω)) ∂P

/- The second half of Corollary 1, that the reproduction number is
`2 (E[N] - ∑ s, π s ∑ i, W̃ᵢ⁽ˢ⁾(α))` once the infection probabilities are
`1 - W̃ᵢ⁽ˢ⁾(α)`, is the rearrangement `∑ (1 - W̃) = E[N] - ∑ W̃` of two
convergent series, and is not stated as a separate result. -/

/-- The Laplace transform `1 / (1 + η)^i` at `α` of the `Erlang(i, μ)` overlap
of M/M/1/FCFS, with `η = α / μ` the normalized transmission rate. -/
noncomputable def mm1OverlapLaplace (η : ℝ) (i : ℕ) : ℝ := ((1 + η) ^ i)⁻¹

/-- The reproduction number of M/M/1/FCFS in closed form,
`2 (ρ / (1 - ρ)) (η / (η + 1 - ρ))`. -/
noncomputable def mm1R0 (ρ η : ℝ) : ℝ := 2 * (ρ / (1 - ρ)) * (η / (η + 1 - ρ))

/-- **M/M/1/FCFS** (Kang, Doroudi, Delasay and Wickeham, Proposition 2). With
`π s = (1 - ρ) ρ^s` and the Laplace transforms `1 / (1 + η)^i` that the source
computes for M/M/1/FCFS with load `ρ = λ / μ < 1`, exponential thresholds of
rate `α` and normalized transmission rate `η = α / μ`, the series of the
reproduction number sums to `2 (ρ / (1 - ρ)) (η / (η + 1 - ρ))`. That `π` is
the stationary law of the queue and that the overlaps are `Erlang(i, μ)` is
the source's queueing input and is not stated here.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 32(5) (2023), 1453-1470, Proposition 2 (Section 4 of
arXiv:2103.13441v1). -/
theorem_wanted facilityR0_mm1 (ρ η : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) :
    facilityR0 (fun s : ℕ => (1 - ρ) * ρ ^ s) (fun s => s)
        (fun _ i => 1 - mm1OverlapLaplace η (i + 1)) = mm1R0 ρ η

/-- **Shape of the M/M/1 reproduction number** (Kang, Doroudi, Delasay and
Wickeham, Proposition 2). In the arrival rate it is convex and increasing, in
the service rate convex and decreasing, and in the transmission rate concave
and increasing. The source's further claim that the infection rate `λ R₀` has
the same shape in the service and transmission rates is not stated here; it
follows from the statement below, `λ` being a positive constant there.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 32(5) (2023), 1453-1470, Proposition 2 (Section 4 of
arXiv:2103.13441v1). -/
theorem_wanted mm1R0_shape (μ α lam : ℝ) (hμ : 0 < μ) (hα : 0 < α)
    (hlam : 0 < lam) (hlam' : lam < μ) :
    (MonotoneOn (fun l => mm1R0 (l / μ) (α / μ)) (Set.Ioo 0 μ) ∧
        ConvexOn ℝ (Set.Ioo 0 μ) fun l => mm1R0 (l / μ) (α / μ)) ∧
      (MonotoneOn (fun l => l * mm1R0 (l / μ) (α / μ)) (Set.Ioo 0 μ) ∧
        ConvexOn ℝ (Set.Ioo 0 μ) fun l => l * mm1R0 (l / μ) (α / μ)) ∧
      (AntitoneOn (fun m => mm1R0 (lam / m) (α / m)) (Set.Ioi lam) ∧
        ConvexOn ℝ (Set.Ioi lam) fun m => mm1R0 (lam / m) (α / m)) ∧
      (MonotoneOn (fun a => mm1R0 (lam / μ) (a / μ)) (Set.Ioi 0) ∧
        ConcaveOn ℝ (Set.Ioi 0) fun a => mm1R0 (lam / μ) (a / μ))

/-- The Erlang-C probability `C(c, ρ)` of M/M/c with `c` servers and load `ρ`:
`((cρ)^c / ((1-ρ) c!)) / (∑_{s<c} (cρ)^s / s! + (cρ)^c / ((1-ρ) c!))`. -/
noncomputable def erlangC (c : ℕ) (ρ : ℝ) : ℝ :=
  ((c * ρ) ^ c / ((1 - ρ) * (Nat.factorial c : ℝ))) /
    ((∑ s ∈ Finset.range c, (c * ρ) ^ s / (Nat.factorial s : ℝ)) +
      (c * ρ) ^ c / ((1 - ρ) * (Nat.factorial c : ℝ)))

/-- The source's formula for the stationary law of the number in system of
M/M/c with load `ρ`: `C(c, ρ) c! (1 - ρ) / (s! (cρ)^(c-s))` for `s ≤ c` and
`C(c, ρ) (1 - ρ) ρ^(s-c)` for `s > c`. -/
noncomputable def mmcStationary (c : ℕ) (ρ : ℝ) (s : ℕ) : ℝ :=
  if s ≤ c then erlangC c ρ * ((Nat.factorial c : ℝ) * (1 - ρ)) /
      ((Nat.factorial s : ℝ) * (c * ρ) ^ (c - s))
  else erlangC c ρ * (1 - ρ) * ρ ^ (s - c)

/-- The Laplace transform of the overlap of the infectious customer with the
`i`-th of the `s` customers present, in M/M/c/FCFS with normalized
transmission rate `η`, as the source computes it: `2 / (η + 2)` while the
system is below capacity, and two further branches once it is at or above it.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 32(5) (2023), 1453-1470, Proposition 3 with Appendix B
(Section 4 of arXiv:2103.13441v1). -/
noncomputable def mmcOverlapLaplace (c : ℕ) (η : ℝ) (s i : ℕ) : ℝ :=
  if s < c then 2 / (η + 2)
  else if i ≤ c then
    (η * ((c - 1 : ℝ) / (η + c)) ^ (s - c + 1) + η + 2) / (η ^ 2 + 3 * η + 2)
  else
    ((c / (η + c) : ℝ) ^ (i - c) *
        (η * ((c - 1 : ℝ) / (η + c)) ^ (s - i + 1) + η + 2)) /
      (η ^ 2 + 3 * η + 2)

/-- **M/M/c/FCFS** (Kang, Doroudi, Delasay and Wickeham, Proposition 3). With
the stationary law `mmcStationary` and the overlap transforms
`mmcOverlapLaplace` that the source computes for M/M/c/FCFS with `c` servers,
load `ρ = λ / (c μ) < 1`, exponential thresholds and normalized transmission
rate `η = α / μ`, the series of the reproduction number sums to
`2 (ρ/(1-ρ) C(c,ρ) + cρ - (1/(η+2)) (C(c,ρ) (2cρ - cη)/(η + c - cρ) + 2cρ))`.
That these formulas are the stationary law and the overlap transforms of the
queue is the source's queueing input, and is not stated here.

Source: K. Kang, S. Doroudi, M. Delasay and A. Wickeham, "A queueing-theoretic
framework for evaluating transmission risks in service facilities during a
pandemic", Prod. Oper. Manag. 32(5) (2023), 1453-1470, Proposition 3 (Section 4 of
arXiv:2103.13441v1). -/
theorem_wanted facilityR0_mmc (c : ℕ) (hc : 0 < c) (ρ η : ℝ) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hη : 0 < η) :
    facilityR0 (mmcStationary c ρ) (fun s => s)
        (fun s i => 1 - mmcOverlapLaplace c η s (i + 1)) =
      2 * ((ρ / (1 - ρ)) * erlangC c ρ + c * ρ -
        (1 / (η + 2)) *
          (erlangC c ρ * ((2 * c * ρ - c * η) / (η + c - c * ρ)) + 2 * c * ρ))

end WantedExt.Biology.Epidemiology.QueueingTransmissionWanted
