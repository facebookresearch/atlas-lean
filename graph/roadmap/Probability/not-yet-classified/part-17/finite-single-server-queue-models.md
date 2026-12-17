# Finite single-server queue occupancy from two prescribed Poisson clocks

For `finiteSource = false`, `M = K` is total capacity, including the customer in service.
Independent rate-`λ` Poisson arrival attempts are accepted precisely when the state just
before the attempt is below `K`; rejected attempts are lost without retry. The independent
rate-`μ` service clock runs on busy time. Thus the upward rate is `λ` below capacity and zero
at capacity, and the downward rate is `μ` when nonempty and zero when empty.

For `finiteSource = true`, `M = N` is the number of machines. The state counts down machines,
including the machine being repaired. The failure clock runs on accumulated working-machine
time, giving upward rate `(N - n)λ`; one repairer gives downward rate `μ` above zero. The
source's working-machine index is `i = N - n`: failure decreases `i` at rate `iλ`, and repair
increases `i` at rate `μ`. Only neighboring states have nonzero off-diagonal rates, and each
diagonal is minus the total exit rate.

The returned subtype includes the rate-matrix condition, joint measurability, almost-sure
càdlàg paths, the CTMC transition law against every event in the full natural past, the
specified initial state, and the clock balance equation. The transition matrix is
`exp (t Q)`. Positive rates and almost-sure càdlàg Poisson clocks specify the usual
exponential-clock models; any initial state is allowed.

## Proof

The two given Poisson processes determine their own interarrival times. Multiplying each stream of gaps by its rate gives two independent streams of unit exponential clocks. Measurable versions can be chosen together: on nondecreasing paths the level hitting times can be read from countably many rational evaluations. Right continuity ensures that the corresponding level has already been reached at the hitting time itself.

Run a two-channel clock race. A clock that does not ring keeps its residual time, reduced only by the internal time it has consumed. For the loss queue, the arrival clock keeps running even at capacity. A hidden bit changes at every event, so a rejected attempt changes the marked state without changing its occupancy. For the machine model it is the aggregate working-machine clock, not calendar time, that advances the failure counter. In either model the two clock indices bound the number of events before any finite deadline. The resulting locally finite step path has left limits, and integrating the clock speeds on each holding interval recovers the balance equation. In particular, acceptance tests the state before the attempt, not the new state.

For the transition law, forgetting the bit intertwines the marked and occupancy rate matrices. Their exponentials therefore intertwine term by term. The marked chain has the two-channel jump–hold law; applying its fixed-time restart identity successively to finitely many prior observations gives factorization on every past cylinder. Finite measures agreeing on all such cylinders agree on the full natural past, which gives the stated integral identity for occupancy.

## Sources

- R. C. Larson and A. R. Odoni, [*Urban Operations Research*, §4.6.3, figure 4.8](https://web.mit.edu/urban_or_book/www/book/chapter4/4.6.3.html), for total capacity and loss without retry.
- I. Glaropoulos, *M/M/m systems with limited number of customers*, exercise 6.6 and figure 1, pp. 1–2 (KTH, 2012), as cited for the finite-source rates in `ProbabilityTheory.finiteSourceRateMatrix`. These references are for the queue models, not the construction from the two prescribed clocks.
