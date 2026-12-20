# From two-counter halting to four-counter reachability with a crash on overflow

Use the bounded-counter convention of Bouchy, Finkel and San Pietro, §3.1: a counter with bound $1$ crashes on an attempt to set it above $1$, just as it crashes on an attempt to set it below $0$. An out-of-range valuation is not a configuration reached by that update.

Under this convention, a two-counter Minsky machine started with both counters zero can be simulated by a machine with four purely dense-choice, $1$-bounded, $1$-testable counters. Starting with its four counters zero, the simulator reaches its final state if and only if the Minsky machine has a halting computation.

For a fraction $\delta_0\in(0,1)$ chosen initially, the simulator represents the integer $k$ by $k\delta_0$. With bound $1$ it can represent integers up to $\lfloor 1/\delta_0\rfloor$. A choice too large for the computation makes the simulation crash on an attempted increase beyond $1$. Each halting computation has a bound on its two counter values, and the initial fraction can be chosen arbitrarily small.

## Depends on

- [Two-register Minsky programs and finite-run reachability](two-register-minsky-programs-and-reachability.md)
- [Dense-choice counter machines](dense-choice-counter-machines.md)

## Proof depends on

- [Four purely dense-choice counters simulate a two-counter machine](four-purely-dense-counters-simulate-two-counters.md)

## Sources

- F. Bouchy, A. Finkel and P. San Pietro, [“Dense-choice counter machines revisited”](https://doi.org/10.4204/EPTCS.10.1), *INFINITY 2009*, EPTCS 10, 3–22; [open text](https://arxiv.org/pdf/0911.3405v1), §3.1, proof of Proposition 3.1, pp. 13–14, from the four-counter simulation to final-state reachability. See also the [journal version](https://doi.org/10.1016/j.tcs.2014.04.029), *Theoretical Computer Science* 542 (2014), 17–31, §3.1, proof of Proposition 3.1, p. 25.
