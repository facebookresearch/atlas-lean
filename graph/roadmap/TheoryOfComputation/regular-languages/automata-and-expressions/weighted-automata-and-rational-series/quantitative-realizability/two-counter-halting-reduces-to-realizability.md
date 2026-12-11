# Two-counter halting reduces to Sum and Avg realizability at threshold zero

Fix $V\in\{\mathrm{Sum},\mathrm{Avg}\}$. From a [deterministic two-counter machine](../../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) $M$ with an initial and a final control state, one can construct a [functional $V$-automaton](functional-weighted-automata-and-quantitative.md) $A$. At each control state of $M$ there is either one increment instruction, or a zero test and a decrement on the same counter. The following are equivalent:

- Starting in the initial state with both counters zero, $M$ has a finite run reaching the final state.
- At threshold $0$, the controller has a strategy such that for every environment strategy the outcome is a finite word $w$ with $L_A(w)>0$, where $L_A$ is the quantitative language of $A$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Functional weighted automata and quantitative language realizability](functional-weighted-automata-and-quantitative.md)

## Proof depends on

- [Functionality and cheat detection in the two-counter encoding](two-counter-run-observation-gadgets.md)
- [Value of a functional automaton](../quant-lang-eq-run-value.md)

## Sources

- E. Filiot, R. Gentilini and J.-F. Raskin, “Quantitative languages defined by functional automata,” *Logical Methods in Computer Science* 11(3:14), 2015, [doi:10.2168/LMCS-11(3:14)2015](https://doi.org/10.2168/LMCS-11(3:14)2015). [Journal text](https://arxiv.org/pdf/1111.0862v4#page=17), §5.1, “2-Counter Machines” and “The encoding,” pp. 17–18; proof of Theorem 5.1, p. 21.
