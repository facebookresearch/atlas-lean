# Instruction weights in the two counter-observation gadgets

Fix a counter $i\in\{1,2\}$ of a [deterministic two-counter machine](../../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md). In Figures 2 and 3 of Filiot, Gentilini and Raskin, consider an instruction on **that counter** at the start vertex of each gadget. Its transition has the following integer weight in the positive-cheat observer (Figure 2) and the negative-cheat observer (Figure 3), respectively:

| Instruction on counter $i$ | Positive-cheat observer | Negative-cheat observer |
| --- | ---: | ---: |
| Increment | $-1$ | $1$ |
| Decrement | $1$ | $-1$ |
| Test for zero | $0$ | $0$ |

In Figure 2 the zero-test edge leads to a state with a `cheatCi+` edge. In Figure 3 the decrement edge leads to a state with a `cheatCi-` edge. Each of these signal edges has weight $0$; the terminal edge labeled $\dashv$ from its target has weight $1$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Functional weighted automata and quantitative language realizability](functional-weighted-automata-and-quantitative.md)

## Proof depends on

None.

## Sources

- E. Filiot, R. Gentilini and J.-F. Raskin, “Quantitative languages defined by functional automata,” *Logical Methods in Computer Science* 11(3:14), 2015, [doi:10.2168/LMCS-11(3:14)2015](https://doi.org/10.2168/LMCS-11(3:14)2015). [Journal text](https://arxiv.org/pdf/1111.0862v4#page=19), §5.1, p. 18 (instruction labels) and p. 19, Figures 2–3 (edges and weights).
