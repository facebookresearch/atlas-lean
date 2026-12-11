# Nondeterministic mean-payoff automata are closed under maximum

Let $A$ and $B$ be finite nondeterministic mean-payoff automata on the same finite alphabet $\Sigma$, both using the lower mean payoff, or both using the upper mean payoff. The word value of each is the supremum over runs on that word. One can effectively construct a nondeterministic mean-payoff automaton $C$ of the same kind such that

$$
L_C(w)=\max\{L_A(w),L_B(w)\}\qquad(w\in\Sigma^\omega).
$$

## Proof sketch

The construction makes an initial nondeterministic choice between the two automata.

## Depends on

- [Mean-payoff automata and their quantitative decision problems](mean-payoff-automata-and-their-quantitative-deci.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §2, “Robust quantitative languages” (closure for both mean-payoff conventions).
- K. Chatterjee, L. Doyen and T. A. Henzinger, [“Alternating Weighted Automata”](https://doi.org/10.1007/978-3-642-03409-1_2), FCT 2009, §3, Theorem 1 and the following paragraph (constructive closure by initial choice).
