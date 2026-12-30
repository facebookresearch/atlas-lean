# Zero-cost reachability in timed automata with polynomial prices is undecidable

There is no algorithm that decides, given a [priced timed automaton with nonlinear prices](priced-timed-automata-with-nonlinear-prices.md) with three clocks in which every edge has price $0$ and every waiting price is the square of a polynomial of degree at most one, with rational coefficients, in the clock values and the delay, together with two locations $\ell$ and $\ell'$, whether there is a run from $\ell$, with all clocks $0$, to $\ell'$ whose cost is exactly $0$.

The question is whether the cost $0$ is attained. The statement makes no claim about the cost-optimal reachability problem $\mathrm{OptCost}(\ell, \ell') \le 0$, in which $\mathrm{OptCost}(\ell, \ell')$ is the infimum of the costs of all runs from $\ell$ to $\ell'$ and may be $0$ without being attained.

## Depends on

- [Priced timed automata with nonlinear prices](priced-timed-automata-with-nonlinear-prices.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Updating two encoded numbers at zero cost in a priced timed automaton with three clocks](updating-two-encoded-counters-at-zero-cost.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

A good expansion first compares the statement with Theorem 2.1 of Bhave, Krishna and Trivedi, which concerns the infimum $\mathrm{OptCost}(\ell, \ell')$ with a budget: that form would also need that a machine that does not halt gives no runs of arbitrarily small positive cost. It then gives a page for the encoding of the counters $c$ and $d$ of a machine by the numbers $2^{-c}$ and $2^{-d}$, with one module for each instruction and each outcome of its test for zero.

## Sources

- D. Bhave, S. N. Krishna and A. Trivedi, *On Nonlinear Prices in Timed Automata*, Electronic Proceedings in Theoretical Computer Science 232 (2016), 65–78, <https://doi.org/10.4204/EPTCS.232.9>, Theorem 2.1 and Section 3, in the numbering of arXiv:1612.04976v1 (not read; unverified), for the undecidability of cost-optimal reachability with nonlinear prices.

The main result, with a different construction, is derived here.
