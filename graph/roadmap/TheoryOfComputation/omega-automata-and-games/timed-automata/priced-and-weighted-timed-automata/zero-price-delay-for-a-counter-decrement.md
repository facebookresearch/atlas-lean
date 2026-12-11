# The zero-price delay for a counter decrement

In the decrement module of Figure 1, let $x=1-2^{-c}$ be the clock value
encoding a positive counter $c$ at entry to location $l_0$. A single delay
of duration $t\ge 0$ starting there has price $(1-x-t/2)^2$. This delay
costs zero if and only if $t=2^{-(c-1)}$. The price here is for one delay
transition, not a sum over several visits to $l_0$.

## Depends on

- [Dyadic clock encoding of a counter](dyadic-clock-encoding-of-a-counter.md)
- [Priced timed automata with nonlinear prices](priced-timed-automata-with-nonlinear-prices.md)

## Proof depends on

None.

## Sources

- D. Bhave, S. N. Krishna and A. Trivedi, [“On Nonlinear Prices in Timed Automata”](https://doi.org/10.4204/EPTCS.232.9), *EPTCS* 232 (2016), 65–78, §3, Figure 1 (price at $l_0$), p. 69, and the decrement delay, p. 70; §2, p. 67, price of a canonical run.
