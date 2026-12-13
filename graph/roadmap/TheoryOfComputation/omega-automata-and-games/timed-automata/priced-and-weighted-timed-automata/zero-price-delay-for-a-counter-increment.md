# The zero-price delay for a counter increment

In the increment module of Figure 2, let $x=1-2^{-c}$ be the clock value
encoding a counter $c\in\mathbb N$ at entry to location $l_0$. A single
delay of duration $t\ge 0$ starting there has price $(1-x-2t)^2$. This
delay costs zero if and only if $t=(1-x)/2$.

## Depends on

- [Dyadic clock encoding of a counter](dyadic-clock-encoding-of-a-counter.md)
- [Priced timed automata with nonlinear prices](priced-timed-automata-with-nonlinear-prices.md)

## Proof depends on

None.

## Sources

- D. Bhave, S. N. Krishna and A. Trivedi, [“On Nonlinear Prices in Timed Automata”](https://doi.org/10.4204/EPTCS.232.9), *EPTCS* 232 (2016), 65–78, §3, Figure 2 (price at $l_0$), p. 69, and the increment delay, p. 70.
