# Dyadic clock encoding of a counter

The clock encoding of a counter value $n\in\mathbb N$ is the real number
$\operatorname{enc}(n)=1-2^{-n}$. In the four-clock simulation of Bhave,
Krishna and Trivedi, counters $c,d$ are represented at module entry by
$x=\operatorname{enc}(c)$ and $y=\operatorname{enc}(d)$; the auxiliary clocks
$w,z$ both start at zero.

## Depends on

- [Clock valuations](../clock-valuation.md)

## Proof depends on

None.

## Sources

- D. Bhave, S. N. Krishna and A. Trivedi, [“On Nonlinear Prices in Timed Automata”](https://doi.org/10.4204/EPTCS.232.9), *EPTCS* 232 (2016), 65–78, §3, p. 70, definition of $\operatorname{enc}$; entry valuations in Figures 1–2, p. 69.
