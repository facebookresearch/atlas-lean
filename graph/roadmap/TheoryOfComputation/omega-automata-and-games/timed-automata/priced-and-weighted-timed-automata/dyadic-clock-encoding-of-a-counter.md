# Dyadic clock encoding of a counter

The clock encoding of a counter value $n\in\mathbb N$ is the real number
$\operatorname{enc}(n)=1-2^{-n}$. Let $c,d\in\mathbb N$ be the two counter
values. In the local clock names of Figures 1–2,
$x=\operatorname{enc}(c)$ and $y=\operatorname{enc}(d)$ at module entry,
while $w=z=0$. At the depicted exit, $w$, not $x$, is the clock intended to
hold the encoding of the updated counter; the roles of $x$ and $w$ are
exchanged when composing modules.

## Depends on

- [Clock valuations](../clock-valuation.md)

## Proof depends on

None.

## Sources

- D. Bhave, S. N. Krishna and A. Trivedi, [“On Nonlinear Prices in Timed Automata”](https://doi.org/10.4204/EPTCS.232.9), *EPTCS* 232 (2016), 65–78, §3, p. 70, definition of $\operatorname{enc}$; entry valuations in Figures 1–2, p. 69.
