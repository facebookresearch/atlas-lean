# Updating two encoded numbers at zero cost in a priced timed automaton with three clocks

Let $\rho, \sigma \in \{1/2, 1, 2\}$, and let $g$ and $h$ be guards on one clock with integer constants, possibly the empty (always true) guard. Consider a part of a [priced timed automaton](priced-timed-automata-with-nonlinear-prices.md) with clocks $x, y, w$ that consists of locations $\ell_1, \ell_2, \ell_3, \ell_4$ without invariants and of the edges

- $\ell_1 \to \ell_2$, which resets $x$;
- $\ell_2 \to \ell_3$ with guard $g(x)$, which resets $y$;
- $\ell_3 \to \ell_4$ with guard $h(y)$, which resets $w$.

All edges have price $0$. The price of waiting $t$ time units in $\ell_1, \ell_2, \ell_3$ after entering it with clock values $x, y, w$ is

$$
\pi_1 = (t - x)^2, \qquad \pi_2 = \bigl(t - \rho (2 w - y)\bigr)^2, \qquad \pi_3 = \bigl(t - \sigma (w - x - x / \rho)\bigr)^2 .
$$

Let $a, b > 0$ be real numbers, and let $\ell_1$ be entered with $(x, y, w) = (a + b,\ b,\ 0)$. Then there is a run through $\ell_1, \ell_2, \ell_3$ into $\ell_4$ of cost $0$ if and only if $\rho a$ satisfies $g$ and $\sigma b$ satisfies $h$. In that case the run is unique, its delays are $a + b$, $\rho a$ and $\sigma b$, and it enters $\ell_4$ with

$$
(x, y, w) = (\rho a + \sigma b,\ \sigma b,\ 0) .
$$

So the pair $(a, b)$, encoded in the clock values, is replaced by $(\rho a, \sigma b)$ in the same encoding.

## Depends on

- [Priced timed automata with nonlinear prices](priced-timed-automata-with-nonlinear-prices.md)

## Expansion

A good expansion computes the clock values at the end of each of the three delays; the encoding was chosen so that at each reset the two remaining clock values still determine $a$ and $b$. It also compares this module with the increment and decrement modules in Section 3 of the paper of Bhave, Krishna and Trivedi, which use four clocks.

## Sources

- D. Bhave, S. N. Krishna and A. Trivedi, *On Nonlinear Prices in Timed Automata*, Electronic Proceedings in Theoretical Computer Science 232 (2016), 65–78, <https://doi.org/10.4204/EPTCS.232.9>, Section 2, in the numbering of arXiv:1612.04976v1 (not read; unverified), for priced timed automata with polynomial prices.

The main result is derived here.
