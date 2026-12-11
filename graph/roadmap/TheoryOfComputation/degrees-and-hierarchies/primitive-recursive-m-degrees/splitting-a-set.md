# Splitting a set along a primitive recursive cut

Let $B\subsetneq\mathbb N$ and let $X\subseteq\mathbb N$ be primitive recursive. Then

$$
B\equiv_m^{\mathrm{pr}} (B\cap X)\oplus(B\cap(\mathbb N\setminus X)),
$$

where $\oplus$ places the first set at even positions and the second at odd positions. This is a statement about sets and reductions, even if one of the two pieces is empty.

## Proof sketch

To send $x$ to the tagged sum, use $2x$ on $X$ and $2x+1$ off $X$. In the other direction each piece reduces to $B$: retain the input on its side of the cut and send it to a fixed number outside $B$ otherwise.

## Depends on

- [Primitive recursive many-one reducibility](many-one-reducibility.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, Proposition 3.6(a)–(b) and its proof.
