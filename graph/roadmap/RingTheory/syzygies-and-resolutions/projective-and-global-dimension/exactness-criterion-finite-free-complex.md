# Exactness criterion for complexes of finite free modules

Let $R$ be a local Noetherian ring and let

$$
0 \to R^{n_e} \to R^{n_{e-1}} \to \cdots \to R^{n_0}
$$

be a complex of finite free $R$-modules with maps $\varphi_i : R^{n_i} \to R^{n_{i-1}}$, where $e$
and each $n_j$ are nonnegative integers. The following are equivalent:

1. The complex is exact at $R^{n_e}, \ldots, R^{n_1}$.
2. For every $i$ with $1 \le i \le e$:
   (a) $\operatorname{rank}(\varphi_i) = r_i$, where $r_i = n_i - n_{i+1} + \cdots + (-1)^{e-i-1} n_{e-1} + (-1)^{e-i} n_e$;
   (b) $I(\varphi_i) = R$, or $I(\varphi_i)$ contains a regular sequence of length $i$.

If $e = 0$ there are no maps $\varphi_i$ and both conditions hold vacuously.

## Expansion

Open items: the source's Situation for the complex above (the maps $\varphi_i$,
$\operatorname{rank}(\varphi_i)$ and $I(\varphi_i)$); pages for regular sequences and for the
Noetherian ring and local ring notions used in the statement; the proof of the proposition via
Stacks Lemmas 10.102.5–10.102.8 and the cited reference [WhatExact, Corollary 1].

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.102, Proposition 10.102.9.
