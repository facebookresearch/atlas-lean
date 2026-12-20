# Pairwise parity bias bounds the effective support of a generator

Let a finite nonempty uniform seed produce an $n$-bit sign word. Select $L>0$ distinct
parity masks such that for each pair of different masks the absolute expected product of
their signs is at most $\varepsilon$, with $\varepsilon\ge0$. If $p$ is the probability
that two independent outputs coincide and $s$ is the number of distinct output words,
then $Lp\le1+(L-1)\varepsilon^2$ and $L\le s(1+(L-1)\varepsilon^2)$. Repeated outputs
count according to their actual frequencies. In particular an exactly orthogonal family
needs at least $L$ distinct outputs, even if many seeds give identical words.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Theorem 1.5 and Proposition 1.8, pp. 24–25, give uniform parity orthogonality and coefficients; Theorem 6.30, pp. 153–154, constructs small-bias multisets. The quantitative collision and distinct-support bounds for the specified nearly orthogonal parity family are proved here.
