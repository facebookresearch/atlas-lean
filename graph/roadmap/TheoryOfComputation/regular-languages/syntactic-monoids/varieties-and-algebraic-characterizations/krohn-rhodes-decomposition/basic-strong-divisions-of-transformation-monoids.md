# Basic strong divisions of transformation monoids

Let $(X, M)$ and $(Y, N)$ be [transformation monoids](transformation-monoids-and-strong-division.md).

1. Let $M$ act on $X \times M$ by $(x, m) \cdot m' = (x, m m')$. Then $(X \times M, M)$ is faithful and $(X, M) \prec (X \times M, M)$, with the surjection $(x, m) \mapsto x \cdot m$ and the identity of $M$.
2. If $N$ is a submonoid of $M$, then $(X, N) \prec (X, M)$, where $N$ acts on $X$ by the action of $M$.
3. The direct product strongly divides the wreath product: $(X, M) \times (Y, N) \prec (X, M) \wr (Y, N)$, with the identity of $X \times Y$ as the surjection, the submonoid of $M^Y \rtimes N$ of the pairs $(k_m, n)$ with $m \in M$ and $n \in N$, where $k_m$ is the constant map $Y \to M$ onto $m$, and the homomorphism $(k_m, n) \mapsto (m, n)$.

## Depends on

- [Transformation monoids, wreath products and strong division](transformation-monoids-and-strong-division.md)

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77, <https://doi.org/10.3233/FI-2012-669>, cited by the numbering of the authors' version arXiv:1111.1585v1, <https://arxiv.org/abs/1111.1585v1>: Example 2.4, its first, third and fourth items.
