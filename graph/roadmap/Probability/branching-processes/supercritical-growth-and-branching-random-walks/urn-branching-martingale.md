# Matrix exponential martingale for the counted urn population

Let $Z(t)=(X(t),N(t))$ be the [urn branching process with a split counter](urn-branching-process.md), and let $B$ be its mean change matrix in column notation. Suppose the [urn](generalized-polya-urn.md) has irreducible mean addition matrix $A$ with Perron root $\lambda_1>0$.

Then the vector process

$$
Y(t)=\exp(-tB)Z(t),\qquad t\ge 0,
$$

is a martingale for the natural filtration $\mathcal F_t=\sigma(Z(s):0\le s\le t)$. That is, each component is integrable at every time and $\mathbb E[Y(t)\mid\mathcal F_s]=Y(s)$ almost surely for $0\le s\le t$.

## Depends on

- [Generalized Pólya urn with random additions](generalized-polya-urn.md)
- [Urn branching process with a split counter](urn-branching-process.md)

## Proof depends on

- [Athreya–Karlin embedding at successive splits](urn-at-split-times.md): non-explosion.

## Sources

- S. Janson, [*Functional limit theorems for multitype branching processes and generalized Pólya urns*](https://www2.math.uu.se/~svantejs/papers/sj154_2.pdf), Stochastic Processes and their Applications 110 (2004), 177–245, author's revision of 11 November 2003, §9, (9.9) and Lemma 9.2, p. 41, with the filtration on p. 43; §11, proof of Theorem 3.21, pp. 60–61, for the augmented process satisfying (A1)–(A6).
