# Mean of the stationary first gap for integrable increments

Let $S_0=0$ and $S_j=X_1+\dots+X_j$ be a real random walk with i.i.d. increments of continuous symmetric density $f$ and $\mathbb E|X_1|<\infty$. For $n\ge1$ let $L_n$ be the difference of the two smallest values among $S_0,\dots,S_n$, and let $D$ be the [stationary first gap](stationary-first-gap-via-ladder-heights.md). Then

$$
\lim_{n\to\infty}\mathbb E[L_n]=\mathbb E[D]=\mathbb E[X_1^+]<\infty,
$$

where $X_1^+=\max(X_1,0)$. The first equality is a convergence of expectations, not only of laws.

## Expansion

A good expansion first checks the statement against Corollary 1.5(ii) and Proposition 1.2 of the source, with the proof in its Section 3.2, pp. 3–4 and 10–11 of the authors' version. It then adds and links pages for the steps of that proof:

- the Pollaczek–Wendel representation of the order statistics of a random walk (Lemma 3.1 there);
- the expected maximum and minimum of $S_0,\dots,S_n$, from Spitzer's identity (Lemma 3.2 there);
- the convergence of $S_n/n$ to $\mathbb E[X_1]$ in $L^1$;
- the convergence of the expected gaps (Proposition 1.2(i) there);
- the identification of the limit law of $L_n$ in the source with the law of $D$, through the equality of the laws of the top and bottom gaps.

## Depends on

- [Stationary first gap of a continuous symmetric walk via ladder heights](stationary-first-gap-via-ladder-heights.md)
- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)

## Proof depends on

- [Top and bottom gaps of a random walk have the same law](top-and-bottom-gaps-have-the-same-law.md): the law of $D$ is the limit of the laws of the top gaps, hence of those of $L_n$

## Sources

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, [arXiv:2007.13991v2](https://arxiv.org/abs/2007.13991v2), Corollary 1.5(ii), Eq. (1.14) with $k=1$, for integrable increments of mean zero, p. 4 of the authors' version (not read; unverified).
