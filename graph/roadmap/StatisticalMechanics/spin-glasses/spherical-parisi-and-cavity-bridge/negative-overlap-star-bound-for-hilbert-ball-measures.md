# Negative-overlap star bound for product measures on a Hilbert ball

For independent samples from any probability measure on a Hilbert unit ball, the probability that one distinguished sample has overlap at most $-\varepsilon$ with every other sample is bounded uniformly over the measure and the dimension.

Let $H$ be a real Hilbert space, let $B_H=\{z\in H:\|z\|\le1\}$, and let $G$ be a probability measure on $B_H$. For $n\ge2$ and $0<\varepsilon\le1$, draw $z^1,\ldots,z^n$ independently from $G$ and define

$$
A_{n,\varepsilon}:=\bigl\{z^1\!\cdot z^\ell\le-\varepsilon\text{ for every }2\le\ell\le n\bigr\}.
$$

**Lemma (Panchenko, 2007, proof of Theorem 1, Step 2).** For every $0<\gamma<1$,

$$
G^{\otimes n}(A_{n,\varepsilon})
\le \frac{2(1-\gamma)}{\varepsilon}+\gamma^{n-1}.
$$

In particular, $G^{\otimes n}(A_{n,\varepsilon})\to0$ as $n\to\infty$, uniformly over $H$ and $G$.

## Depends on

None.

## Proof depends on

None.

## Proof

Let $q(z)=G\{w:z\cdot w\le-\varepsilon\}$ and $U=\{z:q(z)\ge\gamma\}$. Independence gives

$$
G^{\otimes n}(A_{n,\varepsilon})=\int q(z)^{n-1}\,dG(z)
\le G(U)+\gamma^{n-1}.
$$

For any probability measure $Q$ on $B_H$,

$$
\int z\cdot w\,dQ(z)dQ(w)=\left\|\int z\,dQ(z)\right\|^2\ge0.
$$

Since $z\cdot w\le1$, this implies $Q^{\otimes2}\{z\cdot w>-\varepsilon\}\ge\varepsilon/(1+\varepsilon)\ge\varepsilon/2$. Applying this to the conditional measure $G_U$ and using the definition of $U$ gives $G(U)\le2(1-\gamma)/\varepsilon$, proving the bound.

## Sources

- D. Panchenko, "A note on Talagrand's positivity principle", *Electronic Communications in Probability* 12 (2007), 401–410, proof of Theorem 1, Step 2, equations (10)–(11), [doi:10.1214/ECP.v12-1326](https://doi.org/10.1214/ECP.v12-1326).
