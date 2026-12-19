# Disjoint closed-ball selection under a lower derivative bound

**Lemma (selection step in Kinnunen, §4.2, proof of Theorem 4.17(1), p. 99).** Let $\mu,\nu$ be Radon measures on $\mathbb R^n$, with outer measures $\mu^*,\nu^*$. Let $A\subseteq\mathbb R^n$ satisfy $\mu^*(A)<\infty$, and let $0<t<\infty$. Suppose the lower small-ball derivative $\underline D_\mu\nu(x)$ is at most $t$ for every $x\in A$. Fix $\varepsilon>0$ and an open superset $G$ of $A$ with $\mu(G)<\mu^*(A)+\varepsilon$. There is a countable family of pairwise disjoint closed balls $B_i\subseteq G$, centered at points of $A$, such that $\nu(B_i)\le (t+\varepsilon)\mu(B_i)$ for every $i$ and

$$
\nu^*\!\left(A\setminus\bigcup_i B_i\right)=0.
$$

By the definition of the lower derivative, each $x\in A$ is the center of arbitrarily small closed balls satisfying the mass inequality. Those balls can be taken inside $G$ because $G$ is open. Apply the infinitesimal covering theorem to this family with $\nu$ as the covering measure, so the exceptional set is null for the measure in the numerator.

## Depends on

- [Upper and lower small-ball derivatives](upper-and-lower-small-ball-derivatives.md)

## Proof depends on

- [Infinitesimal covering theorem for Radon measures](infinitesimal-covering-theorem-for-radon-measures.md)

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.2, Definition 4.14, p. 97](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=100), and [proof of Theorem 4.17(1), p. 99](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=102), applying [§4.1, Theorem 4.12, p. 94](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=97).
