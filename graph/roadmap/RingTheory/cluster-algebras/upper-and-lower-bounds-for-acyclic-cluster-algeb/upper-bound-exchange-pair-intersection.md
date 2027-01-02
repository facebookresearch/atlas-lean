# The upper bound as an intersection of exchange-pair rings

Let $\Sigma$ be a BFZ seed of rank $n\ge1$ over $D=\mathbb Z[\mathbb P]$, where $\mathbb P$ is a torsion-free abelian group. For each $1\le j\le n$, let $x'_j$ be the exchange of $x_j$ and put $R_j=D[x_i^{\pm1}:1\le i\le n,\ i\ne j]$, with $R_j=D$ if there are no such indices. Inside the ambient field, the upper bound is

$$U(\Sigma)=\bigcap_{j=1}^{n} R_j[x_j,x'_j].$$

Indeed, substituting $x_j=P_j/x'_j$ into an initial Laurent expansion shows that membership in the $j$-th adjacent Laurent ring imposes exactly the coefficient divisibility of the single-exchange test. Thus $R_j[x_j,x'_j]$ is the intersection of the initial and $j$-th adjacent Laurent rings.

## Depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [The upper bound from the adjacent Laurent rings](seed-laurent-intersection.md)

## Proof depends on

- [A Laurent coefficient test for a single exchange pair](exchange-laurent-coefficient-test.md)

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double Bruhat cells*, Duke Mathematical Journal 126 (2005), 1–52; arXiv:math/0305434v3, §4, Lemma 4.1, equations (4.1) and (4.2), p. 25.
