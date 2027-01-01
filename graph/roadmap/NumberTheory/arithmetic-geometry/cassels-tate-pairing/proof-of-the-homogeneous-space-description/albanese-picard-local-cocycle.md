# The corrected local Albanese–Picard cochain is a 2-cocycle

Let $K$ be a number field with algebraic closure $\bar K$ and absolute Galois group $G_K$, and let $V$ be a smooth, projective, geometrically integral variety over $K$. On $V_{\bar K}$ let $Z^0$ denote the group of finite integral sums of points with coefficient sum zero, $Y^0$ the kernel of the Albanese map on $Z^0$, and $D^0$ the group of algebraically trivial divisors. Identify $F=\bar K(V)^\times/\bar K^\times$ with the subgroup of principal divisors in $D^0$. Use the Albanese–Picard pairing on $Y^0\times D^0$ and function evaluation on $Z^0\times F$, both on disjoint supports. Evaluation of a function on a cycle multiplies its values at the points of the cycle raised to the corresponding coefficients; it is independent of the chosen scalar multiple since the coefficients sum to zero. Write $\cup$ for the induced cup products of continuous cochains, $d$ for the cochain differential, and the group law of $\bar K^\times$ additively.

Let $u\in C^1(G_K,Z^0)$ and $u'\in C^1(G_K,D^0)$ have cocycle images in $Z^0/Y^0$ and $D^0/F$, respectively. Assume that for every $g,\sigma,\tau\in G_K$, the support of $g u(\sigma)$ is disjoint from that of $u'(\tau)$. Put $\eta=du\cup u'-u\cup du'\in C^3(G_K,\bar K^\times)$.

Let $v$ be any place of $K$, let $K_v$ be its completion with algebraic closure $\bar K_v$ and absolute Galois group $G_v$, and fix an embedding $\bar K\hookrightarrow\bar K_v$ extending $K\hookrightarrow K_v$. Subscripts $v$ on global cochains denote restriction along $G_v\to G_K$ and extension of coefficients to $\bar K_v$. Use the same cycle and divisor groups and pairings over $\bar K_v$, with the group law of $\bar K_v^\times$ also written additively.

Choose a degree-zero zero-cycle $b_v$ on $V_{\bar K_v}$ whose image under the local Albanese map has coboundary equal to the Albanese image of $u_v$. Assume that every $G_v$-conjugate of $b_v$ has support disjoint from the support of $u'(\tau)$ after base change to $\bar K_v$, for all $\tau\in G_K$. Regard $b_v$ as a $0$-cochain. For any $\epsilon\in C^2(G_K,\bar K^\times)$ with $d\epsilon=\eta$, the cochain

$$\gamma_v=(u_v-db_v)\cup u'_v-b_v\cup du'_v-\epsilon_v$$

is a continuous $2$-cocycle with values in $\bar K_v^\times$. The first cup product uses the whole difference $u_v-db_v$, which takes values in the kernel of the local Albanese map.

## Depends on

- [The Albanese–Picard pairing of zero-cycles and divisors](albanese-picard-pairing-of-zero-cycles-and-divisors.md)
- [Cup products for profinite groups](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md)

## Proof depends on

None.

## Sources

- B. Poonen and M. Stoll, The Cassels-Tate pairing on polarized abelian varieties, Ann. of Math. (2) 150 (1999), 1109–1149, doi:10.2307/121064, §3.2, p. 1117, the local cochain construction for pairing (1) and footnote 6.
