# Descent through the twists of a given torsor

Let $X$ be smooth, proper and geometrically integral over a number field $K$, and let $f:Y\to X$ be a torsor under a $K$-group $S$ of multiplicative type. Write $\lambda:\widehat S\to\operatorname{Pic}(\bar X)$ for its type and $r:\operatorname{Br}_1(X)\to H^1(K,\operatorname{Pic}(\bar X))$ for the Hochschild–Serre map, with $\bar X=X\times_K\bar K$. Put

$$
\operatorname{Br}_{\lambda}(X)=r^{-1}\bigl(\lambda_* H^1(K,\widehat S)\bigr).
$$

For $P=(P_v)\in X(\mathbb A_K)$ the following conditions are equivalent:

1. There exists $c\in H^1(K,S)$ such that $P$ lifts adelically to the twist of $f$ by $c$.
2. The family $(P_v^*[Y])_v$ is the localization of a single class in $H^1(K,S)$.
3. $P$ is orthogonal to $\operatorname{Br}_{\lambda}(X)$ under the Brauer–Manin pairing.

## Depends on

- [The type of a torsor under a group of multiplicative type](torsor-character-type.md)
- [Torsor descent set](colliot-thelene-sansuc-torsor-descent-set.md)
- [Hochschild–Serre algebraic Brauer isomorphism](../hasse-principle-and-brauer-groups/hochschild-serre-algebraic-brauer-isomorphism.md)
- [Brauer–Manin pairing and orthogonal adelic loci](../brauer-manin-obstruction/brauer-manin-pairing.md)

## Proof depends on

- [The fundamental exact sequence for torsor types](type-exact-sequence.md)
- [Poitou–Tate exactness at the local torsor classes](localization-of-multiplicative-type-classes.md)
- [The algebraic Brauer class of a cup product with a torsor](cup-product-and-type.md)
- [Local invariants and global reciprocity](../hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md)
- [Finite support of local evaluations of a torus torsor](torus-evaluation-finite-support.md)
- [Integral local evaluations of a torsor under a group of multiplicative type](integral-local-evaluations-of-a-torsor.md), for the restricted product and the adelic lifts
- [Hochschild–Serre algebraic Brauer isomorphism](../hasse-principle-and-brauer-groups/hochschild-serre-algebraic-brauer-isomorphism.md), for the kernel $\operatorname{Br}_0(X)$ of $r$

## Expansion

The steps of the proof have pages, listed above: the local criterion for lifts and the integral lifts almost everywhere, Poitou–Tate exactness, the evaluation of the cup product and reciprocity for constant classes. It remains to compare the statement with Lemma 4.1 and Definition 4.2 of the first article cited below.

## Sources

- D. Harari and A. N. Skorobogatov, [*Non-abelian cohomology and rational points*](https://doi.org/10.1023/A:1014348315066), *Compositio Mathematica* **130** (2002), 241–273, §4.1, Lemma 4.1 and Definition 4.2, p. 259.
- D. Harari and A. N. Skorobogatov, [*Descent theory for open varieties*](https://arxiv.org/pdf/1012.1765v1), London Mathematical Society Lecture Note Series **405** (2013), 250–279. Locations in arXiv:1012.1765v1: p. 6 on constant geometric units, Proposition 3.1 and its proof, p. 14, and Corollary 3.2, pp. 15–16, for integral lifts.
