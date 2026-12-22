# The fundamental exact sequence for torsor types

Let $X$ be smooth, proper and geometrically integral over a number field $K$. Write $\bar X=X\times_K\bar K$ for base change to an algebraic closure and $\Gamma=\operatorname{Gal}(\bar K/K)$. For a $K$-group $S$ of multiplicative type with character module $\widehat S$, the following sequence is exact:

$$
0\to H^1(K,S)\xrightarrow{p^*}H^1(X,S)
\xrightarrow{\mathrm{type}}\operatorname{Hom}_{\Gamma}(\widehat S,\operatorname{Pic}(\bar X))
\xrightarrow{\partial} H^2(K,S)\xrightarrow{p^*}H^2(X,S).
$$

Here $p:X\to\operatorname{Spec}K$ is the structure map. The boundary $\partial$ is the connecting map of the Colliot-Thélène–Sansuc sequence, with the convention of Harari and Skorobogatov, equation (2). For a type $\lambda$ realized by $f:Y\to X$, its entire fibre consists of the twists with classes $[Y]-p^*c$, each obtained for a unique $c\in H^1(K,S)$.

## Depends on

- [The type of a torsor under a group of multiplicative type](torsor-character-type.md)

## Proof depends on

- [Torsors and first cohomology](../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md)
- [The Picard group as first étale cohomology of the multiplicative group](../../../../AlgebraicGeometry/grothendieck-topologies/cyclic-etale-coverings/etale-cohomology-of-the-multiplicative-group.md)

## Expansion

Separate the low-degree terms of the Ext spectral sequence from the comparison with torsor cohomology. Use the constant geometric units hypothesis $\bar K[X]^\times=\bar K^\times$, automatic here, to identify the two outer cohomology groups over $K$.

## Sources

- J.-L. Colliot-Thélène and J.-J. Sansuc, [*La descente sur les variétés rationnelles, II*](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/DescenteII.pdf), *Duke Mathematical Journal* **54** (1987), 375–492, Theorem 1.5.1, pp. 386–387, and §2.0, (2.0.1)–(2.0.2) and the paragraph following, p. 408.
- D. Harari and A. N. Skorobogatov, [*Descent theory for open varieties*](https://arxiv.org/pdf/1012.1765v1), London Mathematical Society Lecture Note Series **405** (2013), 250–279. Locations in arXiv:1012.1765v1: (1)–(2), pp. 3–4, remarks 1–2 after Definition 1.2, pp. 5–6.
- D. Harari and A. N. Skorobogatov, [*Non-abelian cohomology and rational points*](https://doi.org/10.1023/A:1014348315066), *Compositio Mathematica* **130** (2002), 241–273, §4.1, (17) and the paragraph following, p. 258, for the sign of the twist.
