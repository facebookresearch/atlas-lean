# Specialization of the Hecke cycle on $X_0(N)$

Let $N\ge 1$ and let $p$ be a prime not dividing $N$. Fix a smooth proper model $\mathcal X$ of $X_0(N)$ over $R=\mathbb Z_{(p)}$ with geometrically integral special fiber $X/\mathbb F_p$.

On the noncuspidal complex locus, use pairs $(A,C)$ of an elliptic curve and a cyclic subgroup of order $N$. The relation for $T_p$ joins two such pairs if a cyclic isogeny of degree $p$ between the curves carries one subgroup isomorphically onto the other.

Use the following cycle convention. Take as input the reduced closed curve $D\subset X_0(N)^2$ over $\mathbb Q$ whose complex base change is the reduced closure of this locus of related pairs. Give each irreducible component of $D$ coefficient one. Let $\mathcal D$ be its scheme-theoretic closure in $\mathcal X\times_R\mathcal X$, and put $Z=\mathcal D\times_R\mathbb F_p$. Define the specialized cycle on $X\times_{\mathbb F_p}X$ by

$$
\operatorname{sp}(T_p)=\sum_Y \operatorname{length}_{\mathcal O_{Z,\eta_Y}}(\mathcal O_{Z,\eta_Y})[Y],
$$

where $Y$ runs over the one-dimensional irreducible components of $Z$ with their reduced structures and $\eta_Y$ is the generic point. In particular the lengths use $Z$, not its reduction.

## Depends on

- [Good reduction of $X_0(N)$ away from the level](good-reduction-of-x0-n.md)
- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md)
- [Cyclic isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-chains-and-supersingular-graphs/cyclic-isogeny.md)
- [Cycle Group](../../../../../AlgebraicGeometry/intersection-theory/chow-groups-and-intersection-degrees/geometric-chow/cycle-group.md)
- [Fundamental Cycle Of Dimension](../../../../../AlgebraicGeometry/intersection-theory/chow-groups-and-intersection-degrees/geometric-chow/fundamental-cycle-of-dimension.md)
- [Component Point](../../../../../AlgebraicGeometry/intersection-theory/chow-groups-and-intersection-degrees/geometric-chow/component-point.md)
- [Component Multiplicity](../../../../../AlgebraicGeometry/intersection-theory/chow-groups-and-intersection-degrees/geometric-chow/component-multiplicity.md)

## Proof depends on

## Expansion

Remaining results: existence of $D$ over $\mathbb Q$, its identification as the generic Hecke cycle and compatibility of the specialized cycle with reduction of the correspondence on $\mathcal X$.

## Sources

- Henri Darmon, [*Rational points on modular elliptic curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf), CBMS Regional Conference Series in Mathematics 101, American Mathematical Society, 2004. Author’s version, §2.5, proof sketch of Theorem 2.10, p. 18, for the isogeny relation only. The closure and length conventions above specify the data to check, not an assertion about the model used in that sketch.
