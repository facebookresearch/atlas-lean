# Isomorphisms of isogeny diagrams counted by full level structures

Let $S$ be a nonempty connected Noetherian scheme and let $M\ge3$ be an integer invertible on $S$. Let $X=(\phi:E\to E')$ and $Y=(\psi:F\to F')$ be isogenies of elliptic curves over $S$, that is, homomorphisms of [abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) of relative dimension one that are finite and surjective on every fibre. An isomorphism $Y\to X$ over $S$ is a pair of isomorphisms $f:F\to E$ and $f':F'\to E'$ of group schemes over $S$ with $\phi\circ f=f'\circ\psi$. For cyclic isogenies over a complete local base with algebraically closed residue field these are the invertible pairs of the page on [homomorphisms between cyclic isogeny diagrams](homomorphisms-of-cyclic-isogeny-diagrams.md).

A full level-$M$ structure on $X$ is an isomorphism $\alpha:(\mathbb Z/M\mathbb Z)^2_S\to E[M]$ of group schemes over $S$; let $\beta:(\mathbb Z/M\mathbb Z)^2_S\to F[M]$ be one on $Y$. Suppose that both exist and fix them. Then for each isomorphism $(f,f'):Y\to X$ there is exactly one $g\in\operatorname{GL}_2(\mathbb Z/M\mathbb Z)$ with

$$
f\circ\beta=\alpha\circ g,
$$

and $(f,f')\mapsto g$ is a bijection from the set of isomorphisms $Y\to X$ over $S$ to the set of the $g\in\operatorname{GL}_2(\mathbb Z/M\mathbb Z)$ for which the pairs $(Y,\beta)$ and $(X,\alpha\circ g)$ are isomorphic over $S$. This set of $g$ is stable under $g\mapsto-g$.

In particular the pair $(X,\alpha)$ has no automorphism over $S$ other than the identity.

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md)
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for the group schemes $E[M]$ and $F[M]$

## Proof depends on

- [Homomorphisms of abelian schemes and commutativity](../../../../AlgebraicGeometry/abelian-varieties/homomorphisms-of-abelian-schemes.md), for differences of homomorphisms
- [Rigidity lemma](../../../../AlgebraicGeometry/abelian-varieties/rigidity-line-bundles-and-duality/rigidity-lemma.md), for the passage from one fibre to $S$
- [An isogeny factors through a separable isogeny with contained kernel](../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/factorization-through-a-separable-isogeny.md)
- [Multiplication by m is separable exactly when the characteristic does not divide m](../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/separability-of-multiplication-by-m.md)
- [Multiplication by m has degree m squared](../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/degree-of-multiplication-by-m.md)
- [Degrees of isogenies multiply under composition](../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/degree-is-multiplicative.md)
- [Existence and uniqueness of the dual isogeny](../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/dual-isogeny.md) and [Composition, sum and double-dual rules for dual isogenies](../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/properties-of-the-dual-isogeny.md), for the degree of $\varepsilon-1$ for an automorphism $\varepsilon$
- [Flat surjections of schemes are epimorphisms](../../../../AlgebraicGeometry/schemes-and-morphisms/flat-morphisms-and-descent/flat-surjections-are-epimorphisms.md), to recover $f'$ from $f$

## Expansion

The statement and its proof are derived here. The proof has one step of its own, the rigidity of full level structures: over a nonempty connected Noetherian base on which $M\ge3$ is invertible, an automorphism of an elliptic curve that is the identity on the $M$-torsion is the identity.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320: III §6, proof of Proposition (6.1), including (6.2), pp. 259–260, for the auxiliary full level of order at least $3$.
- The statement in this form and its proof are derived here.
