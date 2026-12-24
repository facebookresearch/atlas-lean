# Affine coordinates from translations

Let an affine plane satisfy the translation axiom $K_1$ and the central dilatation axiom $K_2$. Fix an origin $O$ and nonidentity translations $u,v$ with different directions. Let $D$ be the division ring of trace-preserving endomorphisms of the translation group.

For each point $P$ there is a unique pair $(x,y)\in D^2$ such that the translation taking $O$ to $P$ is $x(u)y(v)$, with the product denoting composition. The map $P\mapsto(x,y)$ is a bijection. The coordinate images of the lines are exactly the sets

$$
\{(a+t c,b+t d):t\in D\},\qquad a,b,c,d\in D,\quad (c,d)\ne(0,0).
$$

A point lies outside a line with these parameters precisely when its pair differs from $(a+t c,b+t d)$ for every $t\in D$.

## Depends on

- [Parallel Desargues and the existence of translations](parallel-desargues-and-translations.md)
- [Central Desargues and the existence of dilatations](central-desargues-and-dilatations.md)
- [The abelian, simply transitive translation group](simply-transitive-translation-group.md)
- [The division ring of trace-preserving endomorphisms](division-ring-of-translations.md)
- [The direction of a translation](direction-of-a-translation.md)

## Proof depends on

- [Two translation directions give a basis](translation-basis.md)
- [Scalar multiples of a translation](scalar-multiples-of-a-translation.md)
- [Nonzero trace-preserving endomorphisms are injective](nonzero-trace-preserving-injections.md)

## Sources

- Mark Mandelkern, [*Constructive Coordinatization of Desarguesian Planes*](https://arxiv.org/pdf/2402.07382v1), Beiträge zur Algebra und Geometrie 48 (2007), 547–589, arXiv:2402.07382v1, §§5–6, axiom K1 and Proposition 5.1, p. 22, axiom K2, p. 26, and Theorem 6.5(a)–(d), pp. 27–28.
