# Collineations and semilinear isomorphisms

A collineation between projective spaces is a bijection mapping every line onto a line. Any semilinear isomorphism between vector spaces over division rings induces a collineation between their projective spaces.

1. Let $(\mathcal{P}_1, \mathcal{L}_1)$ and $(\mathcal{P}_2, \mathcal{L}_2)$ be Veblen–Young projective spaces. A bijection $\varphi : \mathcal{P}_1 \to \mathcal{P}_2$ is a **collineation** if for every subset $S \subseteq \mathcal{P}_1$, $S \in \mathcal{L}_1$ if and only if $\varphi(S) \in \mathcal{L}_2$ (equivalently, $\varphi$ and $\varphi^{-1}$ preserve collinearity of triples).
2. Let $V$ be a left vector space over a division ring $D_1$, let $W$ be a left vector space over a division ring $D_2$, and let $\sigma : D_1 \to D_2$ be a ring isomorphism. A bijection $f : V \to W$ is a **$\sigma$-semilinear isomorphism** if $f(u + v) = f(u) + f(v)$ and $f(\lambda u) = \sigma(\lambda) f(u)$ for all $u, v \in V$ and $\lambda \in D_1$.
3. For every $\sigma$-semilinear isomorphism $f : V \to W$, the [induced map](map-of-projective-spaces-induced-by-a-semilinear-map.md) $\mathbb{P}(f) : \mathbb{P}(V) \to \mathbb{P}(W)$, $\mathbb{P}(f)(D_1 v) = D_2 f(v)$, is a collineation. For $V = W$, the group of collineations induced by semilinear automorphisms is the projective semilinear group $\mathrm{P\Gamma L}(V)$.

## Depends on

- [Veblen–Young projective space](../projective-spaces-and-incidence/veblen-young-projective-space.md)
- [Projective space of a vector space over a division ring](../projective-spaces-and-incidence/projective-space-of-a-vector-space.md)
- [Map of projective spaces induced by a semilinear map](map-of-projective-spaces-induced-by-a-semilinear-map.md)

## Proof depends on

- [Projective space of a vector space over a division ring](../projective-spaces-and-incidence/projective-space-of-a-vector-space.md)

## Sources

- E. Artin, [*Geometric Algebra*](https://doi.org/10.1002/9781118164518), Interscience, 1957, Ch. II, §10, pp. 84–88.
- R. Baer, *Linear Algebra and Projective Geometry*, Academic Press, 1952, Ch. III, §1, pp. 40–44.
