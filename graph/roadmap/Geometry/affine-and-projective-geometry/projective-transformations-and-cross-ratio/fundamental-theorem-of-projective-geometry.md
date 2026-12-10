# Fundamental theorem of projective geometry

Every collineation between projective spaces of projective dimension at least two over division rings is induced by a semilinear isomorphism of the underlying vector spaces, unique up to nonzero scalar multiplication.

Let $D_1$ and $D_2$ be division rings, and let $V$ and $W$ be left vector spaces over $D_1$ and $D_2$ respectively, with $\dim_{D_1} V \ge 3$. Let $\varphi : \mathbb{P}(V) \to \mathbb{P}(W)$ be any collineation. Then:

1. (**Existence.**) There exist a ring isomorphism $\sigma : D_1 \to D_2$ and a $\sigma$-semilinear isomorphism $f : V \to W$ such that $\varphi = \mathbb{P}(f)$.
2. (**Uniqueness.**) If $(f', \sigma')$ is another pair inducing $\varphi$, then there exists a unique nonzero scalar $c \in D_2^\times$ such that $f'(v) = c f(v)$ for all $v \in V$ and $\sigma'(\lambda) = c \sigma(\lambda) c^{-1}$ for all $\lambda \in D_1$. In particular, when $D_1$ and $D_2$ are commutative fields, $\sigma$ is uniquely determined by $\varphi$ and $f$ is unique up to $D_2^\times$.

The hypothesis $\dim_{D_1} V \ge 3$ (projective dimension at least $2$) cannot be lowered in general: on a projective line $\mathbb{P}^1(K)$, every bijection preserves collinearity trivially, and whenever $|K| \ge 5$ there exist bijections of $\mathbb{P}^1(K)$ induced by no semilinear automorphism.

## Depends on

- [Collineations and semilinear isomorphisms](collineation-and-semilinear-map.md)
- [Projective space of a vector space over a division ring](../projective-spaces-and-incidence/projective-space-of-a-vector-space.md)

## Proof depends on

- [Collineations and semilinear isomorphisms](collineation-and-semilinear-map.md)
- [Projective space of a vector space over a division ring](../projective-spaces-and-incidence/projective-space-of-a-vector-space.md)

## Sources

- E. Artin, [*Geometric Algebra*](https://doi.org/10.1002/9781118164518), Interscience, 1957, Ch. II, §10, Theorem 2.26, pp. 88–91.
- R. Baer, *Linear Algebra and Projective Geometry*, Academic Press, 1952, Ch. III, §1, Theorem 1, p. 44.
- M. Berger, [*Geometry I*](https://doi.org/10.1007/978-3-540-93815-6), Springer, 1987, §5.4, Theorem 5.4.8, pp. 137–140.
