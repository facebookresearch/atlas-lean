# A fixed neighborhood for complex variety germs in a real-analytic hypersurface

Let $M\subseteq\mathbb C^n$ be a real-analytic hypersurface. Every $p\in M$ has an open neighborhood $U$ with the following property. For every $q\in M\cap U$ and every complex analytic subvariety germ $(X,q)$ contained in $(M,q)$, there exists a complex analytic subvariety $Y$ of $U$ such that

$$Y\subseteq M,\qquad (X,q)\subseteq(Y,q).$$

Here an analytic subvariety is locally a common zero set of holomorphic functions at every point of its ambient open set; in particular $Y$ is closed in $U$. Germ containment means containment after shrinking representatives around $q$. The neighborhood $U$ is chosen **before** $q$ and $(X,q)$, while $Y$ may depend on both. The two germs need not be equal. Here a real-analytic hypersurface is a set which, near each of its points, is the zero set of a real-valued function with nonzero differential that is locally the sum of a convergent power series in the $2n$ real coordinates.

## Depends on

- [Local defining function](../../../curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md): use a regular real-valued defining function which is real-analytic near each point.
- [Continuous differentiability on a set](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Zero Set](../../../../../Analysis/complex-analysis/several-complex-variables/analytic-nullstellensatz/zero-set.md): local common zeros of holomorphic germs, after translating the point to the origin.
- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real-analytic functions on open subsets of $\mathbb R^n$](../../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): the defining function uses $2n$ real coordinates.
- [Analytic sets](../../../../../AlgebraicGeometry/hodge-theory/k3-surfaces-hyperkahler-manifolds-and-kahler-cones/analytic-cycle-pairings/is-analytic-set.md): the linked definition uses finitely many local equations in charts. Lebl’s Definition 6.5.1 allows an arbitrary family at each point of the ambient open set.

## Proof depends on

- [Local polarization of a real-analytic defining function](polarization-of-a-real-analytic-defining-function.md): the product domain $U\times U^*$ is chosen at $p$, before the germ at $q$.
- [Segre variety of a real-analytic hypersurface](segre-variety.md): the intersections use representatives in $U$, not just germs at the parameters.
- [Uniqueness of holomorphic functions on the conjugate diagonal](uniqueness-on-the-conjugate-diagonal.md): for the passage from paired parameters to independent ones.
- [Identity theorem for holomorphic maps](../identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): on a regular parametrized patch the complexified defining equation vanishes for independent holomorphic and conjugate parameters. The proof then intersects the Segre sets $\{z\in U:R(z,\bar a)=0\}$, first over that patch and then over the resulting intersection; conjugate symmetry yields a variety inside $M$.

## Expansion

Write $r(z,\zeta)$ for the polarization on $U\times U^*$. Any shrinking of the polydisc $U$ at $p$ needed for the Segre construction (Lebl, §6.8, p. 198) must precede the choice of $q$ and $(X,q)$. The remaining steps in Theorem 6.8.5 include passing from a regular parametrized patch to all local branches of an arbitrary germ without changing $U$.

- Prove that if $X\subseteq M\cap U$ is the image of a connected open set $V\subseteq\mathbb C^k$ under a holomorphic map, then $r(z,\bar\zeta)=0$ for all $z,\zeta\in X$ (stated without proof in Lebl, 2026, Section 6.8, proof of Theorem 6.8.5, p. 201).
- Prove that for every set $A\subseteq U$ the intersection $\bigcap_{a\in A}\Sigma_a(U,r)$ is a complex analytic subvariety of $U$ (stated without proof in Lebl, 2026, Section 6.8, proof of Theorem 6.8.5, p. 201, and Section 6.5, Definition 6.5.1, p. 182).
- Prove that if $X\subseteq U$ and $r(z,\bar\zeta)=0$ for all $z,\zeta\in X$, then $Y'=\bigcap_{a\in X}\Sigma_a(U,r)$ and $Y=\bigcap_{a\in Y'}\Sigma_a(U,r)$ satisfy $X\subseteq Y\subseteq Y'$ and $Y\subseteq M$ (Lebl, 2026, Section 6.8, proof of Theorem 6.8.5, p. 201).
- Prove that it suffices to prove the theorem for germs $(X,q)$ at points $q$ where $X$ is a positive-dimensional complex submanifold, with a representative $X\subseteq M\cap U$ that is the image of a connected open subset of some $\mathbb C^k$ under a holomorphic map (stated without proof in Lebl, 2026, Section 6.8, proof of Theorem 6.8.5, p. 201).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.8, Theorem 6.8.5 and proof, p. 201; the complexified defining function and Segre representatives are described on pp. 198–199; germ containment is defined in Definition 6.1.3 and the discussion on p. 168.
- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=106), v4.5 (December 9, 2026), §3.1, Lemma 3.1.4, the product-polydisc construction and Proposition 3.1.5, pp. 106–107 (polarization and uniqueness); §6.5, Definition 6.5.1, p. 182 and the discussion of families of equations on p. 183; §6.8, definition of $\Sigma_q(U,r)$, p. 198, and its use in the proof of Theorem 6.8.5, p. 201.
