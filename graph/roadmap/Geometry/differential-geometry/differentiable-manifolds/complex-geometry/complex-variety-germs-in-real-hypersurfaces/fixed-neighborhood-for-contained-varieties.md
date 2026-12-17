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

## Proof depends on

- [Identity theorem for holomorphic maps](../identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): on a regular parametrized patch the complexified defining equation vanishes for independent holomorphic and conjugate parameters. The proof then intersects the Segre sets $\{z\in U:R(z,\bar a)=0\}$, first over that patch and then over the resulting intersection; conjugate symmetry yields a variety inside $M$.

## Expansion

Attach polarization of the real-analytic defining function and the passage from a regular parametrized patch to all local branches of an arbitrary germ in the proof of Theorem 6.8.5, p. 201.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.8, Theorem 6.8.5 and proof, p. 201; the complexified defining function and Segre representatives are described on pp. 198–199; germ containment is defined in Definition 6.1.3 and the discussion on p. 168.
