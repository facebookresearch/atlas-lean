# A smooth real hypersurface need not admit fixed neighborhoods for contained germs

Let $n\ge2$ and choose a smooth $g:\mathbb R\to\mathbb R$ that vanishes on $[-1,1]$ and is positive outside it. In $\mathbb C^{n-1}\times\mathbb C$ consider the smooth real hypersurface

$$M=\{(z,w):\operatorname{Im}w=g(\|z\|^2+(\operatorname{Re}w)^2)\}.$$

Let $p=(0,1)$. For $0<s<1$ put $q_s=(0,s)$. Near $q_s$ the complex hyperplane $w=s$ lies in $M$, but its slice in $M$ is only $w=s$, $\|z\|^2\le 1-s^2$, and this slice does not extend to a larger complex subvariety inside $M$. As $s\uparrow1$ the diameters of these slices tend to zero. Hence no open neighborhood $U$ of $p$ has the following property: for every $q\in M\cap U$ and every complex analytic subvariety germ $(X,q)$ contained in $(M,q)$, there is a complex analytic subvariety $Y$ of $U$ with $Y\subseteq M$ and $(X,q)\subseteq(Y,q)$. Here a complex analytic subvariety of $U$ is, near every point of $U$, a common zero set of holomorphic functions, and germ containment means containment after shrinking representatives around the base point.

## Depends on

- [Continuous differentiability on a set](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Local defining function](../../../curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Zero Set](../../../../../Analysis/complex-analysis/several-complex-variables/analytic-nullstellensatz/zero-set.md)

## Proof depends on

- [Identity theorem for holomorphic maps](../identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): a relatively closed analytic subvariety in a fixed neighborhood containing the hyperplane germ must keep containing the connected piece of the hyperplane through that germ, by restricting its local equations to the hyperplane. For $s$ close to one that piece extends beyond the displayed slice.

## Related topics

- [A fixed neighborhood for complex variety germs in a real-analytic hypersurface](fixed-neighborhood-for-contained-varieties.md): this example drops real analyticity from the fixed-neighborhood statement, not compactness from the separate exclusion theorem.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.8, Example 6.8.7, p. 202. The graph is the smooth, not necessarily compact, counterexample to Theorem 6.8.5; the subsequent exercise on compact smooth hypersurfaces is separate.
