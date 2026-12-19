# Centered section at a boundary point

Let $U,V$ be bounded convex domains in $\mathbb R^n$, and let $u$ be a convex transport potential on $U$ with target $V$. Use the convex extension

$$
\widetilde u(z)=\sup\{\ell(z):\ell\text{ affine},\ \ell\le u\text{ in }U,\ \nabla\ell\in V\}.
$$

For $x\in\partial U$ and $t>0$, a centered section of height $t$ at $x$ is a set

$$
S=\{z\in\mathbb R^n:\widetilde u(z)<\ell(z)+t\},
$$

where $\ell$ is affine, $\ell(x)=\widetilde u(x)$, and the barycenter $|S|^{-1}\int_S z\,dz$ for Lebesgue volume is $x$. The section is not intersected with $U$.

## Depends on

- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Convex and strictly convex functions](../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)
- [Monge's optimal transport problem and Kantorovich relaxation](monge-optimal-transport-problem.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Sources

- S. Chen, J. Liu and X.-J. Wang, [*Global regularity for the Monge-Ampère equation with natural boundary condition*](https://arxiv.org/pdf/1802.07518v3), Ann. of Math. 194 (2021), arXiv:1802.07518v3, §2, pp. 4–5, the centred sub-level set defined before Lemma 2.1 and its use at a boundary point before (2.4) and in Lemma 2.2.
