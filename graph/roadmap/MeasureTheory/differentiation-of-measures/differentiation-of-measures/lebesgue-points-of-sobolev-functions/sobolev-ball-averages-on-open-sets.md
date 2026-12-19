# Sobolev ball averages on open sets

Let $n\ge 1$, let $\Omega\subseteq\mathbb R^n$ be open and let $u\in W^{1,p}(\Omega)$ be real, with $1<p<\infty$. Use the inhomogeneous Sobolev capacity $\operatorname{cap}_p$ computed in all of $\mathbb R^n$, not a capacity relative to $\Omega$.

There is a set $N\subseteq\Omega$ of $p$-capacity zero such that for every $x\in\Omega\setminus N$ both limits below hold. Here $B(x,r)$ is the open Euclidean ball, $|B(x,r)|$ is its Lebesgue volume, and only radii $r>0$ with $B(x,r)\subseteq\Omega$ are used.

$$
u^*(x)=\lim_{r\downarrow 0}\frac{1}{|B(x,r)|}\int_{B(x,r)}u(y)\,dy\in\mathbb R,
$$

$$
\lim_{r\downarrow 0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|u(y)-u^*(x)|\,dy=0.
$$

Every extension of $u^*$ to $\Omega$ agrees with $u$ Lebesgue-almost everywhere in $\Omega$ and is $p$-quasicontinuous there: for each $\varepsilon>0$ there is an open set $G\subseteq\Omega$ with $\operatorname{cap}_p(G)<\varepsilon$ such that the restriction to $\Omega\setminus G$ is finite and continuous in the subspace topology. There is no boundary assertion.

## Depends on

- [Euclidean space](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Sobolev class on an open set](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Inhomogeneous Sobolev capacity](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md)
- [Quasieverywhere with respect to Sobolev capacity](../../../../Analysis/potential-theory/quasicontinuity-of-sobolev-functions/quasieverywhere-with-respect-to-sobolev-capacity.md)
- [Sobolev quasicontinuity](../../../../Analysis/potential-theory/quasicontinuity-of-sobolev-functions/sobolev-quasicontinuity.md): the restriction here is taken within $\Omega$.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Spatial mean](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Sobolev ball averages on Euclidean space](sobolev-ball-averages-on-euclidean-space.md)
- [A choice of compact exhaustion](compact-exhaustion.md)
- [Interior cutoff for Sobolev functions](interior-cutoff-for-sobolev-functions.md)
- [Sobolev capacity is an outer measure](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/sobolev-capacity-is-an-outer-measure.md)
- [Outer regularity of Sobolev capacity](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/outer-regularity-of-sobolev-capacity.md)
- [Lebesgue outer measure is bounded by Sobolev capacity](../../../../Analysis/potential-theory/capacity-and-asymmetry/inhomogeneous-sobolev-capacity-balls-and-points/lebesgue-outer-measure-and-sobolev-capacity.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§4.4, Remark 4.32(1), p. 114](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=117), applying [Theorem 4.31, pp. 111–114](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=114) locally. See [Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95) and [Definition 4.23 and Remark 4.24, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110) for the capacity and continuity conventions.
- Kinnunen, same edition, [§1.8, beginning of the proof of Theorem 1.21, p. 19](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=22) for interior exhaustion and [§2.6, beginning of the proof of Theorem 2.36, p. 56](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=59) for the cutoff reduction. Remark 4.32(1) states locality without detailing the reduction.
