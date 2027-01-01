# Loss of maximality beyond a conjugate point

Let $(M,g)$ be a connected, Hausdorff, second-countable smooth spacetime without boundary, of dimension four and signature $(-,+,+,+)$. Fix a future-directed, affinely parametrized causal geodesic $\gamma:I\to M$ and $a\in I$.

A parameter $b>a$ in $I$ is conjugate to $a$ along $\gamma$ if some vector field $J$ along $\gamma$, not identically zero, satisfies

$$
D_t^2J+R(J,\dot\gamma)\dot\gamma=0,\qquad J(a)=J(b)=0.
$$

Here $D_t$ is covariant differentiation along $\gamma$ and $R$ has the sign used in [spacetime Ricci curvature](../lorentzian-geometry-and-causal-structure/ricci.md).

For $p,q\in M$ with $q\in J^+(p)$, the time separation $d(p,q)$ is the supremum in $[0,\infty]$ of the lengths $L(c)=\int\sqrt{-g(\dot c,\dot c)}\,dt$ of future-directed causal curves from $p$ to $q$. Curves here are locally Lipschitz with the indicated tangent condition almost everywhere. A segment maximizes if its length equals the time separation of its endpoints.

**Proposition.** If $b$ is the first parameter after $a$ conjugate to $a$, then for every $s\in I$ with $s>b$,

$$
L(\gamma|_{[a,s]}) < d(\gamma(a),\gamma(s)).
$$

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Future-directed causal vectors](../lorentzian-geometry-and-causal-structure/is-future-causal.md)
- [Geodesic velocity curves](../lorentzian-geometry-and-causal-structure/is-geodesic-velocity-curve-on.md)
- [Curvature convention](../lorentzian-geometry-and-causal-structure/ricci.md)
- [Chronological and causal futures](chronological-and-causal-futures.md)

## Proof depends on

None.

## Sources

- R. Steinbauer, [*The singularity theorems of General Relativity and their low regularity extensions*](https://arxiv.org/abs/2206.05939v2), *Jahresbericht der Deutschen Mathematiker-Vereinigung* 125(2) (2023), 73–119; arXiv:2206.05939v2 (listing read 2026-12-19: final invited review, DOI 10.1365/s13291-022-00263-7), §§2.1–2.2, especially (2.1), (2.7) and footnote 6, and §3.2, (3.1) and Proposition 3.2.
