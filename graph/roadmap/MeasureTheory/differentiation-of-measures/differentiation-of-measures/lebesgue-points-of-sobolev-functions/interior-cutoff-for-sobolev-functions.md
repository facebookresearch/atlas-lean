# Interior cutoff for Sobolev functions

Let $n\ge 1$ and $1<p<\infty$. Let $\Omega$ be a proper open subset of $\mathbb R^n$ and $V$ an open set whose closure in $\mathbb R^n$ is compact and contained in $\Omega$. For a real $u\in W^{1,p}(\Omega)$ there is a smooth real function $\eta$ with compact support in $\Omega$ and $\eta=1$ on $V$ such that the function

$$
v(y)=\begin{cases}
\eta(y)u(y), & y\in\Omega,\\
0, & y\notin\Omega
\end{cases}
$$

belongs to $W^{1,p}(\mathbb R^n)$. Thus the whole-space function agrees with $u$ on $V$, with Sobolev functions identified up to Lebesgue-almost everywhere equality.

## Depends on

- [Euclidean space](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Test function on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Sobolev class on an open set](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev space on Euclidean space](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Smooth partitions of unity subordinate to a finite open cover](../../../../Analysis/distributions/test-function-partition-of-unity.md): a cutoff equal to one on the interior region.
- [Multi-index Leibniz rule for a smooth compactly supported factor](../../../../Analysis/distributions/distributional-derivatives/higher-order-sobolev-differentiation/multi-index-leibniz-rule-for-a-smooth-compactly-supported-factor.md)
- [Compact interior support gives zero Sobolev boundary values](../../../../Analysis/function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/compact-interior-support-gives-zero-boundary-values.md)
- [Zero extension preserves the Sobolev norm and extends each weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/isometry-of-zero-extension-for-zero-boundary-data.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§2.6, Theorem 2.36, pp. 55–56, first paragraph of the proof](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58): reduction by a cutoff to a compactly supported function on the whole space, here for $u\in W^{1,p}(\Omega)$ and $1<p<\infty$. For compact containment and representatives see [§1.2, p. 5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=8).
- Kinnunen, same edition, [§1.3, Lemma 1.14(4)–(5), p. 9](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=12) and [§1.9, Theorem 1.25 and Lemma 1.27, pp. 22–24](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=25).
