# Weak and almost-everywhere convergence imply strong convergence at lower exponents

Let $A\subseteq\mathbb R^n$ be Lebesgue measurable with $|A|<\infty$, and let $1<p<\infty$. Suppose that $f_j$ and $f$ belong to real $L^p(A)$, that $f_j\rightharpoonup f$ in $L^p(A)$, and that $f_j(x)\to f(x)$ for almost every $x\in A$. Then for each $1<q<p$,

$$
 \lim_{j\to\infty}\|f_j-f\|_{L^q(A)}=0.
$$

## Depends on

- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Almost everywhere](../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Triangle inequality for the $L^p$ seminorm](../triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [Weakly convergent sequences are norm-bounded](../../../Analysis/banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/bdd-above-norm-range-of-forall-tendsto.md): the input norms have a common bound $M$.
- [Weak lower semicontinuity of the norm](../../../Analysis/banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md): the norm of the weak limit is also at most $M$.
- [Layer-cake formula for powers](../../integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): for $h_j=|f_j-f|$ on $A$ and $k>0$, the integral of $h_j^q$ on $\{h_j>k\}$ equals $k^q|\{h_j>k\}|+q\int_k^\infty t^{q-1}|\{h_j>t\}|\,dt$. The first term accounts for heights below the cutoff on that same set.
- [Markov's inequality](../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md): applying the inequality to $h_j^p$ gives $|\{h_j>t\}|\le (2M)^p/t^p$; both terms in the tail therefore tend to zero uniformly in $j$ as $k\to\infty$.
- [Dominated convergence theorem along a countably generated filter](../../integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for each fixed $k$, the integrand $h_j^q\mathbf 1_{\{h_j\le k\}}$ tends almost everywhere to zero and is bounded by the integrable constant $k^q$ on $A$.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§5.4, Theorem 5.29, pp. 142–143](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=145), including the [distribution bound and truncated dominated-convergence step, p. 143](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=146); [§2.2, Lemma 2.20, p. 44](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=47) (Cavalieri’s principle for powers).

## Related topics

- [Bounded almost everywhere convergent sequences in $L^p$, $1 < p < \infty$, converge weakly](bounded-almost-everywhere-convergent-sequences/tendsto-integral-mul-of-ae-tendsto-of-e.md)
