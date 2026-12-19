# An ordered partition of unity from mollified rational balls

Let $U\subseteq\mathbb R^n$ be nonempty and open, $n\ge1$, and let $(U_\alpha)_{\alpha\in I}$ be any open cover of $U$. Enumerate all the closed balls $\overline B(c_i,r_i)$ with $c_i\in U\cap\mathbb Q^n$, $r_i\in\mathbb Q$, $0<r_i<1$, and $\overline B(c_i,r_i)\subseteq U\cap U_\alpha$ for some $\alpha$. Write $B(c,r)$ for an open ball. With the standard nonnegative mass-one mollifier $\eta_\delta(x)=\delta^{-n}\eta(x/\delta)$, set

$$
g_i=\eta_{r_i/4}*\mathbf 1_{B(c_i,3r_i/4)},\qquad
\varphi_i=g_i\prod_{j<i}(1-g_j)\qquad (i=1,2,\ldots).
$$

The empty product is one. These $\varphi_i$ form a nonnegative smooth partition of unity on $U$. The **closed support** of each $\varphi_i$ is contained in $\overline B(c_i,r_i)$, hence is compact and subordinate to one cover member. More precisely, every compact $K\subset U$ has an open neighborhood $V\subseteq U$ and an index $N$ such that on $V$

$$
\sum_{i=1}^{N}\varphi_i=1,\qquad \varphi_j=0\quad(j>N).
$$

Local finiteness thus holds for the closed supports on $U$, not merely for the values at each point.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Test function on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Standard Friedrichs mollifier on Euclidean space](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)

## Proof sketch

The open half-balls $B(c_i,r_i/2)$ cover $U$. Indeed, for any $x\in U$ take $B(x,2s)\subset U\cap U_\alpha$, choose rational $0<r<\min(s,1)$ and $c\in\mathbb Q^n$ with $|x-c|<r/2$. Then $x\in B(c,r/2)$ and $\overline B(c,r)\subset B(x,2s)$. The eligible pairs are countable even if the original cover is not.

Each convolution is smooth: integrate the translated mollifier over the fixed finite-volume ball, differentiating its smooth, bounded derivatives under the integral. Nonnegativity and mass one give $0\le g_i\le1$. If $x\in B(c_i,r_i/2)$ then $B(x,r_i/4)\subset B(c_i,3r_i/4)$, so $g_i(x)=1$. If $|x-c_i|\ge r_i$, these two open integration balls are disjoint, so $g_i(x)=0$. This proves containment of the closed support in the **closed** outer ball.

Put $P_0=1$ and $P_k=\prod_{j=1}^k(1-g_j)$. Then $\varphi_k=P_{k-1}-P_k$ and $\sum_{i=1}^k\varphi_i=1-P_k$. Cover $K$ by finitely many of the open half-balls and take $N$ at least their largest index. On their union $V$, some $g_i$ with $i\le N$ equals one, so $P_N=0$ and every later product retains a zero factor. All later terms vanish identically on $V$, and their closed supports therefore miss $V$. This gives the neighborhood assertion; taking $K=\{x\}$ gives the sum and local finiteness at every $x\in U$.

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for the convolution with a ball indicator, integrate over the fixed three-quarter ball. Difference quotients of each derivative of the translated kernel are bounded there by the supremum of the next derivative. The ball has finite measure, so differentiation passes under the integral at every order.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): finitely many open half-balls cover the compact set. Take the largest of their indices; on their union the corresponding initial product is zero and all later terms vanish on an open neighborhood. For an empty compact set the assertion is vacuous.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§3.7, Theorem 3.29, rational-ball refinement, p. 82](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=85); [cutoffs and ordered products, p. 83](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=86); [finite-prefix argument near a compact set, p. 84](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=87).
- For the smoothing step invoked in the proof, see Kinnunen, [Theorem 3.21, p. 73](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=76). The rational-center refinement uses [density of rational scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Order/Archimedean.lean#L31-L35) coordinatewise, by [density of a product map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/NhdsWithin.lean#L438-L442).
- Pinned Mathlib also gives [smoothness of convolution with a smooth compactly supported left factor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Convolution.lean#L427-L431). Its [ordered-product formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/PartitionOfUnity.lean#L575-L582) assumes a [bump covering with locally finite input supports](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/PartitionOfUnity.lean#L127-L137); it is a variant, not an implementation of this construction.

## Related topics

- [Existence of smooth partitions of unity](partition-of-unity-existence.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../../../Analysis/distributions/test-function-partition-of-unity.md)
