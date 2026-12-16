# The orientation cover $\widetilde M \to M$ of a manifold

Let $n \ge 0$ and let $M$ be an $n$-manifold in the sense of the source: a Hausdorff space in which every point has an open neighbourhood homeomorphic to $\mathbb{R}^n$. For $A \subseteq M$ write $H_n(M \mid A)$ for the relative singular homology group $H_n(M, M \setminus A)$ with integer coefficients, and $H_n(M \mid x)$ when $A = \{x\}$. For $A \subseteq A'$, the inclusion of pairs $(M, M \setminus A') \to (M, M \setminus A)$ induces the *restriction* $H_n(M \mid A') \to H_n(M \mid A)$. An *open ball in a chart* of $M$ is a subset $B \subseteq M$ for which there are an open set $U \subseteq M$ containing $B$ and a homeomorphism $h\colon U \to \mathbb{R}^n$ such that $h(B)$ is an open ball of finite radius for the Euclidean metric.

As a set, $\widetilde M$ consists of the local orientations $\mu_x$ of $M$ at all points $x \in M$, those at distinct points being taken distinct; formally its elements are the pairs $(x, \mu_x)$ with $\mu_x$ a generator of $H_n(M \mid x)$. The projection $p\colon \widetilde M \to M$ sends $\mu_x$ to $x$. For an open ball $B$ in a chart of $M$ and a generator $\mu_B$ of $H_n(M \mid B)$, let $U(\mu_B) \subseteq \widetilde M$ be the set of the local orientations $\mu_x$ with $x \in B$ that are the image of $\mu_B$ under the restriction $H_n(M \mid B) \to H_n(M \mid x)$. The space $\widetilde M$ carries the coarsest topology in which every such set $U(\mu_B)$ is open.

## Depends on

- [Local orientation of a manifold at a point](../local-orientation.md)
- [Relative singular homology of a pair of spaces](../../homology-cohomology/singular-homology-theory/singular-homology/relative-homology.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](../../homology-cohomology/singular-homology-theory/singular-homology/relative-homology-induced-homomorphism.md)
- [Open ball in a pseudometric space](../../../metric-spaces/metric-open-ball.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [Topological space](../../../topological-spaces/topological-space.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), [§3.3, the orientable two-sheeted covering space, p. 234](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=243).
