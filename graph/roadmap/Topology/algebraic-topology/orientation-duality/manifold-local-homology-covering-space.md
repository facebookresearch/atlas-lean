# The space $M_R$ of local homology classes of a manifold, with its projection to $M$

Let $R$ be a commutative ring with identity. Let $n \ge 0$ and let $M$ be an $n$-manifold in the sense of the source: a Hausdorff space in which every point has an open neighbourhood homeomorphic to $\mathbb{R}^n$. For $A \subseteq M$ write $H_i(M \mid A; R)$ for the relative singular homology $H_i(M, M \setminus A; R)$, and $H_i(M \mid x; R)$ when $A = \{x\}$. For $A \subseteq A'$, the inclusion of pairs $(M, M \setminus A') \to (M, M \setminus A)$ induces the *restriction* $H_i(M \mid A'; R) \to H_i(M \mid A; R)$. An *open ball in a chart* of $M$ is a subset $B \subseteq M$ for which there are an open set $U \subseteq M$ containing $B$ and a homeomorphism $h\colon U \to \mathbb{R}^n$ such that $h(B)$ is an open ball of finite radius for the Euclidean metric.

As a set, $M_R$ consists of the classes $\alpha_x \in H_n(M \mid x; R)$ for all $x \in M$, the groups for distinct points being taken disjoint; formally its elements are the pairs $(x, \alpha_x)$ with $x \in M$ and $\alpha_x \in H_n(M \mid x; R)$. The projection $p\colon M_R \to M$ sends $\alpha_x$ to $x$. For an open ball $B$ in a chart of $M$ and a class $\alpha_B \in H_n(M \mid B; R)$, let $U(\alpha_B) \subseteq M_R$ be the set of the images of $\alpha_B$ under the restrictions $H_n(M \mid B; R) \to H_n(M \mid x; R)$ for $x \in B$. The space $M_R$ carries the coarsest topology in which every such set $U(\alpha_B)$ is open. For $R = \mathbb{Z}$ it is written $M_{\mathbb{Z}}$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Hausdorff space](../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Homeomorphism](../../topological-spaces/homeomorphism.md)
- [Open ball in a pseudometric space](../../metric-spaces/metric-open-ball.md)
- [Relative singular homology $H_n(X, A; G)$ of a pair of spaces with coefficients in an abelian group $G$: the homology of the chain complex $(C_n(X)/C_n(A)) \otimes G$](../homology-cohomology/singular-homology-theory/singular-homology/relative-homology-with-coefficients.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](../homology-cohomology/singular-homology-theory/singular-homology/relative-homology-induced-homomorphism.md)
- [Topological space](../../topological-spaces/topological-space.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), [§3.3, the covering spaces of local homology classes, with integer and then general coefficients, p. 235](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=244).
