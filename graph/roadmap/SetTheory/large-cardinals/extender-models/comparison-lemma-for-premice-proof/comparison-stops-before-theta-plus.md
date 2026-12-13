# Comparison of premice stops before θ⁺

In the comparison of two $k$-sound premice $\mathcal M$ and $\mathcal N$ of cardinality at most $\theta$, by iterating away the least disagreement according to $(k, \theta^+ + 1)$-iteration strategies $\Sigma$ and $\Gamma$ (as on [the incompatibility step](comparison-extenders-pairwise-incompatible.md)), there is a stage $\alpha < \theta^+$ at which the last model of the tree on $\mathcal M$ is an initial segment of the last model of the tree on $\mathcal N$, or the reverse.

**Proof.** If the process ran through all $\theta^+$ stages, both trees would have length $\theta^+ + 1$. Take an elementary substructure $X$ of a large $V_\eta$ of size $\theta$ containing both trees, with $X \cap \theta^+$ transitive, and let $\pi$ be the inverse of its transitive collapse, with critical point $\alpha = X \cap \theta^+$. Then $\alpha$ lies on both main branches, which do not drop above some stage below $\alpha$, and both branch embeddings from stage $\alpha$ to $\theta^+$ are restrictions of $\pi$. They therefore agree on the common subsets of $\alpha$. Since generators are not moved along the branches of an iteration tree, the extenders applied at $\alpha$ on the two branches measure the same sets below the smaller of their supports, so they are compatible, against the incompatibility step.

## Depends on

- [Extenders used in a comparison of premice are pairwise incompatible](comparison-extenders-pairwise-incompatible.md), for the comparison process
- [Iteration trees and iteration strategies for premice](../iteration-trees-and-iteration-strategies.md)

## Proof depends on

- [Extenders used in a comparison of premice are pairwise incompatible](comparison-extenders-pairwise-incompatible.md)
- [Extenders and their ultrapowers](../extender-over-a-transitive-model.md), for the relation between an extender and its ultrapower embedding
- [Mostowski collapse of an extensional set](../../../axiomatic-set-theory/transitive-models-and-absoluteness/mostowski-collapse.md), for the transitive collapse of $X$

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*, author's preprint dated October 26, 2006](https://math.berkeley.edu/~steel/papers/steel1.pdf): §3.2, the Claim in the proof of Theorem 3.11 with its proof (pp. 28–30), including the reflection argument (p. 29) and the remark that generators are not moved along the branches of an iteration tree (p. 30). Published in M. Foreman and A. Kanamori (eds.), *Handbook of Set Theory*, Springer, 2010, pp. 1595–1684, [doi:10.1007/978-1-4020-5764-9_20](https://doi.org/10.1007/978-1-4020-5764-9_20); numbering and pages were checked in the preprint only.
