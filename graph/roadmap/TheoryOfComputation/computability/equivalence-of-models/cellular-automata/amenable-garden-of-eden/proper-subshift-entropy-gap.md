# Proper nonempty subshifts have an entropy gap

Let $G$ be a countable group with a right Følner sequence $\mathcal F=(F_n)$, let $A$ be a finite nonempty alphabet, and let $X\subsetneq A^G$ be a nonempty [subshift](../group-foundations/subshifts-on-groups.md). Then

$$
h_{\mathcal F}(X)<\log|A|.
$$


## Proof sketch

Choose $y\notin X$. Closedness and the cylinder basis give a finite set $E$ with $y|_E\notin X_E$. Since $X$ is nonempty, $E$ is nonempty; since $X$ is a proper nonempty subset of $A^G$, $|A|\ge2$. Shift invariance translates this missing pattern to every $tE$. Choose an $E$-tiling and apply the missing-pattern entropy gap.

## Depends on

- [Subshifts over monoids and groups](../group-foundations/subshifts-on-groups.md)
- [Pattern entropy along a Følner sequence](pattern-entropy.md)

## Proof depends on

- [Finite patterns and cylinders](../group-foundations/finite-patterns-and-cylinders.md)
- [Product topology](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Existence of $E$-tilings](../../../../../Geometry/geometric-group-theory/amenable-groups/group-tilings/existence-of-separated-coverings.md)
- [A missing pattern on each tile forces an entropy gap](missing-pattern-entropy-gap.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Corollary 5.17 and the proof of Theorem 5.18, implication (b) to (a).
