# Pointwise upper bound for perfect-matching entropy

Let $G$ be a finite loopless multigraph with labelled edges, and let $x$ lie in the convex hull of its perfect-matching indicator vectors. Put $F(z)=-\sum_e z_e\log z_e$ for $z\in[0,1]^E$. Write $H(x)$ for the supremum of $-\sum_M p(M)\log p(M)$ over probability laws on perfect matchings with marginals $x$. With natural logarithms and $0\log 0=0$,

$$
H(x)\le F(x).
$$

The claim includes the boundary of the polytope and uses one coordinate per edge label, even for parallel edges. It needs no positive lower bound on the number of vertices: on the empty graph both sides are zero.

## Depends on

- [An entropy-maximizing law at fixed matching marginals](../matching-entropy/maximizing-law.md), for $H$ and the law fiber.

## Proof depends on

- [Support of perfect-matching product weights](product-support.md)
- [Total mass of perfect-matching product weights](product-mass.md)
- [Log-sum inequality](../../../../InformationTheory/information-inequalities/sum-mul-log-sum-div-sum-le-sum-mul-log-d.md)

## Proof outline

For each feasible law $p$, put $q_x(M)=\prod_{e\in M}x_e$. On the support of $p$, the log-sum inequality applies to $p$ and $q_x$, with the latter's mass at most one. Therefore the entropy of $p$ is at most its cross-entropy against $q_x$. Expanding the logarithm of the product and summing first over the matchings containing each edge gives $F(x)$. In this calculation an edge with $x_e=0$ never occurs on the support of $p$, so no logarithm of zero is used there. Take the supremum over $p$.

## Sources

- OpenAI, [`matching_entropy_le_F` and `refined_upper`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/RefinedVariation.lean#L450-L485); [`entropy_le_subprob_crossEntropy`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/EntropyUpper.lean#L14-L27). The upper comparison is the second conjunct of the independently checked [`pointwise_entropy`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/MatchingEntropy/Pointwise.lean#L18-L24); `refined_upper` itself gives the form stated above without a vertex-count restriction.
