# Matching covariance rank controls the active face directions

Let $G$ be a finite loopless multigraph with an even number of vertices, and let $p$ be an entropy-maximizing perfect-matching law with edge marginals $x$. Write $S=\{e:x_e>0\}$, using distinct coordinates for parallel edges. Let $T_x\subseteq\mathbb R^S$ be the space of directions that, after extension by zero, preserve the vertex sums and the odd-cut sums that equal one at $x$. Set $b_M(e)=(\mathbf 1_{e\in M}-x_e)/\sqrt{x_e}$ for $e\in S$, and $C=\sum_M p(M)b_M b_M^{\mathsf T}$. Then

$$
|S|\le \dim(\mathbb R^S/T_x)+\operatorname{rank}_{\mathbb R} C.
$$

There is no assumption that $x$ maximizes a deficit. If $S$ is empty both sides are zero.

## Depends on

- [An entropy-maximizing law at fixed matching marginals](../matching-entropy/maximizing-law.md)
- [Normalized matching covariance](../matching-entropy/covariance-trace.md)

## Proof depends on

- [Edmonds' perfect matching polytope theorem](../perfect-matching-polytope-eq.md), in its labelled multigraph form.

## Proof outline

For a direction $d\in T_x$ extended by zero, the two perturbations $x\pm td$ preserve the degree sums, the tight odd-cut sums and the zero coordinates. For sufficiently small positive $t$ they preserve all other inequalities too, since there are finitely many and each has positive slack. Thus Edmonds' characterization gives feasible laws at both perturbed marginals. In the labelled version, one applies the simple-graph theorem after summing parallel weights, then chooses the original labels in proportion to their weights for each selected pair of positive aggregate weight.

The average of the two perturbed laws has marginals $x$. Its support is contained in that of $p$: if it assigned mass to a matching absent from $p$, mixing a small amount of it into $p$ would gain an entropy term of order $t\log(1/t)$ at that matching, while changes at the positive coordinates of $p$ are only of order $t$. This contradicts entropy maximality. Hence each perturbed law is supported on the support of $p$.

Taking the mean of $b_M$ under the law at $x+td$ gives the vector with coordinates $td_e/\sqrt{x_e}$. Normalization by $\sqrt{x_e}$ is injective on $T_x$, and the covariance rank equals the dimension of the span of $b_M$ for matchings of positive law mass. Rank-nullity for the quotient by $T_x$ gives the stated form.

## Sources

- OpenAI, [active direction space and quotient codimension](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/Face.lean#L47-L68); [midpoint support and normalized face directions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/MatchingCovariance.lean#L30-L89); [support of entropy maximizers](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/Optimizer.lean#L27-L89); [`matching_covariance_rank_face`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/SeparableCovariance.lean#L30-L54), used by the checked lower bound.
- OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, [Lemmas 2.3 and 3.2](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf) (unrefereed manuscript).
