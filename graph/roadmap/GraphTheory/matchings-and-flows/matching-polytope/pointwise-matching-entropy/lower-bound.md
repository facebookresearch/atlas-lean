# Refined pointwise lower bound for perfect-matching entropy

Let $m\ge 1$ be an integer and $G$ a finite loopless multigraph on $2m$ vertices with at least one perfect matching. For any $x$ in the convex hull of its perfect-matching indicators, let $H(x)$ be the supremum of Shannon entropy over probability laws on perfect matchings with edge marginals $x$. For $z\in[0,1]^E$ put $F(z)=-\sum_e z_e\log z_e$, using natural logarithms and $0\log 0=0$; $1-x$ is coordinatewise. Then

$$
F(x)-(2-2/m)F(1-x)\le H(x).
$$

This holds on the whole polytope, including its boundary, and distinct parallel edges have distinct coordinates. For $m=1$ each matching is a single edge label, so its law is the marginal vector itself and the lower comparison is an equality.

## Depends on

- [An entropy-maximizing law at fixed matching marginals](../matching-entropy/maximizing-law.md), for $H$ and the law fiber.

## Proof depends on

- [Lower semicontinuity of matching entropy at the boundary](../matching-entropy/boundary-semicontinuity.md)
- [Sharp active-face codimension bound](active-face-codimension.md)
- [Matching covariance rank controls the active face directions](covariance-rank-face.md)
- [Weighted second variation at a deficit maximizer](weighted-second-variation.md)
- [Weighted trace bound on matrix rank](weighted-trace-rank.md)

## Proof outline

Fix $\kappa>2-2/m$. The deficit $F-\kappa F(1-\cdot)-H$ is upper semicontinuous on the nonempty compact polytope, so it attains its maximum. If a maximizing marginal has no forced edge, the weighted second variation and trace bound give $\operatorname{rank} C\le |S|-(\kappa+1)m$, since $C_{ee}=1-x_e$ on $S$ and $\sum_e x_e=m$. The active-face bounds give $|S|-3m+2\le\operatorname{rank} C$, contrary to the strict choice of $\kappa$.

Thus some edge has marginal one at the maximizer. Remove its endpoints and their incident edges. The other removed coordinates are zero, so neither coordinate entropy changes. An entropy-maximizing law on the reduced matching fiber lifts injectively by adjoining the forced edge. Induct at the same coefficient, which satisfies the strict inequality at every smaller positive order (the graph with no vertices is the zero-entropy base case). This bounds the maximum deficit by zero, hence bounds it everywhere. Finally let $\kappa$ decrease to $2-2/m$.

## Sources

- OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, [Theorem 1.1 and Section 3](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf) (unrefereed manuscript); [attainment of the deficit maximum](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/RefinedVariation.lean#L146-L158), and [forced-edge induction and coefficient limit](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/RefinedVariation.lean#L218-L332).
- The lower comparison is the first conjunct of the independently checked [`pointwise_entropy`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/MatchingEntropy/Pointwise.lean#L18-L24).
