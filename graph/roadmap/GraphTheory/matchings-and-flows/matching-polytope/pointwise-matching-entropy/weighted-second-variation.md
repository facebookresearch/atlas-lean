# Weighted second variation at a matching-entropy deficit maximizer

On the labelled perfect-matching polytope $P$ of a finite loopless multigraph, put $F(z)=-\sum_e z_e\log z_e$ and let $H(y)$ be the maximum law entropy at $y\in P$, with natural logarithms and $0\log 0=0$. Fix a real $\kappa$. Suppose $x\in P$ maximizes $F(y)-\kappa F(1-y)-H(y)$ over $y\in P$. For any entropy-maximizing law $p$ with marginals $x$, form $C=\sum_M p(M)b_M b_M^{\mathsf T}$, with $b_M(e)=(\mathbf 1_{e\in M}-x_e)/\sqrt{x_e}$ on $S=\{e:x_e>0\}$. For every $u\in\mathbb R^S$,

$$
u^{\mathsf T}Cu\le \sum_{e\in S}\left(1-\kappa\frac{x_e}{1-x_e}\right)((Cu)_e)^2.
$$

At $x_e=1$ the quotient is taken as zero (the entire summand vanishes because this coordinate of $b_M$ is zero on the support of $p$). Zero marginals are not indexed by $C$. Parallel edges are separate coordinates throughout.

## Depends on

- [An entropy-maximizing law at fixed matching marginals](../matching-entropy/maximizing-law.md)
- [Normalized matching covariance](../matching-entropy/covariance-trace.md)

## Proof outline

Use a centered linear score on matchings to perturb the law along a line. The perturbation keeps zero and forced marginal coordinates fixed, and the entropy bound obtained by exponential tilting gives a second-derivative test at the maximizer. Substituting the covariance action for the first-order marginal change gives the displayed inequality.

## Sources

- OpenAI, [`matching_objective_second_variation` and `matching_objective_covariance`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/RefinedVariation.lean#L90-L214), used by the checked lower bound.
