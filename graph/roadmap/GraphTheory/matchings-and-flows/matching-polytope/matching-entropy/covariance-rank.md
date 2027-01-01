# A face-codimension lower bound on covariance rank

The following is claimed in the openai/math matching-entropy formal development (revision 3344da59).

Let $G$ be a finite loopless multigraph on $2m$ vertices, with $m$ a nonnegative integer. Fix feasible labelled edge marginals $x$ and a probability law $p$ of maximum entropy among the perfect-matching laws with those marginals. Let $s$ be the number of labels with $x_e>0$, and let $C$ be the covariance of the indicators centered at $x_e$ and divided by $\sqrt{x_e}$ on those labels. Then

$$
s\le 4m+\operatorname{rank}C.
$$

In particular, the lower bound $s-4m$ is on the rank over the reals. The marginal $x$ need not maximize any function on the polytope.

## Depends on

- [An entropy-maximizing law at fixed matching marginals](maximizing-law.md)
- [Positive semidefiniteness and trace of the normalized matching covariance](covariance-trace.md)

## Sources

- [The active face space](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Face.lean#L57-L95) and [its coarse codimension bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Face.lean#L236-L249).
- [Midpoint support and normalized face directions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/MatchingCovariance.lean#L34-L98); [rank of a weighted Gram matrix](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Covariance.lean#L74-L108); [`matching_covariance_rank`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/MatchingCovariance.lean#L106-L132).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
