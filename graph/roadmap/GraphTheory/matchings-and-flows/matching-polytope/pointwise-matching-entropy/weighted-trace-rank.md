# A weighted trace bound on positive semidefinite matrix rank

Let $I$ be a finite index set, $C$ a real symmetric positive semidefinite matrix indexed by $I$, and $w\in\mathbb R^I$, with no sign restriction on $w$. If every real vector $u$ indexed by $I$ satisfies

$$
u^{\mathsf T}Cu\le\sum_{i\in I}w_i((Cu)_i)^2,
$$

then

$$
\operatorname{rank}_{\mathbb R} C\le\sum_{i\in I}w_i C_{ii}.
$$

The comparison takes place in the reals. The empty index set gives zero on both sides.

## Proof outline

Test the inequality on each unit eigenvector with positive eigenvalue and divide by that eigenvalue. Sum over the positive eigenvalues, counted with multiplicity, and expand each diagonal entry using the orthonormal eigenbasis.

## Sources

- OpenAI, [`spectral_diagonal` and `covariance_weighted_rank`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/WeightedSpectrum.lean#L14-L69), used by the checked lower bound.
