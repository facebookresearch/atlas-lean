# Claimed logarithmic lower bound for log-concave sampling

OpenAI's preprint of 26 September 2026 is cited for the following claim (Theorem 9.1). The source is a preprint; no published version is listed.

There are an absolute constant $c>0$ and an integer $d_0\ge 2$ such that the worst-case value-and-gradient query complexity satisfies

$$
Q(d)\ge c\log d\qquad(d\ge d_0),
$$

where $\log$ is the natural logarithm. The sampler may use private randomness and choose queries adaptively, but a budget $q$ must hold on every run. With $q<c\log d$, no such sampler in dimension $d\ge d_0$ can keep its output law within $1/10$ of the target in total variation for every admissible potential.

The preprint claims this lower bound even for quadratics $V(x)=x^{\mathsf T}Ax/2$ with $A$ symmetric and $I\preceq A\preceq 2I$. The gradient reply is $Ax$, so the value reply reveals nothing further. The target is the Gaussian law with mean zero and covariance $A^{-1}$. The error criterion compares the probabilities of all measurable events, not just the moments of the output.

## Depends on

- [Adaptive value-and-gradient sampling of a normalized Gibbs law](first-order-sampling-model.md)

## Proof depends on

- [Statement on positivity and finiteness of the Gibbs partition function](gibbs-partition-positive-finite.md)

## Sources

- OpenAI, [*Subpolynomial query complexity for well-conditioned log-concave sampling*, Theorem 9.1 and its quadratic oracle reduction, p. 48](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026/article.pdf#page=48).
- OpenAI, [`LowerBound.source_logarithmic_lower`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/LogConcave/LowerBounds/HardEigenOutput.lean#L364-L381), the second clause of the [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LogConcaveQuery.lean#L63-L86).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
