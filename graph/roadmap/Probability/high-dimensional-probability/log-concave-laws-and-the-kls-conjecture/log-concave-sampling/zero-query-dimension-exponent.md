# Claimed zero dimension exponent for log-concave sampling

OpenAI's preprint of 26 September 2026 is cited for the following claim (Theorem 1.1). The source is a preprint; no published version is listed.

Let $Q(d)$ denote the least worst-case budget for exact value-and-gradient queries in dimension $d$. The budget bounds the number of queries on each execution. A single measurable adaptive sampler in that dimension must work for every admissible potential, with total variation error at most $1/10$ on the full output law (the supremum over measurable events).

Call a real $\gamma\ge 0$ admissible if, for every $\eta>0$, there is a dimension $d_0$ such that $Q(d)\le d^{\gamma+\eta}$ for every integer $d\ge d_0$. The claim is that the query budget grows without bound while its optimal dimension exponent is zero:

$$
\gamma_* := \inf\{\gamma\ge 0 : \gamma\text{ is admissible}\}=0.
$$

## Depends on

- [Adaptive value-and-gradient sampling of a normalized Gibbs law](first-order-sampling-model.md)

## Proof depends on

- [Claimed subpolynomial upper bound for log-concave sampling](subpolynomial-query-upper-bound.md)
- [Claimed logarithmic lower bound for log-concave sampling](logarithmic-query-lower-bound.md)

## Sources

- OpenAI, [*Subpolynomial query complexity for well-conditioned log-concave sampling*, §1.1, Theorem 1.1, pp. 1–2](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026/article.pdf#page=2).
- OpenAI, [definitions of `ExponentBound` and `gammaStar`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/LogConcave/Model.lean#L67-L83); [`source_exponent_zero`, `source_gammaStar_zero` and `exact_source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/LogConcave/Main.lean#L54-L74).
- OpenAI, [scope of the formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/139.md#L7-L15) and [comparator configuration for `OAI.LogConcaveSampling.exact_source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LogConcaveQuery.json).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
