# The block gate count is at most n^(√n + 4)

For every natural number $n \ge 2$, $B(n) = 2n^3 + r n^2 + r n^{t+1} + n^{r-1} + 1$, where $t = \lceil \sqrt n \rceil$ and $r = \lceil n/t \rceil$, satisfies

$$B(n) \le n^{\sqrt n + 4}.$$

## Sources

- OpenAI, [`OAI.Problem335.upperGateBound_le_rpow`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/DepthFive/UpperBoundArithmetic.lean#L71-L78), with `upperGateBound` in [`OAI/Algebra/DepthFive/Basic.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/DepthFive/Basic.lean#L107-L116), at commit `3344da59991e` of the openai/math repository. The proof of `OAI.Problem335.main` uses this lemma through [`all_field_depth_five_upper_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/DepthFive/Bounds.lean#L25-L29). The development has no `sorry` and no axioms of its own, and its Comparator configuration [`ComparatorChallenges/DepthFive.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DepthFive.json) checks `OAI.Problem335.main` against the challenge statement with the axioms `propext`, `Quot.sound` and `Classical.choice` only; the repository's [Comparator instructions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/README.md) describe the check.
