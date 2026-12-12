# Depth-five homogeneous upper bound for iterated matrix multiplication

Over every field $K$ and for every $n \ge 2$, there is a [depth-five circuit](depth-five-circuits-for-iterated-matrix-multiplication.md) over $K$ computing $\mathrm{IMM}_n$ of size at most $B(n) = 2n^3 + r n^2 + r n^{t+1} + n^{r-1} + 1$, where $t = \lceil \sqrt n \rceil$ and $r = \lceil n/t \rceil$, and $B(n) \le n^{\sqrt n + 4}$.

## Depends on

- [Depth-five circuits for iterated matrix multiplication](depth-five-circuits-for-iterated-matrix-multiplication.md)

## Proof depends on

- [Block depth-five circuits for iterated matrix multiplication](block-depth-five-circuits-for-iterated-matrix-multiplication.md)
- [The block gate count is at most n^(√n + 4)](the-block-gate-count-is-at-most-n-to-the-sqrt-n-plus-4.md)

## Sources

- OpenAI, [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DepthFive.lean#L118-L131), its third conjunct, and [its definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DepthFive.lean); the proof [`OAI.Problem335.all_field_depth_five_upper_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/DepthFive/Bounds.lean#L25-L29), at commit `3344da59991e` of the openai/math repository. The development has no `sorry` and no axioms of its own, and its Comparator configuration [`ComparatorChallenges/DepthFive.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DepthFive.json) checks `OAI.Problem335.main` against the challenge statement with the axioms `propext`, `Quot.sound` and `Classical.choice` only; the repository's [Comparator instructions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/README.md) describe the check.
