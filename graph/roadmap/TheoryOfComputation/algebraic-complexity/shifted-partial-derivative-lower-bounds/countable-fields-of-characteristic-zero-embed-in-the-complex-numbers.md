# Countable fields of characteristic zero embed in the complex numbers

Every countable field $K$ of characteristic zero admits a ring homomorphism $K \to \mathbb{C}$, which is injective since $K$ is a field.

## Sources

- OpenAI, [`OAI.Problem335.countable_field_embeds_complex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/DepthFive/ComplexEmbedding.lean#L11-L37), at commit `3344da59991e` of the openai/math repository. The proof of `OAI.Problem335.main` uses this lemma through [`characteristic_zero_depth_five_lower_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/DepthFive/Bounds.lean#L21-L23). The development has no `sorry` and no axioms of its own, and its Comparator configuration [`ComparatorChallenges/DepthFive.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DepthFive.json) checks `OAI.Problem335.main` against the challenge statement with the axioms `propext`, `Quot.sound` and `Classical.choice` only; the repository's [Comparator instructions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/README.md) describe the check.
