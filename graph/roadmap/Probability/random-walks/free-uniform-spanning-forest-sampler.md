# Graph-uniform sampler construction for the free uniform spanning forest

The construction of a Boolean edge sampler from independent uniform vertex labels has to be Borel jointly in the graph code, labels, and queried edge. It must commute with every relabelling, including for label inputs where some keys coincide, and yield the free spanning-forest cylinder law on each connected locally finite graph on $\mathbb N$.

## Depends on

- [Free uniform spanning forest factor rule](free-spanning-forests/free-spanning-forest-cylinder-law.md)
- [Existence and uniqueness of the free uniform spanning forest law](free-uniform-spanning-forest-law.md)

## Expansion

Separate the graph-uniform noise construction, the Borel and relabelling properties of the posterior drift and assembled rule, and the sampling-law statement. The relevant source locators are Lemma 5.1 and §5.2 of the manuscript, and `rule_borel`, `rule_equivariant`, `sample_hasLaw` and `worksOnGraph` in the named formal construction. The graph and label domains, including the handling of tied labels, belong in the statements of those prerequisites.

## Remarks

[Claimed construction: `OAI.Problem336.FinalFactor`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/SpanningForest/FinalFactor.lean#L19-L54).

## Sources

- OpenAI, [*The free uniform spanning forest is a factor of IID*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026.pdf), unrefereed preprint, 25 September 2026, Lemma 5.1 and §5.2, pp. 13–15, and the proof of Theorem 1.1, p. 15.
