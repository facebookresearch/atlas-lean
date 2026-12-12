# The cubic site critical probability is below one

For nearest-neighbor independent Bernoulli site percolation on $\mathbb Z^3$, let $p_c^{\mathrm{site}}$ be the infimum of parameters in $[0,1]$ with a positive probability that the origin's open cluster is infinite. A closed origin has the empty cluster. Then $p_c^{\mathrm{site}}<1$.

## Depends on

- [Cubic bond and site percolation and their origin thresholds](cubic-bond-and-site-laws.md)

## Proof depends on

- [Finite codes for anchored planar boundary trails](anchored-planar-boundary-trails.md)

## Sources

- [Positive site survival below one and `siteCritical_lt_one`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/Subunit.lean#L234-L250).
- [Public `CriticalZ3` verification record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), for the fixed Lean solution; run 38017370880 records acceptance by Lean and nanoda.
- [Critical bond and site percolation on the cubic lattice](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026/paper.pdf) (September 24, 2026 preprint), §3.1, Lemma 3.2, site case.
