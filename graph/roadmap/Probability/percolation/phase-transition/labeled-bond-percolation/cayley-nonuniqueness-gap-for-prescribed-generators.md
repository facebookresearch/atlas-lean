# The nonuniqueness gap for prescribed Cayley generators

Let $\Lambda$ be a finitely generated group failing the right Følner condition, and let $S$ be a finite symmetric generating set omitting the identity. Use the simple Cayley graph with one bond for each distinct unordered pair $\{x,xs\}$, $s\in S$, and the [independent bond law and thresholds](labelled-independent-bond-law.md). Thus $p_c$ is the critical threshold for existence of an infinite cluster, $p_2$ the supremum of parameters with a bounded two-point operator, and $p_u$ the uniqueness threshold. Then $p_c<p_2\le p_u$.

There exist $p_c<a<b<1$ such that almost surely, in **one** draw of independent uniform labels on all bonds, there are infinitely many infinite clusters at every $p\in[a,b]$ simultaneously. The graph at parameter $p$ retains exactly the bonds whose label is at most $p$. Separately, for every fixed $p\in(p_c,p_u)$, the Bernoulli law at that $p$ has infinitely many infinite clusters almost surely. The simultaneous claim is not obtained merely by knowing the fixed-parameter assertion.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)

## Proof depends on

- [Critical two-point operator boundedness for prescribed Cayley generators](cayley-critical-two-point-boundedness.md)

The named solution combines the critical boundedness step with the general threshold and common-label interval argument. It uses a separate phase argument for the fixed-parameter law.

## Expansion

Keep the strict first threshold comparison and the weak second one. Track one event for the full closed interval in the common-label probability space, and a different assertion in the Bernoulli law for each fixed parameter in the open interval. Use the trichotomy for the number of infinite clusters in the transitive Bernoulli law to extend the fixed-parameter nonuniqueness claim to the whole open interval, without changing the separate coupled-interval claim. This page does not assert the stronger [norm identity from below](cayley-critical-norm-limit-from-below.md).

## Sources

- [Named Lean proof `OAI.Percolation.BenjaminiSchramm.cayley_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/CayleyTheorem.lean#L14-L27); the threshold and simultaneous-interval clauses of [`MainConclusion`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L81-L88) and the final, fixed-parameter clause of the [comparator statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L228-L235).
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.json) and [public record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) (`BenjaminiSchramm`).
- The separate [`OAI.Percolation.arbitrary_cayley`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/UnimodularPercolation/Cayley/Nonuniqueness.lean#L18-L29) gives the corresponding conclusions in its `¬ AmenableGroup` formulation ([configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CayleyPercolation.json), `CayleyPercolation` entry in the same public record).
- [Earlier comparator statement for `arbitrary_cayley`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CayleyPercolation.lean#L68-L81).
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/214.md).
- [Accompanying manuscript: Nonuniqueness of percolation on nonamenable quasi-transitive graphs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nonuniqueness-of-percolation-on-nonamenable-quasi-transitive-graphs-September-24-2026/paper.pdf), an unrefereed preprint cited alongside the named proof above.
- [Background: Benjamini and Schramm, Percolation beyond Z^d, many questions and a few answers](https://doi.org/10.1214/ecp.v1-978).
- [Related background: Hutchcroft, Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs](https://doi.org/10.1090/jams/953).
