# The h-index of a citation corpus

**Definition.** Let $P$ be a finite target corpus of works and $E$ a finite set of distinct directed citing-to-cited work pairs, and for a target $v \in P$ let $\mathrm{cnt}_E(v)$ be the number of pairs in $E$ whose cited work is $v$; for the set $E$ of pairs obtained from reference rows, this is the [distinct citing-work count](citation-counts.md). The **corpus h-index** of $P$ and $E$ is the [H-operator](../../../Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/coreness-centrality-of-epidemic-spreaders/h-index.md) applied to these counts: the largest natural number $h \le |P|$ such that at least $h$ targets in $P$ each have at least $h$ incoming pairs. Targets with no observed pair remain in $P$ with count zero. Zero always qualifies, including for an empty corpus.

## Sources

- J. E. Hirsch, [*An index to quantify an individual's scientific research output*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1283832/), p. 16569, definition paragraph and discussion before Eq. (1), for the threshold on an individual's papers. Here the targets can be any fixed corpus, and the counts come from distinct admitted pairs rather than from an assumed complete citation record.
- A. Quesada, [*Monotonicity and the Hirsch index*](https://sci2s.ugr.es/sites/default/files/files/TematicWebSites/hindex/Quesada2009.pdf), §2, Definition 2.2 (the empty list).
