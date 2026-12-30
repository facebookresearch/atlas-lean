# The h-index threshold on reference rows

Let $P$ be a finite target corpus and $S$ a finite set of eligible citing works. Take any set of admitted reference rows, each resolved to an ordered pair of works, from citing to cited. Let $E$ be the set of [citation pairs](citation-pairs.md) that they support: the resolved pairs from a work in $S$ to a different work in $P$.

**Theorem.** For every natural number $k$, the [corpus h-index](corpus-h-index.md) of $P$ with respect to $E$ is at least $k$ if and only if at least $k$ targets $p$ in $P$ have [distinct citing-work count](citation-counts.md) $c_E(p)\ge k$.

Rows that resolve to the same pair count once, and self-links are excluded. The criterion includes $k=0$ and an empty corpus.

## Sources

- J. E. Hirsch, *An index to quantify an individual's scientific research output*, p. 16569, definition before Eq. (1), for the individual threshold.
- *The OpenCitations Index: description of a database providing open citation data*, Scientometrics (2024), “Representing citation data,” Fig. 1. The fixed eligibility and self-link policies are defined here.
