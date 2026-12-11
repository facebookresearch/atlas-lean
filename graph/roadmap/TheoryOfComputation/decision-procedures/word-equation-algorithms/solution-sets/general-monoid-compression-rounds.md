# Compression rounds for general monoid solutions

A free monoid can contain a factor $a\bar a$ in a solution word; it does not cancel as it would in a free group. The general compression of Ciobanu, Diekert and Elder therefore never compresses $a\bar a$ to a single letter. It compresses blocks $(a\bar a)^\ell$, $\ell\ge2$, to self-involuting words of length two.

Starting at a solved initial vertex, the construction follows arcs chosen for that solution. A round has three stages: standard block compression, non-standard block compression and pair compression. After the two block stages the stored word has no proper factor $a^\ell$ for $\ell\ge2$ or $a\bar a a$; here a proper factor is nonempty and contains no marker. Pairs $a\bar a$ are excluded during pair compression as well.

## Depends on

- [The extended-equation graph and its finite control](extended-equation-graph-and-finite-control.md)

## Proof depends on

- [Transporting solutions across an equation-graph arc](solution-transport-across-an-arc.md)

## Expansion

Distinguish the ordinary block stage, the stage for alternating blocks, and the pair stage in the proof that the rounds reach a final vertex. The transition choices preserve the forward property of the given solution. Section 4 bounds the stored length from round to round by a recurrence with contraction factor $11/12$ and an additive term linear in the initial length.

## Sources

- L. Ciobanu, V. Diekert and M. Elder, [*Solution Sets for Equations over Free Groups are EDT0L Languages*](https://doi.org/10.1007/978-3-662-47666-6_11), ICALP 2015; [full conference version](https://arxiv.org/abs/1502.03426v3), §3.6 and §4, “General compression,” including the final paragraph on repeated rounds.
