# Recursive stopwatch automata with two stopwatches have undecidable reachability games

**Theorem (Krishna, Manasa and Trivedi).** Restricted to recursive stopwatch automata that have $2$ stopwatches, the reachability game problem of [recursive hybrid automata](recursive-hybrid-automata-and-their-reachability.md) is undecidable, even when restricted to hierarchical ones. The input is the automaton with the partition of its locations between Achilles and the tortoise, the final locations, and the initial location with a rational initial valuation.

## Remarks

The source's claims beyond the statement above.

Under bounded time, the reachability game problem is also undecidable when restricted to recursive stopwatch automata that have $3$ stopwatches, without the glitch-free restriction (Lemma 3, p. 258), which the source obtains as a corollary of the [three-clock case](time-bounded-games-on-three-clock-rta.md).

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source states this result in Theorem 1 without proof. The authors' unrefereed manuscript cited below derives it (Section 5.3, Lemma 10) from their one-player result that, even for hierarchical automata, it is undecidable whether some run of a recursive stopwatch automaton with $2$ stopwatches reaches a final location (Section 4.1, Lemma 1; the hierarchical clause is in Theorem 3, Section 3.3). A good expansion adds a page for that one-player result, hierarchical clause included, and a page stating that this question is the reachability game in which Achilles owns every location.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, *Improved undecidability results for reachability games on recursive timed automata*, in *Games, Automata, Logics and Formal Verification (GandALF 2014)*, Electronic Proceedings in Theoretical Computer Science 161, pp. 245–259, 2014, doi:[10.4204/EPTCS.161.21](https://doi.org/10.4204/EPTCS.161.21); read as arXiv:1408.5968v1, <https://arxiv.org/abs/1408.5968v1>, which carries the published pagination: Theorem 1, case 1, and its hierarchical clause (Section 3.3, p. 252) and Lemma 3 (p. 258).
- S. N. Krishna, L. Manasa and A. Trivedi, *On the reachability problem for recursive hybrid automata with one and two players*, manuscript, not refereed, arXiv:1406.7289v2, 2014, <https://arxiv.org/abs/1406.7289v2>: Theorem 3 (Section 3.3), Lemma 1 (Section 4.1) and Lemma 10 (Section 5.3).
