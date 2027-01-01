# Glitch-free recursive stopwatch automata with three stopwatches have undecidable reachability games

**Theorem (Krishna, Manasa and Trivedi).** Restricted to glitch-free recursive stopwatch automata that have $3$ stopwatches, the reachability game problem of [recursive hybrid automata](recursive-hybrid-automata-and-their-reachability.md) is undecidable, even when restricted to hierarchical ones. The input is the automaton with the partition of its locations between Achilles and the tortoise, the final locations, and the initial location with a rational initial valuation.

## Remarks

The source's claims beyond the statement above.

Reachability games on glitch-free recursive stopwatch automata that have at most $2$ stopwatches are decidable (Theorem 2, p. 252), which the source states without proof.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source states this result in Theorem 1 without proof. The authors' unrefereed manuscript cited below derives it (Section 5.3, Lemma 9) from their one-player result that, even for hierarchical automata, it is undecidable whether some run of a glitch-free recursive stopwatch automaton with $3$ stopwatches reaches a final location (Section 4.2, Lemma 2; the hierarchical clause is in Theorem 3, Section 3.3). A good expansion adds a page for that one-player result, hierarchical clause included, and a page stating that this question is the reachability game in which Achilles owns every location.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, *Improved undecidability results for reachability games on recursive timed automata*, in *Games, Automata, Logics and Formal Verification (GandALF 2014)*, Electronic Proceedings in Theoretical Computer Science 161, pp. 245–259, 2014, doi:[10.4204/EPTCS.161.21](https://doi.org/10.4204/EPTCS.161.21); read as arXiv:1408.5968v1, <https://arxiv.org/abs/1408.5968v1>, which carries the published pagination: Theorem 1, case 2, and its hierarchical clause, and Theorem 2 (Section 3.3, p. 252).
- S. N. Krishna, L. Manasa and A. Trivedi, *On the reachability problem for recursive hybrid automata with one and two players*, manuscript, not refereed, arXiv:1406.7289v2, 2014, <https://arxiv.org/abs/1406.7289v2>: Theorem 3 (Section 3.3), Lemma 2 (Section 4.2) and Lemma 9 (Section 5.3).
