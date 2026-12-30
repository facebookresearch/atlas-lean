# Glitch-free recursive stopwatch automata with four stopwatches have undecidable time-bounded reachability games

**Theorem (Krishna, Manasa and Trivedi).** Restricted to glitch-free recursive stopwatch automata that have $4$ stopwatches, the time-bounded reachability game problem of [recursive hybrid automata](recursive-hybrid-automata-and-their-reachability.md) is undecidable, even when restricted to hierarchical ones. The input is the automaton with the partition of its locations between Achilles and the tortoise, the final locations, the initial location with a rational initial valuation, and the time bound $T \in \mathbb{N}$.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

A good expansion adds pages for the steps of the stopwatch version of the reduction (Section 4.2, pp. 257–258, Figure 4 on p. 257), which keeps the encoding of the [three-clock case](time-bounded-games-on-three-clock-rta.md) and uses a fourth stopwatch $u$ for the delays: the division component with its checks, the increment, decrement and zero-test components, each taking fewer than $2\beta$ time units when entered with $y = \beta$, and the correctness of the reduction. The source gives the increment component and refers to the authors' unrefereed manuscript cited below (Section 5.2, Lemma 7) for the other components.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, *Improved undecidability results for reachability games on recursive timed automata*, in *Games, Automata, Logics and Formal Verification (GandALF 2014)*, Electronic Proceedings in Theoretical Computer Science 161, pp. 245–259, 2014, doi:[10.4204/EPTCS.161.21](https://doi.org/10.4204/EPTCS.161.21); read as arXiv:1408.5968v1, <https://arxiv.org/abs/1408.5968v1>, which carries the published pagination: Theorem 1, case 4, and its hierarchical clause (p. 252) and Lemma 2 with its proof (Section 4.2, pp. 257–258, Figure 4 on p. 257).
- S. N. Krishna, L. Manasa and A. Trivedi, *On the reachability problem for recursive hybrid automata with one and two players*, manuscript, not refereed, arXiv:1406.7289v2, 2014, <https://arxiv.org/abs/1406.7289v2>: Lemma 7 (Section 5.2).
