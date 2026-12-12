# Nilpotency of cellular automata with a spreading state is undecidable

Nilpotency stays undecidable when the cellular automaton is given together with a spreading state, so a reduction may use that extra structure freely.

**Theorem.** There is no algorithm that decides, given a one-dimensional [cellular automaton](limit-sets-and-attractors-of-cellular-automata.md) $(A^{\mathbb{Z}}, F)$ by its alphabet $A$, its radius $r$ and its local rule $f$, together with a state $\theta \in A$ that is spreading for $f$, whether $(A^{\mathbb{Z}}, F)$ is nilpotent.

## Depends on

- [Limit sets, attractors and stability of cellular automata](limit-sets-and-attractors-of-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem for NW-deterministic tile sets is undecidable](../../../undecidable-problems/wang-tiles/the-tiling-problem-for-nw-deterministic-tile-sets.md)

## Remarks

The source's claims beyond the statement above.

Guillon and Richard, Section 2, in the paragraph before Theorem 2.2, on Kari's undecidability proof for nilpotency: "This proof reduced some tiling problem to the nilpotency, but actually, the CA involved all admitted some spreading state. Hence the following stronger result can be derived directly."

## Sources

- P. Guillon and G. Richard, "Revisiting the Rice theorem of cellular automata", in *27th International Symposium on Theoretical Aspects of Computer Science (STACS 2010)*, LIPIcs 5, pp. 441–452, 2010, doi:10.4230/LIPIcs.STACS.2010.2474; read in arXiv:1001.0253v4, whose numbering is used here: Theorem 2.2 with the paragraph before it, and the definition of a spreading state in Section 1.
- P. Di Lena and L. Margara, "Undecidable Properties of Limit Set Dynamics of Cellular Automata", in *26th International Symposium on Theoretical Aspects of Computer Science (STACS 2009)*, Leibniz International Proceedings in Informatics 3, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2009, pp. 337–348, doi:[10.4230/LIPIcs.STACS.2009.1819](https://doi.org/10.4230/LIPIcs.STACS.2009.1819); read as arXiv:0902.1441v1: the sentence after Theorem 2.2, "Nilpotency remains undecidable also under the additional condition of a spreading state."
