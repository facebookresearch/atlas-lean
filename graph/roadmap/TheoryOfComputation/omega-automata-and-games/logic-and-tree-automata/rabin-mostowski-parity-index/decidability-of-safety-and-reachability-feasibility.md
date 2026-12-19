# Deciding safety and reachability feasibility is EXPTIME-complete

Under the min-parity convention for [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md) and [alternating parity tree automata](alternating-and-weak-parity-tree-automata.md), the $(0, 0)$ level consists of safety tree languages (recognized by automata whose every state has priority $0$), and the $(1, 1)$ level consists of reachability tree languages (recognized by automata whose every state has priority $1$, with a special all-accepting state $\top$ in the nondeterministic model or an empty-move universal state in the alternating model).

**Theorem.** Deciding whether a given nondeterministic or alternating parity tree automaton $\mathcal{A}$ over infinite binary trees recognizes a $(0, 0)$ (safety) language is EXPTIME-complete. Likewise, deciding whether $\mathcal{A}$ recognizes a $(1, 1)$ (reachability) language is EXPTIME-complete.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)
- [Alternating and weak parity tree automata](alternating-and-weak-parity-tree-automata.md)

## Proof depends on

- [Strictness of the nondeterministic Mostowski index hierarchy on infinite trees](strictness-of-nondeterministic-mostowski-hierarchy.md)
- [Universality of nondeterministic tree automata is EXPTIME-complete](../universality-of-tree-automata-is-exptime-complete.md)
- [Complementation of parity tree automata](../../automata-on-infinite-trees/complementation-of-parity-tree-automata.md)
- [Rabin's basis theorem](../../automata-on-infinite-trees/rabin-s-basis-theorem.md)
- [König's lemma for finitely branching graphs](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)
- [Parity games on arbitrary arenas are positionally determined](../../muller-rabin-and-streett-games/parity-games-on-arbitrary-arenas-are-positionally-determined.md)

## Remarks

The source's claims beyond the statement above. For the lower bound, Walukiewicz proves more generally that deciding whether a given nondeterministic parity tree automaton recognizes a $(0, i)$ language (for any $i \in \mathbb{N}$) or a $(1, i)$ language (for any $i \ge 1$) is EXPTIME-hard (author's preliminary copy, Section 4, Theorem 4.1, p. 8). Walukiewicz also shows that deciding whether an alternating tree automaton recognizes a language definable by a strict (acyclic) tree automaton, equivalently by a fixpoint-free modal formula and equal to the intersection of the $(0, 0)$ and $(1, 1)$ levels, is EXPTIME-complete (Section 5, Corollary 5.5, p. 11, attributing the original decidability result to M. Otto, *Eliminating recursion in the $\mu$-calculus*, STACS 1999, LNCS 1563, pp. 531–540 (not read; unverified)) and notes that the $(0, 0)$ and $(1, 1)$ decidability results were obtained independently for trees of arbitrary branching by R. Küsters and T. Wilke, *Deciding the first level of the $\mu$-calculus alternation hierarchy*, FSTTCS 2002, LNCS 2556, pp. 241–252 (not read; unverified) (Section 1, p. 2, and Section 8, p. 14). Under the max-parity convention, Löding gives the same EXPTIME-completeness result for $(0, 0)$-feasibility of nondeterministic parity tree automata (Section 5.1, Theorems 5.1 and 5.2, pp. 84–86).

## Sources

- I. Walukiewicz, "Deciding low levels of tree-automata hierarchy", *Electronic Notes in Theoretical Computer Science* 67 (2002), pp. 61–75, doi:10.1016/S1571-0661(04)80541-3 (not read; unverified); read as the author's preliminary copy (<https://www.labri.fr/perso/igw/Papers/igw-wollic.pdf>), whose page numbers are used: Section 2, p. 5 (the $(0, 0)$ and $(1, 1)$ levels with $\top$), Section 4, Theorem 4.1, p. 8 (EXPTIME-hardness), and Section 6, Lemmas 6.1 and 6.3 and Theorem 6.4, pp. 11–12 (EXPTIME-completeness of $(0, 0)$ and $(1, 1)$).
- C. Löding, *Logic and Automata over Infinite Trees*, Habilitation thesis, RWTH Aachen University, 2009: Section 5.1, Theorems 5.1 and 5.2, pp. 84–86 (EXPTIME-completeness of deciding $(0, 0)$-feasibility for nondeterministic parity tree automata under the max-parity convention).
