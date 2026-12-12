# A quadratic reset bound for Eulerian automata

Let $A$ be a synchronizing complete deterministic automaton on $n\ge 2$ states over a finite nonempty alphabet. Assume its transition multigraph is Eulerian: each state and letter give one directed edge for that transition, with loops and parallel edges retained, and there is a closed tour traversing every edge exactly once. Then $A$ has a reset word of length at most

$$
1+(n-2)(n-1)=n^2-3n+3.
$$

## Depends on

- [Synchronizing automata and reset words](../synchronizing-automata-and-reset-words.md)

## Proof outline

Some letter has two states mapping to one state, since a composition of permutations cannot reset a machine with at least two states. Start with the preimage of that common state under such a letter. The Eulerian extension argument gives a word of length at most $n-1$ that strictly enlarges the preimage of any proper non-singleton set of states. At most $n-2$ such extensions produce a word whose preimage of the target is the whole state set.

## Sources

- J. Kari, [*Synchronizing finite automata on Eulerian digraphs*](https://doi.org/10.1016/S0304-3975(02)00405-X), *Theoretical Computer Science* 295(1–3), 2003, pp. 223–232, Lemma 4 and Theorem 3, as located in Volkov's arXiv:2508.15655v4, §2, item A6.
- M. Szykuła, [*Synchronizing Automata: Open Problems*](https://doi.org/10.4204/EPTCS.451.3), AFL 2026, EPTCS 451, pp. 33–47, pp. 42–43: published account of Kari's preimage extension argument and the bound above.
