# The emptiness bound for succinct alternating automata

This node covers the emptiness test in Holík et al.'s Lemma 4.3. Its input is a succinct alternating automaton: letters are bit vectors and transitions are Boolean formulas in the bits and the next states. The alphabet is not a table listing all bit vectors.

## Expansion

Separate the encoding of initial, final and successor configurations as a Boolean transition system (§8) from the complexity of its reachability test. Track space in the size of the input formulas. Distinguish this representation from an alternating automaton whose transitions are listed for each letter.

## Depends on

- [Succinct alternating finite transducers](succinct-alternating-finite-transducers.md)
- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Nonemptiness of alternating automata is PSPACE-complete](../../omega-automata-and-games/alternating-automata/nonemptiness-of-alternating-automata-is-pspace-complete.md)

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), §§4.1 and 8, Lemma 4.3 and the emptiness procedure used after Corollary 5.4.
