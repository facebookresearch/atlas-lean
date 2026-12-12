# The emptiness bound for succinct alternating automata

This node covers the emptiness test in Holík et al.'s Lemma 4.3. Its input is a succinct alternating automaton: letters are bit vectors and transitions are Boolean formulas in the bits and the next states. The alphabet is not a table listing all bit vectors.

## Expansion

For the upper bound, separate the linear-space encoding of automaton nonemptiness as target reachability (§8.1) from the space bound for that symbolic decision problem. The explicit-letter automaton result concerns the ordinary model. Track space in the size of the input formulas. Distinguish this representation from an alternating automaton whose transitions are listed for each letter.

## Depends on

- [Succinct alternating finite transducers](succinct-alternating-finite-transducers.md)
- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Linear-space translation of automaton nonemptiness to reachability](linear-space-translation-of-automaton-nonemptiness-to-reachability.md)
- [Reachability in succinct Boolean transition systems](reachability-in-succinct-boolean-transition-systems.md)
- [Nonemptiness of alternating automata is PSPACE-complete](../../omega-automata-and-games/alternating-automata/nonemptiness-of-alternating-automata-is-pspace-complete.md)

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), Lemma 4.3, Corollary 5.4 and §8.1, direct translation (1) and Lemma 8.1.
