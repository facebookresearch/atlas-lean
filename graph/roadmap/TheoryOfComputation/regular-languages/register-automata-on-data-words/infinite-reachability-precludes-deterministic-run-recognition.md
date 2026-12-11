# Infinite reachability precludes deterministic recognition of run encodings

Let $M$ be a four-counter lossy counter machine. If infinitely many configurations are reachable from the initial zero configuration, then no deterministic register automaton with any finite number of registers recognizes the language $L_M$ of reversal-encodings of runs of $M$.

## Depends on

- [Reachability from zero with four lossy counters](four-counter-reachability-from-zero.md)
- [Reversal-encodings of four-counter runs](reversal-encodings-of-lossy-counter-runs.md)
- [Register automata on data words](register-automata-on-data-words.md)

## Proof depends on

- [A configuration language is supported by its stored atoms](config-lang-supported.md)

## Expansion

For a proposed recognizer with $k$ registers, isolate the choice of a run with a counter value at least $k+2$ and the argument using an atom no longer stored after the first $k+1$ atoms of that counter block. The distinguishing words must differ in validity under (E2), while the proposed recognizer still accepts the invalid word.

## Sources

- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4#page=30), *Logical Methods in Computer Science* 18(2), article 9 (2022), §8.2.1, condition (E2) and proof of Lemma 8.2, “if” direction, pp. 9:29–30.
