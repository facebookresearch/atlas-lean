# Bounded counter sums give deterministic recognition of run encodings

Let $M$ be a four-counter lossy counter machine with finite reachability set from the initial zero configuration. There is then a finite bound on the sum of its four counter values over all reachable configurations. If $k\in\mathbb N$ is such a bound, the language $L_M$ of reversal-encodings of runs of $M$ is recognized by a deterministic register automaton with $k$ registers.

## Depends on

- [Reachability from zero with four lossy counters](four-counter-reachability-from-zero.md)
- [Reversal-encodings of four-counter runs](reversal-encodings-of-lossy-counter-runs.md)
- [Register automata on data words](register-automata-on-data-words.md)

## Proof depends on

None.

## Expansion

Give the deterministic recognizer for the valid encodings under the stated bound on the **sum** of the counters. Its correctness must cover both distinctness within a valuation block and the matching conditions between consecutive blocks, with the same $k$ registers.

## Sources

- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4#page=30), *Logical Methods in Computer Science* 18(2), article 9 (2022), §8.2.1, proof of Lemma 8.2, “only if” direction, p. 9:30.
