# Two-counter halting as coverability language definability

From a deterministic two-counter Minsky machine $M$ one can construct an
$\varepsilon$-free nondeterministic three-counter VASS $A$ such that its
coverability language is recognized by an $\varepsilon$-free
history-deterministic VASS of some finite dimension if and only if the
faithful run of $M$ from its initial state with zero counters terminates.

## Proof idea

The first two counters simulate the machine. Between instructions, blocks of
$a$'s followed by $b$'s can be read; the third counter checks a guessed final
block. For a terminating run the proof uses finite unions of coverability
languages. For an infinite run it uses Dickson's lemma to find nondecreasing
cycles in a proposed resolver's runs.

## Depends on

- [Two-register Minsky programs and their steps](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)

## Proof depends on

- [Union of history-deterministic coverability languages](union-of-history-deterministic-coverability-languages.md)
- [Dickson’s lemma for finite products](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/dickson-s-lemma.md)

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §5.2, proof of Theorem 17, pp. 18:12–18:13, and the observation on the dimension of the recognizer, p. 18:14.
