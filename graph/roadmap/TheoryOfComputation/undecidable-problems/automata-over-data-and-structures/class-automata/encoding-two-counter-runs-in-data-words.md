# Encoding two-counter runs in data words

Bojańczyk and Lasota point to a direct proof of undecidability by encoding runs of two-counter machines. The encoding needed here must turn a finite machine description effectively into a class automaton on finite data words. For a machine with both counters initially zero, the two directions to establish are that a halting run supplies an accepted data word, and that an accepted data word yields a halting run of that same machine.

An expansion should specify the instruction and data-class encoding, which checks the letter-to-letter transducer makes, and which checks its regular class condition makes. It should account for counter increments, decrements and tests for zero, as well as the initial and halting configurations.

## Depends on

- [Two-register machine instructions and finite runs](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Class automata on data words](class-automata-on-data-words.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk and S. Lasota, [“An extension of data automata that captures XPath”](https://doi.org/10.2168/LMCS-8(1:5)2012), *Logical Methods in Computer Science* 8(1:5), 2012, §3, pp. 5–6, last paragraph of “Comparison to data automata” (direct proof by encoding two-counter runs).
- Z. Wu, [“A Decidable Extension of Data Automata”](https://doi.org/10.4204/EPTCS.54.9), *EPTCS* 54, 2011, p. 116, abstract (two-counter simulation).
