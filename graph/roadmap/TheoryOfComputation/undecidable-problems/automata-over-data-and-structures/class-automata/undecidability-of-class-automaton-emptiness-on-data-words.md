# Undecidability of class-automaton emptiness on data words

There is no algorithm that, given a class automaton $A$ on finite data words, always halts and decides whether the language of $A$ is empty. The input to this decision problem is the automaton, not a word. Its language is nonempty if there is a word, a partition of its positions into data classes, and a single transducer output whose marking by each class satisfies the regular class condition.

## Proof idea

Bojańczyk and Lasota identify a direct reduction by encoding runs of two-counter machines. Wu likewise attributes undecidable nonemptiness on words to this simulation.

## Depends on

- [Class automata on data words](class-automata-on-data-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding two-counter runs in data words](encoding-two-counter-runs-in-data-words.md)
- [Undecidability of halting for two-counter machines started at zero](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md)

## Sources

- M. Bojańczyk and S. Lasota, [“An extension of data automata that captures XPath”](https://doi.org/10.2168/LMCS-8(1:5)2012), *Logical Methods in Computer Science* 8(1:5), 2012, §3, pp. 5–6, “Comparison to data automata.”
- Z. Wu, [“A Decidable Extension of Data Automata”](https://doi.org/10.4204/EPTCS.54.9), *EPTCS* 54, 2011, p. 116, abstract, and §2, p. 118 (word model).
