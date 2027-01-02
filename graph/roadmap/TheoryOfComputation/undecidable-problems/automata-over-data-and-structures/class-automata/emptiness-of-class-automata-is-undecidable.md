# Emptiness of class automata on data words is undecidable

**Theorem (Bojańczyk and Lasota).** There is no algorithm that, given a class automaton on finite data words by finite-state descriptions of its letter-to-letter transducer and regular class condition, decides whether it accepts no data word. The input and work alphabets are finite and are part of the automaton description. Emptiness is also undecidable for class automata on finite ordered data trees.

## Proof idea

Reduce two-counter machine halting to **nonemptiness**. The machine starts with both counters zero, and it halts when it enters its designated halt state, regardless of the final counter values. Universality gives undecidability of halting for machines with specified initial counter values. To use the zero-initialized version, prepend a finite sequence of increments that sets up those values before entering the original initial state.

From the machine, effectively construct a class automaton whose accepted words are halting instruction traces with data classes certifying the counter updates and zero tests. The transducer checks the finite-control path. Each increment creates a token represented by a data class; a decrement must close one live token for the same counter, and a zero test cannot occur while any token for that counter is live. The construction accepts some data word exactly when the machine halts. An emptiness decider would therefore decide halting by negating its answer.

For the tree result, use the automata produced by this reduction: all their accepted words are nonempty because every trace ends with a separate end marker. Represent each nonempty word by a rooted path, with its positions ordered from root to leaf and with the same data equivalence relation. A regular word test lifts effectively to a regular tree test on paths: a bottom-up automaton stores the state transformation induced by the suffix below and including the current node, composes it with the transition for the next label when moving to its parent, and tests the result at the root. Apply this lifting to the synchronized input-output language of the transducer and to the marked class condition. Reject nonpaths in the transducer. This preserves nonemptiness.

## Depends on

- [Class automata on data words and trees](class-automata-on-data-words-and-trees.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Two-counter halting reduces to class-automaton nonemptiness](two-counter-halting-to-class-automaton-nonemptiness.md)

## Sources

- Mikołaj Bojańczyk and Sławomir Lasota, [An extension of data automata that captures XPath](https://arxiv.org/html/1201.0597v2), *Logical Methods in Computer Science* 8(1), article 5, 2012. Section 3, “Comparison to data automata,” states undecidability and notes the direct proof by encoding two-counter runs; Section 2, “Binary trees,” treats words as trees with at most one child per node.
