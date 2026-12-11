# From encoded words to while-program valuations

In the word-recognition theorem, a word over a legal orbit-finite alphabet $A$ of equality atoms is encoded as a list of the representations of its letters. The atom-free evaluator has a different input: a representation of a while program and a representation of an initial valuation for its variables. Its set variables range over **hereditarily** orbit-finite sets. The word-recognition theorem assumes that $A$ is orbit-finite, not that its letters are themselves hereditarily orbit-finite sets.

## Expansion

Make explicit the word-input and acceptance convention used in passing from a while recognizer for a finitely supported language $L\subseteq A^*$ to a recognizer for its encoded language. For a given representation function $e$ on $A$, the construction must relate the list of letter codes, including the empty list, to the represented initial valuation used by the evaluator. It must specify how the evaluator's terminating results and divergence are used so that the accepted bit strings are exactly $e(L)$. The convention must cover the stated alphabet without assuming that every letter is itself a valid value of a set variable. Appendix B-B cites the evaluator for this implication without specifying the word-to-valuation convention.

## Depends on

- [Bit-string representations of orbit-finite sets with atoms](bit-string-representations-of-orbit-finite-sets.md)
- [While programs over equality atoms](while-programs-over-equality-atoms.md)

## Proof depends on

- [Finite data for operations on hereditarily orbit-finite sets](finite-data-for-hereditarily-orbit-finite-sets.md)
- [Evaluating while programs with atoms on finite representations](evaluating-while-programs-on-representations.md)

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, [Turing Machines with Atoms](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics13.pdf), LICS 2013, §IV-B, the word representation and Theorems IV.1–IV.2, conditions (1) and (4); the authors’ [extended version](https://rp2015.mimuw.edu.pl/PAPERS/lics13.pdf), Appendix B-B, first implication.
- Mikołaj Bojańczyk and Szymon Toruńczyk, [Imperative Programming in Sets with Atoms](https://doi.org/10.4230/LIPIcs.FSTTCS.2012.4), FSTTCS 2012, §2.1, pp. 9–11, “The datatype,” “Semantics” and Theorem 5, with the data structures of Theorem 4.
