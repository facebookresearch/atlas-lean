# While programs and nondeterministic recognition on atom words

On finite words over an orbit-finite alphabet of equality atoms, while programs with atoms recognize the same finitely supported languages as nondeterministic Turing machines with atoms.

Fix a legal orbit-finite alphabet $A$ and a finitely supported language $L\subseteq A^*$. There exists a nondeterministic Turing machine with atoms recognizing $L$ if and only if there is a while program with atoms recognizing $L$ in its word-recognition convention. Equivalence here means equality of the accepted languages; it is not an equivalence of running times, nor a claim that a deterministic atom machine can simulate the parallel loop.

The connection is by finite representations of objects with atoms: a conventional nondeterministic machine can recognize the encodings exactly when an atom machine can recognize the corresponding words. The source also gives a functional presentation, but none is needed to state the equivalence of these two models.

## Depends on

- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)
- [Parallel iteration over sets with atoms](parallel-iteration-over-sets-with-atoms.md)

## Proof depends on

- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)
- [Parallel iteration over sets with atoms](parallel-iteration-over-sets-with-atoms.md)

## Expansion

Supply the representation functions for legal orbit-finite sets, the coding equivalence for nondeterministic machines, and simulations in both directions between while programs and nondeterministic atom machines. Distinguish the complete coding argument from the programming-language simulation sketch in the extended version.

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, [Turing Machines with Atoms](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics13.pdf), LICS 2013, §IV, Theorems IV.1–IV.2 (proceedings version).
- Mikołaj Bojańczyk and Szymon Toruńczyk, [Imperative Programming in Sets with Atoms](https://doi.org/10.4230/LIPIcs.FSTTCS.2012.4), FSTTCS 2012, §2, the while language and its operational semantics.
- The authors’ [extended version](https://rp2015.mimuw.edu.pl/PAPERS/lics13.pdf), Appendix B, proof of Theorem IV.1 and proof sketch for Theorem IV.2.
