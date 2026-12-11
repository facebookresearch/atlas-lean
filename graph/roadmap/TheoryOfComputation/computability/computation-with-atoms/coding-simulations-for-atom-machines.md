# The two coding simulations for atom machines

The coding theorem concerns a finitely supported language $L$ over a legal orbit-finite alphabet $A$ of equality atoms. Fix a representation function $e$ for $A$, extended to words by taking the list of the successive letter codes. There are two different machines to construct: from an atom machine recognizing $L$, a machine without atoms recognizing $e(L)$; from a machine without atoms recognizing $e(L)$, an atom machine recognizing $L$.

## Depends on

- [Bit-string representations of orbit-finite sets with atoms](bit-string-representations-of-orbit-finite-sets.md)
- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)

## Proof depends on

- [Bit-string representations of orbit-finite sets with atoms](bit-string-representations-of-orbit-finite-sets.md)

## Expansion

In Appendix B-A, locate the representation of the work alphabet and states and the test on encoded transition tuples for the first construction. For the reverse construction, formalize the recognition of pairs $w\mathbin{\#} e(\pi w)$, with $\#$ a separator and $\pi$ fixing a common finite support of $A$ and $L$ pointwise. This is the orbit-relative guessing step of Lemma B.4, not a demand for a machine assigning a prescribed code to each word.

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, [Turing Machines with Atoms](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics13.pdf), LICS 2013, §§IV-A–IV-B, Theorem IV.1; the authors’ [extended version](https://rp2015.mimuw.edu.pl/PAPERS/lics13.pdf), Appendix B-A, Lemmas B.2–B.4 and the two directions of the proof of IV.1.
