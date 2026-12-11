# The functional route from atom machines to while programs

The route from a nondeterministic atom machine to a while recognizer passes through the functional language $N\lambda$. It has two simulation steps, corresponding to conditions (2), (3) and (4) of the recognition theorems for a finitely supported language over an orbit-finite alphabet of equality atoms.

## Expansion

For (2) to (3), formalize the $N\lambda$ computation that, given a word $w$ and a natural number $n$, forms the orbit-finite set of machine configurations reachable on $w$ in exactly $n$ steps and searches it for an accepting configuration. For (3) to (4), formalize the interpretation of the operational semantics of $N\lambda$ by a while program with atoms. The authors give a rough sketch of these two steps, not the code of a translator.

## Depends on

- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)
- [While programs over equality atoms](while-programs-over-equality-atoms.md)

## Proof depends on

- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)
- [While programs over equality atoms](while-programs-over-equality-atoms.md)

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, [Turing Machines with Atoms](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics13.pdf), LICS 2013, §IV-B, Theorems IV.1–IV.2, conditions (2)–(4); the authors’ [extended version](https://rp2015.mimuw.edu.pl/PAPERS/lics13.pdf), Appendix B-B, proof sketch for Theorem IV.2.
