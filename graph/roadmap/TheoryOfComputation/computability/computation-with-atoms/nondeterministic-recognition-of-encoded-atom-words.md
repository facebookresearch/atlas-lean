# Nondeterministic recognition of encoded atom words

Let $A$ be a legal orbit-finite alphabet over equality atoms, let $e$ be any representation function for $A$, and let $L\subseteq A^*$ be finitely supported. Represent a word by the list of the bit-string representations of its successive letters. Write $e(L)$ for the set of bit strings representing such lists for words of $L$. The following are equivalent:

1. A nondeterministic Turing machine **without atoms** recognizes $e(L)$.
2. A nondeterministic Turing machine **with atoms** recognizes $L$.

Recognition means acceptance of exactly the words of the language, not termination on all inputs.

## Depends on

- [Bit-string representations of orbit-finite sets with atoms](bit-string-representations-of-orbit-finite-sets.md)
- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)

## Proof depends on

- [The two coding simulations for atom machines](coding-simulations-for-atom-machines.md)

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, [Turing Machines with Atoms](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics13.pdf), LICS 2013, §II, “Complexity classes,” and §IV-B, Theorem IV.1; the authors’ [extended version](https://rp2015.mimuw.edu.pl/PAPERS/lics13.pdf), Appendix B-A, proof of Theorem IV.1.
