# While programs and nondeterministic recognition on atom words

On finite words over an orbit-finite alphabet over the equality atoms, while programs with atoms recognize the same finitely supported languages as nondeterministic Turing machines with atoms.

Fix a legal orbit-finite alphabet $A$ and a finitely supported language $L\subseteq A^*$. Some nondeterministic [Turing machine with atoms](orbit-finite-turing-machines.md) recognizes $L$ if and only if some [while program with atoms](parallel-iteration-over-sets-with-atoms.md) recognizes $L$ in its word-recognition convention. Equivalence here means equality of the accepted languages; it is not an equivalence of running times, nor a claim that a deterministic atom machine can simulate the loop of while programs that runs in parallel over all elements of a set.

## Depends on

- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)
- [Parallel iteration over sets with atoms](parallel-iteration-over-sets-with-atoms.md)

## Proof depends on

- [Coding equivalence for nondeterministic Turing machines with atoms](coding-equivalence-for-nondeterministic-atom-machines.md)

## Expansion

A good expansion states: the convention by which a while program with atoms recognizes a language of words over an orbit-finite alphabet; the simulation of while programs with atoms by nondeterministic Turing machines without atoms working on representations, which the source obtains from earlier work on while programs with atoms (Appendix B, in the proof of Theorem IV.2); and the converse simulation, which the source sketches through the functional language Nλ (Appendix B, in the proof of Theorem IV.2).

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, *Turing Machines with Atoms*, LICS 2013, authors' extended version with appendices, https://rp2015.mimuw.edu.pl/PAPERS/lics13.pdf (§IV.B, Theorem IV.2 and the paragraph before it; Appendix B, the proof of Theorem IV.2).
