# Coding equivalence for nondeterministic Turing machines with atoms

Let $A$ be a legal orbit-finite alphabet with equality atoms, let $\mathrm{encode}$ be a [representation function](representation-functions-for-sets-with-atoms.md) for $A$, and let $L\subseteq A^*$ be a finitely supported language. Then the following are equivalent:

1. some nondeterministic Turing machine without atoms recognizes $\mathrm{encode}(L)$;
2. some nondeterministic [Turing machine with atoms](orbit-finite-turing-machines.md) recognizes $L$.

## Remarks

The source's claims beyond the statement above. Bojańczyk, Klin, Lasota and Toruńczyk (§IV.B) note that any other Turing-complete model without atoms, for instance deterministic Turing machines, can be used in condition 1. They also observe (§IV.B, after Theorem IV.1) that, as a consequence, whether condition 1 holds is independent of which representation function is used.

## Depends on

- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)
- [Representation functions for sets with atoms](representation-functions-for-sets-with-atoms.md)

## Proof depends on

- [Representation functions exist for legal orbit-finite sets](representation-functions-exist-for-orbit-finite-sets.md)

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, *Turing Machines with Atoms*, LICS 2013, authors' extended version with appendices, https://rp2015.mimuw.edu.pl/PAPERS/lics13.pdf (§IV.B, Theorem IV.1 and the remarks after it; Appendix B, its proof with Lemmas B.1 to B.4).
