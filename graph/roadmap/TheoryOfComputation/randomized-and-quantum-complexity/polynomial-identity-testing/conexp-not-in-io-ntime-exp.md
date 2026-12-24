# coNEXP is not contained in io-NTIME(2^n)

The complexity class $\mathsf{coNEXP}$ is not contained in $\mathrm{io}\text{-}\mathrm{NTIME}(2^n)$. In particular, $\mathsf{coNEXP} \not\subseteq \mathsf{NSUBEXP}$.

## Depends on

- [Subexponential time classes and infinitely-often classes](subexponential-and-infinitely-often-classes.md)
- [Co NEXP](../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/co-nexp.md)
- [Nondeterministic time classes](../../complexity-classes/time-and-space-complexity-classes/ntime.md)

## Proof depends on

None beyond diagonalization against nondeterministic machines running in time $2^n$.

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §2.2, Lemma 2.12, p. 11.
