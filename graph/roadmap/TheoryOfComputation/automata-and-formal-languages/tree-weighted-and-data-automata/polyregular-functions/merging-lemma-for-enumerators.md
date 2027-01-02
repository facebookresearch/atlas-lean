# Merging lemma for enumerators

A definable enumerator is programmable as soon as its restrictions to the pieces of a finite first-order cover of the tuples are.

For a first-order formula $\psi$ with $k$ free variables and a [$k$-enumerator](k-enumerator.md) $f$, write $f|\psi$ for the $k$-enumerator whose output list is the output list of $f$ with the tuples that do not satisfy $\psi$ removed.

**Merging lemma.** Suppose $f$ is a definable $k$-enumerator. Choose finitely many first-order tests $\Phi$, each with $k$ free variables, so that on each input every tuple of $k$ positions passes at least one test. A program for $f$ yields a program for each filtered list $f|\psi$ with $\psi\in\Phi$. Conversely, if programs exist for all those filtered lists, they suffice to program $f$ itself, even when the tests overlap.

## Depends on

- [Enumerator of tuples of positions](k-enumerator.md)

## Proof depends on

- [First-order formulas are computed by first-order for-programs](first-order-formulas-are-computed-by-first-order-for-programs.md)

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4.2, Lemma 15 (Merging Lemma, introduced there as a straightforward result on combining the outputs of two for-programs, with the convention $f|\psi$ before it); its proof is in the full version [arXiv:1905.13190v1](https://arxiv.org/abs/1905.13190v1) of the same paper (from Claim 10 on its numbers are one higher than in the proceedings), Lemma 16.
