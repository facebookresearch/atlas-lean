# Merging lemma for enumerators

A definable enumerator is programmable as soon as its restrictions to the pieces of a finite first-order cover of the tuples are.

For a first-order formula $\psi$ with $k$ free variables and a [$k$-enumerator](k-enumerator.md) $f$, write $f|\psi$ for the $k$-enumerator whose output list is the output list of $f$ with the tuples that do not satisfy $\psi$ removed.

**Lemma (Merging Lemma).** Let $f$ be a definable $k$-enumerator, and let $\Phi$ be a finite set of first-order formulas $\psi$, each with $k$ free variables, such that every $k$-tuple of positions satisfies at least one formula of $\Phi$. Then $f$ is programmable if and only if $f|\psi$ is programmable for every $\psi \in \Phi$.

## Depends on

- [Enumerator of tuples of positions](k-enumerator.md)

## Proof depends on

- [First-order formulas are computed by first-order for-programs](first-order-formulas-are-computed-by-first-order-for-programs.md)

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4.2, Lemma 15 (Merging Lemma, introduced there as a straightforward result on combining the outputs of two for-programs, with the convention $f|\psi$ before it); its proof is in the full version [arXiv:1905.13190v1](https://arxiv.org/abs/1905.13190v1) of the same paper (from Claim 10 on its numbers are one higher than in the proceedings), Lemma 16.
