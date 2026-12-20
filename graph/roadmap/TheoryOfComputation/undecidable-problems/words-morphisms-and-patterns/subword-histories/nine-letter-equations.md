# Subword history equations over nine letters are undecidable

Fix an alphabet $\Sigma$ of nine letters. There is no algorithm which, given two
letter-restricted subword histories $H$ and $K$ over $\Sigma$, decides whether their integer
values coincide on at least one word $w\in\Sigma^*$. Both histories may use negation, sum and
product, but their word monomials must be single letters or the empty word. The empty word is
also allowed as a witness.

## Depends on

- [Solvability of a subword history equation](subword-equation-solvability.md)
- [Letter-restricted subword histories](is-letter-restricted.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of subword history equations at fixed alphabet size](fixed-alphabet-transfer.md)
- [Hilbert’s tenth problem over the natural numbers is undecidable with nine unknowns](../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md)

## Sources

- S. Seki, “[Absoluteness of subword inequality is undecidable](https://doi.org/10.1016/j.tcs.2011.10.017),” *Theoretical Computer Science* 418 (2012), 116–120. [arXiv:1108.2758v1](https://arxiv.org/abs/1108.2758v1), §2, Corollary 2 (equation part); the paragraph before Theorem 2 cites Matiyasevich for the nine-variable bound.
- Z.-W. Sun, “Further results on Hilbert’s Tenth Problem,” *Science China Mathematics* 64 (2021), 281–306, [arXiv:1704.03504v7](https://arxiv.org/abs/1704.03504v7), §1, the 9 Unknowns Theorem, attributed to Matiyasevich with a complete proof by Jones.
