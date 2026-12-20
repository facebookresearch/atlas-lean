# Subword histories

Subword histories combine counts of scattered subwords by sums and products; whether an equation between two of them has a solution, and whether one is nonnegative on all words, are undecidable.

- [Subword histories](subword-histories.md)
- [Scattered subword count](scattered-count.md)
- [Value of a subword history in a word](eval.md)
- [Scalar multiple of a subword history](scalar-mul.md)
- [Power of a subword history](pow-sh.md)
- [Equivalent subword histories](equivalent.md)
- [Letter-restricted subword histories](is-letter-restricted.md)
- [Values of scalar multiples and powers of subword histories](extended-subword-history-eval.md)
- [Solvability of a subword history equation](subword-equation-solvability.md)
- [Evaluating a polynomial in letter counts](polynomial-in-letter-counts.md)
- [Undecidability of subword history equation solvability](undecidability-of-subword-equations.md)
- [Undecidability of subword history equations at fixed alphabet size](fixed-alphabet-transfer.md)
- [Subword history equations over nine letters are undecidable](nine-letter-equations.md)
- [Nonnegativity of subword histories is undecidable](nonnegativity-of-subword-histories-is.md)

Solvability asks for equality on *some* word. By contrast, [equivalence](equivalent.md) asks
for equality on *every* word and is decidable, as Mateescu, Salomaa and Yu showed.
Seki’s nine-letter corollary does not assert decidability on smaller alphabets.

## Sources

- S. Seki, “[Absoluteness of subword inequality is undecidable](https://doi.org/10.1016/j.tcs.2011.10.017),” *Theoretical Computer Science* 418 (2012), 116–120. [arXiv:1108.2758v1](https://arxiv.org/abs/1108.2758v1), §1 on equivalence and §2 after Corollary 2 on the scope of the nine-letter bound.
