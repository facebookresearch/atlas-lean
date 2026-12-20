# Undecidability of subword history equations at fixed alphabet size

Fix $n\ge 1$. Suppose that no algorithm decides, given an integer polynomial in $n$ variables,
whether it has a zero in $\{0,1,2,\ldots\}^n$. Then no algorithm decides the following problem
over the fixed alphabet $\Sigma=\{a_1,\ldots,a_n\}$ of $n$ distinct letters: given two
letter-restricted subword histories $H,K$, does some word $w\in\Sigma^*$ satisfy $|w|_H=|w|_K$?
A letter-restricted history uses only letters and the empty word as its word monomials. The
witness word may be empty, and need not contain every letter.

## Depends on

- [Solvability of a subword history equation](subword-equation-solvability.md)
- [Letter-restricted subword histories](is-letter-restricted.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Evaluating a polynomial in letter counts](polynomial-in-letter-counts.md)

## Sources

- S. Seki, “[Absoluteness of subword inequality is undecidable](https://doi.org/10.1016/j.tcs.2011.10.017),” *Theoretical Computer Science* 418 (2012), 116–120. [arXiv:1108.2758v1](https://arxiv.org/abs/1108.2758v1), §2, Theorem 2 (equation part); the construction with one letter per variable and nonnegative multiplicities is in the proof of Theorem 1, equation (1).
