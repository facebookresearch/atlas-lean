# Solvability of a subword history equation

Let $\Sigma$ be a finite alphabet, and let $H$ and $K$ be subword histories over $\Sigma$.
Their equation is *solvable* if there exists a word $w\in\Sigma^*$, possibly the empty word,
such that $|w|_H=|w|_K$. Here $|w|_H$ is the integer obtained by evaluating each word in $H$
as its number of scattered occurrences in $w$, and evaluating negation, sum and product in the
integers. The decision problem takes $\Sigma,H,K$ as input and asks whether this predicate holds.

## Depends on

- [Subword histories](subword-histories.md)
- [Value of a subword history in a word](eval.md)

## Proof depends on

None.

## Sources

- S. Seki, “[Absoluteness of subword inequality is undecidable](https://doi.org/10.1016/j.tcs.2011.10.017),” *Theoretical Computer Science* 418 (2012), 116–120. [arXiv:1108.2758v1](https://arxiv.org/abs/1108.2758v1), Definition 1 (after Mateescu, Salomaa and Yu) and the definition of `SubwordEqSolvability` at the start of §2.
