# Splittings of the conormal map correspond to algebra sections modulo the square of the kernel

Let $R$ be a commutative ring, $f:P\to S$ a surjective map of commutative $R$-algebras, and $I=\ker f$. Write $d$ for the universal $R$-derivation into the module of Kähler differentials $\Omega_{P/R}$. The conormal map $c:I/I^2\to S\otimes_P\Omega_{P/R}$ sends the class of $x\in I$ to $1\otimes dx$. There is a bijection between $P$-linear retractions of $c$ (left inverses to $c$) and $R$-algebra sections of the induced map $P/I^2\to S$ (right inverses to that map).

## Sources

- Mathlib, [`retractionKerCotangentToTensorEquivSection`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Kaehler.lean#L322 "retractionKerCotangentToTensorEquivSection").
