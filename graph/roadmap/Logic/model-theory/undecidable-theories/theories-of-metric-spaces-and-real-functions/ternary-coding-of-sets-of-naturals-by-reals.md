# Coding sets of natural numbers by real numbers through ternary expansions

For a set $A$ of natural numbers write $\sharp A = \sum_{n \in A} 3^{-n}$. For a real number $x$ let $d_0(x) = \lfloor x \rfloor$ and $d_n(x) = \lfloor 3^n x \rfloor - 3 \lfloor 3^{n-1} x \rfloor$ for natural numbers $n \ge 1$.

Let $\mathcal L$ be a many-sorted first-order language, in the sense of [typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md), with a sort $R$ carrying constants $0$ and $1$ and functions $+$ and $\times$, and let $\nu(x)$ be an $\mathcal L$-formula whose only free variable $x$ has sort $R$. A primitive recursive construction gives from $\nu$ two $\mathcal L$-formulas $D(n, x)$ and $S(x)$, whose free variables have sort $R$; they satisfy the following in every $\mathcal L$-structure in which $R$ with these symbols is the [field](../../../../Algebra/rings-and-fields/field.md) of real numbers and $\nu(x)$ holds for precisely the natural numbers $x$:

- for every real number $x \ge 0$, $D(n, x)$ holds exactly when $n$ is a natural number and $d_n(x) = 1$;
- $S(x)$ holds exactly when $x = \sharp \{ n \in \mathbb N : D(n, x) \}$, and $A \mapsto \sharp A$ is a bijection from the power set of $\mathbb N$ onto the set of real numbers at which $S$ holds.

## Depends on

- [Background theories in typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Computable relations are definable in the standard model of arithmetic](../../../proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/computable-relations-are-definable-in-the-standard-model.md)

## Expansion

A good expansion adds a page for the ternary digits of the numbers $\sharp A$: for every set $A$ of natural numbers, $d_n(\sharp A)$ is $1$ when $n \in A$ and $0$ otherwise, and $\sharp A$ is the least nonnegative real number $x$ such that $d_n(x) = 1$ holds for exactly the $n \in A$.

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Annals of Pure and Applied Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003 (not read; unverified); read in arXiv:0904.3482v3: §3.2, the coding of sets of natural numbers and the formulas defining it, pp. 24–26, where the source points to R. M. Smullyan, *Gödel's Incompleteness Theorems*, Oxford University Press, 1992, for a definition of exponentiation in first-order arithmetic. <https://arxiv.org/abs/0904.3482v3>
