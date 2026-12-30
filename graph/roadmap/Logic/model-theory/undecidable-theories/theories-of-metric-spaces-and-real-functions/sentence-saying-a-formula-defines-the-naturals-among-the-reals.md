# A sentence saying that a formula defines the natural numbers among the reals

Let $\mathcal L$ be a many-sorted first-order language, in the sense of [typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md), with a sort $R$ carrying constants $0$ and $1$ and functions $+$ and $\times$, and let $\nu(x)$ be an $\mathcal L$-formula whose only free variable $x$ has sort $R$. Write $\mathrm{Peano}$ for the $\mathcal L$-sentence that is the conjunction of the following three sentences, in which $a \ge b$ abbreviates $\exists w\,(a = b + w \times w)$, the order of the real field written with its operations, and $|a - b| \ge 1$ abbreviates $a \ge b + 1 \vee b \ge a + 1$:

- $\nu(0)$;
- for all $x$, $\nu(x)$ implies $x \ge 0$ and $\nu(x + 1)$;
- for all $x, y$, if $\nu(x)$ and $\nu(y)$ hold and $x \ne y$, then $|x - y| \ge 1$.

Then in every $\mathcal L$-structure in which $R$ with $0$, $1$, $+$ and $\times$ is the [field](../../../../Algebra/rings-and-fields/field.md) of real numbers, $\mathrm{Peano}$ holds exactly when $\nu(x)$ holds for precisely the natural numbers $x$.

## Depends on

- [Background theories in typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [The interval test for the integer floor](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/the-interval-test-for-the-integer-floor/statement.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Expansion

A good expansion adds a page stating that the real numbers have an integer floor: every real number $x$ has an integer $\lfloor x \rfloor$ with $\lfloor x \rfloor \le x \lt \lfloor x \rfloor + 1$, as in Mathlib's `Archimedean.floorRing` applied to `Real.instArchimedean`. The interval test for the integer floor, already among the proof dependencies, characterizes $\lfloor x \rfloor$ in a ring that comes with a floor and does not give the real numbers one.

## Sources

The equivalence is derived here; the sentence $\mathrm{Peano}$ is that of the source.

- R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Annals of Pure and Applied Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003 (not read; unverified); read in arXiv:0904.3482v3: §3.1, the sentence Peano, p. 23. <https://arxiv.org/abs/0904.3482v3>
