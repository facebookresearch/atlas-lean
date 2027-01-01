# Blichfeldt's theorem on lattice translates in a set of finite measure

Let $E$ be a real vector space of finite dimension $m$ with an additive Haar measure $\mu$, let $L\subseteq E$ be a lattice, a discrete subgroup that spans $E$, with a bounded measurable fundamental domain $F$ for the translations by $L$, and let $\operatorname{covol}(L)=\mu(F)$ be its covolume. Let $S\subseteq E$ be measurable with $\mu(S)<\infty$, and for $x\in E$ let $N_S(x)\in\{0,1,2,\dots,\infty\}$ be the number of the points of $S$ in $x+L$.

1. $\int_FN_S\,d\mu=\mu(S)$.
2. There is an $x\in F$ with $N_S(x)\ge\mu(S)/\operatorname{covol}(L)$. So if $\mu(S)>k\operatorname{covol}(L)$ for an integer $k\ge0$, then $S$ contains $k+1$ different points whose differences lie in $L$.
3. Let $m\ge1$, let $S$ be compact, and let $\mu(S)\ge k\operatorname{covol}(L)$ for an integer $k\ge1$. Then, too, $S$ contains $k+1$ different points whose differences lie in $L$.

## Depends on

- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [A fundamental domain for translates modulo null sets](../../../MeasureTheory/haar-measure/fundamental-domains/fundamental-domains-up-to-null-sets/a-fundamental-domain-for-translates-modulo-null.md)

## Proof depends on

- The integral of a countable sum of nonnegative measurable functions is the sum of the integrals (Mathlib, `MeasureTheory.lintegral_tsum`), with the invariance of $\mu$ under translations, for item 1; equivalently, the integral of a function over the space is the sum of its integrals over the translates of a fundamental domain (Mathlib, `MeasureTheory.IsAddFundamentalDomain.lintegral_eq_tsum''`, which main's `VanDerCorputClosedBodyCount.lean` uses for $\mathbb Z^n$)
- [Haar measure of a dilate](../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md), for item 3

## Expansion

Item 3 applies item 2 to slightly larger dilates of $S$ and takes a limit. A source check compares the statement with the places below.

## Sources

- J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959, Chapter III, Theorem I, for items 2 and 3.
- H. F. Blichfeldt, *A new principle in the geometry of numbers, with some applications*, Transactions of the American Mathematical Society 15 (1914), 227–235, as background.

The proof is derived here.
