# The inverse of a Hahn series from its normalized leading term

Let $K$ be a field and $G$ a linearly ordered abelian group with translation-invariant order. For a nonzero Hahn series $x$ over $K$ on $G$, write $a$ for its least exponent and $c$ for its coefficient there. Set $u=c^{-1}T^{-a}$, a single monomial. The inverse of $x$ is

$$x^{-1}=u\sum_{n\ge0}(1-ux)^n.$$

Here $ux$ has leading term $1$, so its difference from $1$ has positive order (including $+\infty$ when the difference vanishes). The sum is the formal geometric sum, not a limit for a specified topology.

The pinned inverse operation is total, with $0^{-1}=0$. More precisely, its power family uses the actual powers of an argument of positive order, and otherwise uses $1,0,0,\ldots$. At $x=0$ the conventions $a=0$, $c=0$, and $0^{-1}=0$ give $u=0$; the power family at $1-ux=1$ has this latter value and the entire expression is zero. This does not assert that the ordinary geometric sum at $1$ exists.

## Related results

- [A countable allowance for the support of an inverse](https://github.com/facebookresearch/atlas-lean/blob/858ae4859ada2b77f01f7b02894da1ff9ba715c4/graph/roadmap/RingTheory/formal-power-series/hahn-series/cardinality-and-support-of-hahn-series/bound-for-an-inverse.md)

## Sources

- Jörn Müller and Alexander Strohmaier, [*The theory of Hahn-meromorphic functions, a holomorphic Fredholm theorem, and its applications*](https://msp.org/apde/2014/7-3/apde-v7-n3-p08-p.pdf), *Analysis & PDE* 7 (2014), §2, paragraph following Proposition 2.2, pp. 747–748, for the positive-order geometric inverse over an ordered exponent group. The normalization and total convention at zero are those of the pinned formula.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.inv_def](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L868-L872 "HahnSeries.inv_def"), generated from the displayed inverse operation.
