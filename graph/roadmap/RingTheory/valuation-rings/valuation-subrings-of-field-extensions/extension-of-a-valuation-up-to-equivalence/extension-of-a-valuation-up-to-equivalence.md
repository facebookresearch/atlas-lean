# Extension of a valuation up to equivalence

Let $R$ be a commutative ring and $A$ a ring with an $R$-algebra structure and structure map $f:R\to A$. Let $v$ on $R$ and $w$ on $A$ be multiplicative valuations, with possibly different linearly ordered commutative monoids with zero as targets. By definition, $w$ extends $v$ up to equivalence exactly when the pullback of $w$ along $f$ gives the same comparisons as $v$: for all $x,y\in R$, $v(x)\le v(y)$ if and only if $w(f(x))\le w(f(y))$.

## Sources

- Mathlib, [`Valuation.HasExtension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Extension.lean#L67 "Valuation.HasExtension").
