# Extension of a valuation up to equivalence

Let $R$ be a commutative ring and $A$ a ring with an $R$-algebra structure and structure map $f:R\to A$. Let $v$ on $R$ and $w$ on $A$ be multiplicative valuations, with possibly different linearly ordered commutative monoids with zero as targets. By definition, $w$ extends $v$ up to equivalence exactly when the pullback of $w$ along $f$ gives the same comparisons as $v$: for all $x,y\in R$, $v(x)\le v(y)$ if and only if $w(f(x))\le w(f(y))$.

## Idea

Asking for equal values would require a common value monoid. Comparisons instead let two valuations describe the same relative sizes without choosing such an identification.

## Statements

- [Extension of a valuation up to equivalence (`Valuation.HasExtension`)](extension-of-a-valuation-up-to-equivalence.md).
