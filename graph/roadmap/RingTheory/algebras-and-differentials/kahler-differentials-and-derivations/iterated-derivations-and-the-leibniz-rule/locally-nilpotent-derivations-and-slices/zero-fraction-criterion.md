# When a fraction vanishes in a localization

Let $R$ be a commutative semiring with identity and $S\subseteq R$ a multiplicative submonoid, possibly containing zero. Let $T$ be a commutative $R$-algebra that is a localization of $R$ at $S$, with structure map $\iota:R\to T$. For $x\in R$ and $s\in S$, write $x/s=\iota(x)\iota(s)^{-1}$ in $T$. Then

$$ \frac{x}{s}=0 \quad\Longleftrightarrow\quad tx=0\text{ in }R\text{ for some }t\in S. $$

## Sources

- The Mathlib Community, *Mathlib* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalization.mk'_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Defs.lean#L332 "IsLocalization.mk'_eq_zero_iff").
