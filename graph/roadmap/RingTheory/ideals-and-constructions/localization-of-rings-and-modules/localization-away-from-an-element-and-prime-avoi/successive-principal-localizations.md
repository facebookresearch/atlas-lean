# Successive principal localizations invert the product

Let $R,S,T$ be commutative semirings with identity, with algebra structures given by $i:R\to S$, $j:S\to T$ and $k:R\to T$ satisfying $k=j\circ i$. Let $x,y\in R$. Suppose $S$ is a localization of $R$ at the powers of $x$ and $T$ is a localization of $S$ at the powers of $i(y)$. Then $T$, via $k$, is a localization of $R$ at the powers of $xy$. The powers include the zeroth power. Neither element is required to be nonzero.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`IsLocalization.Away.mul'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Away/Basic.lean#L305-L308).
