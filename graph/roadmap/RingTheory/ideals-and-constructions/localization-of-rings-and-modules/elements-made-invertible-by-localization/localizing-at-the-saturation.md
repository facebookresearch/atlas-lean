# Localizing at the saturation gives the same localization property

Let $R$ and $A$ be commutative rings with identity, with a fixed unital homomorphism $\iota:R\to A$. Let $S\subseteq R$ be multiplicatively closed and contain $1$. Form $\operatorname{Sat}(S)$ by taking all divisors in $R$ of elements of $S$.

The map $\iota$ exhibits $A$ as a localization of $R$ at $\operatorname{Sat}(S)$ if and only if it exhibits $A$ as a localization of $R$ at $S$.

The target and the structure map stay fixed in this equivalence. It is not an assertion that every element of the saturated set already belonged to the original one.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (11.9)(4), p. 67, and its universal-property argument on p. 196, for the comparison with the saturated set. The exercise is stated with $S\subseteq T$; the displayed property here concerns $S$ and its own saturation.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalization.saturation_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Saturation.lean#L32 "IsLocalization.saturation_iff").
