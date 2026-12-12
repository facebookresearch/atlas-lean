# Localizing relative differentials together with the base and the algebra

Let $R,S,A,B$ be commutative rings with identity in a square with $R\to S$, $R\to A$, $S\to B$, and $i:A\to B$. Both composites $R\to B$ are the specified structure map. Let $U$ be a multiplicative submonoid of $R$. Suppose $S$ realizes the localization of $R$ at $U$ and $B$ realizes the localization of $A$ at the image of $U$ in $A$.

Let $u:\Omega_{A/R}\to\Omega_{B/S}$ be the natural map on Kähler differentials, viewed as an $R$-linear map. Then $u$ exhibits $\Omega_{B/S}$ as the localization of the $R$-module $\Omega_{A/R}$ at $U$. Explicitly:

- Multiplication by each $t\in U$ acts invertibly on $\Omega_{B/S}$.
- For every $\eta\in\Omega_{B/S}$ there are $t\in U$ and $\omega\in\Omega_{A/R}$ such that $t\eta=u(\omega)$.
- If $u(\omega_1)=u(\omega_2)$, then there is $t\in U$ such that $t\omega_1=t\omega_2$ in $\Omega_{A/R}$.

The two localizations invert elements from the same submonoid of the base; neither structure map is assumed injective.

## Sources

- The Stacks Project, [Lemma 10.131.8 (Tag 00RT)](https://stacks.math.columbia.edu/tag/00RT), statement revision `6039c6686eb5b501d64d8673e62c59050486a9ed`, for localizing the algebra and for changing to a localized base once its denominators act invertibly. The three module-localization conditions above spell out the pinned statement.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [KaehlerDifferential.isLocalizedModule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/TensorProduct.lean#L221 "KaehlerDifferential.isLocalizedModule").
