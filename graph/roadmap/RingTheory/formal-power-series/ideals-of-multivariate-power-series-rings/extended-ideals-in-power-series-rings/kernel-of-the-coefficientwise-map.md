# The kernel of a coefficientwise map on formal power series

Let $f:R\to S$ be a unital homomorphism of commutative rings, and suppose its kernel $J$ is finitely generated as an ideal of $R$. For any variable set $\Sigma$, let $f_*:R[[X_i\mid i\in\Sigma]]\to S[[X_i\mid i\in\Sigma]]$ apply $f$ to every coefficient. Then

$$\ker(f_*)=J\,R[[X_i\mid i\in\Sigma]].$$

The right side is the ideal generated in the source power series ring by the constant images of $J$. This is a coefficientwise map between two series rings, not the map that extracts one constant coefficient. It need not be surjective.

## Sources

- Neil Epstein and Jay Shapiro, [*The Ohm–Rush Content Function*](https://arxiv.org/pdf/1405.3000v2), arXiv:1405.3000v2 (28 December 2014), §4, Definition 4.1 and Lemma 4.2, pp. 8–9, for the **one-variable, finitely generated ideal membership criterion only**. The kernel equality for a coefficient homomorphism and an arbitrary variable set is the pinned theorem, not an assertion attributed to that lemma.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.ker_map_of_fg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Ideal.lean#L75 "MvPowerSeries.ker_map_of_fg").
