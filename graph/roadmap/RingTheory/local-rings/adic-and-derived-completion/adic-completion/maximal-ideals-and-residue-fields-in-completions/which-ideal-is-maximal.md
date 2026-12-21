# The completed local ring has the extended maximal ideal

Let $(R,\mathfrak m)$ be a commutative local ring with finitely generated maximal ideal. Write $\iota:R\to\widehat R$ for the map to its $\mathfrak m$-adic completion. The unique maximal ideal of $\widehat R$ is

$$\mathfrak m\widehat R=(\,\iota(a)\mid a\in\mathfrak m\,).$$

The right-hand side is an ideal **generated** in the completed ring, not just the set of images of elements of $\mathfrak m$. No Noetherian hypothesis is imposed.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, Proposition (22.13), p. 133, identifies the maximal ideal as the completed ideal; Corollary (22.22)(2), p. 135, identifies that ideal with the extended ideal in the Noetherian case. The stated equality with only finite generation of the maximal ideal is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdicCompletion.maximalIdeal_eq_map_of_fg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/LocalRing.lean#L87 "AdicCompletion.maximalIdeal_eq_map_of_fg").
