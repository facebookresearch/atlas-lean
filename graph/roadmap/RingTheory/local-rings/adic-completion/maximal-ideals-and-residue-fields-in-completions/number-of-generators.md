# Completion preserves the minimal number of maximal-ideal generators

Let $(R,\mathfrak m)$ be a commutative Noetherian local ring, and let $\mathfrak n$ be the maximal ideal of the $\mathfrak m$-adic completion $\widehat R$. For a finitely generated ideal $J$ of a ring $S$, let $\mu_S(J)$ be the least size of a set generating $J$ as an ideal of $S$. Then

$$\mu_{\widehat R}(\mathfrak n)=\mu_R(\mathfrak m).$$

The two minima count generators over their respective rings. The empty set is allowed for the zero ideal, so the field case is included.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, Exercise (22.14)(3), p. 133, with its solution on p. 234: in the argument about regularity the two maximal ideals have the same minimal number of generators. The pinned statement is the equality of generator counts, not the full regularity criterion.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdicCompletion.spanFinrank_maximalIdeal_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/LocalRing.lean#L155 "AdicCompletion.spanFinrank_maximalIdeal_eq").
