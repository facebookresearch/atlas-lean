# The completion of a local ring at its finitely generated maximal ideal is local

Let $(R,\mathfrak m)$ be a commutative local ring with identity. If $\mathfrak m$ is finitely generated as an ideal of $R$, then $\widehat R=\varprojlim_n R/\mathfrak m^n$ is a local ring. Completeness of $R$ is not assumed, nor need all ideals of $R$ be finitely generated.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, Proposition (22.13), p. 133, for locality on completing at a maximal ideal. The proposition does not require the original ring to be local; the pinned statement uses the local, finitely generated maximal-ideal hypotheses above.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdicCompletion.isLocalRing_of_fg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/LocalRing.lean#L77 "AdicCompletion.isLocalRing_of_fg").
