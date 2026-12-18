# The height of a maximal polynomial ideal exceeds its contraction height by one

Let $R$ be a commutative Noetherian ring with identity. Suppose $P$ is a maximal ideal of $R[X]$, and let $p$ be its contraction to $R$ along the constant-polynomial map. Then

$$\operatorname{ht}_{R[X]}(P)=\operatorname{ht}_{R}(p)+1.$$

Maximality is assumed for $P$ in the polynomial ring. There is no extra requirement that $p$ be maximal in $R$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, solution to Exercise (21.18), p. 232, equation (21.18.1) and the identification of the local fiber with a localization of a one-variable polynomial ring over a field. The pinned equality specializes the fiber computation to a maximal ideal upstairs.
- The Stacks Project, *Commutative Algebra*, `algebra.tex`, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, lines 27659–27665 (not read; unverified).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.height_eq_height_add_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Polynomial.lean#L81 "Polynomial.height_eq_height_add_one").
