# Finite coefficient support implies restrictedness

Let $R$ be a normed ring, let $S$ be any set of variables, and let $f$ have coefficients $a_t$ indexed by the finitely supported exponents on $S$. Suppose that the set of $t$ for which $a_t\ne0$ is finite. Then $f$ is restricted for every choice of real weights $c:S\to\mathbb R$. The hypothesis is on the support of the entire coefficient family, not on the support of a single exponent.

For the coefficient condition, see [Restrictedness as decay outside finite sets of monomials](weighted-decay.md).

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727, fall 2004 (PDF dated 23 September 2004), p. 1, “Tate algebras,” for the finite-exception test and the polynomial span of monomials in the standard Tate algebra; the arbitrary weights and variable set are from the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.isRestricted_of_finite_support](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Restricted.lean#L72 "MvPowerSeries.isRestricted_of_finite_support").
