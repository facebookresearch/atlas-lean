# Boundedness of weighted coefficients

Let $R$ be a unital semiring, $S$ a set, $v:R\to\mathbb R$ any function and $c:S\to\mathbb R$ any weights. A formal power series $f$ has **bounded weighted coefficients** if there is a real number $B$ such that every finite-support exponent $t:S\to\mathbb N$ satisfies

$$
 v(a_t)\prod_{s\in\operatorname{supp}(t)}c(s)^{t(s)}\le B,
$$

where $a_t$ is the coefficient of $f$ at $t$. Only an upper bound is required: the definition asks neither that the coefficients tend to zero after weighting nor that one of them attains the bound.

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727 (fall 2004, PDF dated 23 September 2004), “Tate algebras,” p. 1, for the stronger decay condition ensuring that the unweighted coefficient sizes have a maximum in the standard Tate algebra.
- Xavier Caruso, Tristan Vaccon and Thibaut Verron, [*Gröbner bases over Tate algebras*](https://arxiv.org/pdf/1901.09574v1), arXiv:1901.09574v1 (28 January 2019), §2.1, Definition 2.1 and the paragraph giving the Gauss valuation, PDF p. 2, for the logarithmic form with finitely many variables, rational log-radii and convergent series over a complete discretely valued field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.HasGaussNorm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/GaussNorm.lean#L62 "MvPowerSeries.HasGaussNorm").
