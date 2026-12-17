# An exponent that attains the Gauss value

Let $R$ be a unital ring, $S$ a set, $f$ a formal power series with coefficients $a_t\in R$, and $v:R\to\mathbb R$, $c:S\to\mathbb R$ arbitrary functions. For finite-support exponents write $c^t=\prod_{s\in\operatorname{supp}(t)}c(s)^{t(s)}$, and let $G(f)$ be the real supremum of the terms $v(a_t)c^t$, taken to be zero if they are unbounded above. A specified exponent $i$ **attains the Gauss value** if

$$
 v(a_i)c^i=G(f).
$$

This predicate is an equality for the given index. It does not itself impose boundedness or assert that an attaining index exists.

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727 (fall 2004, PDF dated 23 September 2004), “Tate algebras,” p. 1, and proof of Lemma 1(c), p. 2, for the actual maximum in finitely many variables at unit radius when coefficients tend to zero. Boundedness and convergence are not hypotheses of the formal predicate.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.AchievesGaussNorm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/GaussNorm.lean#L169 "MvPowerSeries.AchievesGaussNorm").
