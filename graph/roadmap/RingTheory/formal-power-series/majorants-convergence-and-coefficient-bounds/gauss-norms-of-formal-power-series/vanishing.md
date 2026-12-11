# When a zero Gauss value detects the zero series

Let $R$ be a unital semiring and $f$ a formal power series in variables indexed by a set $S$. Suppose $v:R\to\mathbb R$ is nonnegative and $v(a)=0$ holds exactly for $a=0$. Take strictly positive weights $c(s)$ for all $s\in S$. For a finite-support exponent $t$, write $c^t=\prod_{s\in\operatorname{supp}(t)}c(s)^{t(s)}$ and $a_t$ for the coefficient of $f$ at $t$. If the terms $v(a_t)c^t$ are bounded above, then

$$
 \sup_t v(a_t)c^t=0\quad\Longleftrightarrow\quad f=0.
$$

Neither a product law nor a triangle inequality for $v$ is assumed.

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727 (fall 2004, PDF dated 23 September 2004), “Tate algebras,” p. 1, for definiteness of the unit-radius coefficient norm on the standard Tate algebra. The pinned result uses only detection of zero, nonnegativity, positive weights and boundedness, rather than a valued field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.gaussNorm_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/GaussNorm.lean#L80 "MvPowerSeries.gaussNorm_eq_zero_iff").
