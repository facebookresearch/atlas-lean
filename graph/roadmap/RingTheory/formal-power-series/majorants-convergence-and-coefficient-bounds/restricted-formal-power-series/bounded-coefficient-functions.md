# Transporting restrictedness by a bound on coefficients

Let $R$ and $R'$ be normed rings, let $S$ be a set of variables, and fix real weights $c:S\to\mathbb R$. Suppose a function $u:R\to R'$ and a real number $C$ satisfy

$$
\lVert u(x)\rVert\le C\lVert x\rVert\qquad(x\in R).
$$

If $f$ is restricted at $c$ with coefficients $a_t$, then the series over $R'$ whose coefficient at $t$ is $u(a_t)$ is restricted at the same $c$. No additive or multiplicative law for $u$ is assumed.

For the coefficient condition, see [Restrictedness as decay outside finite sets of monomials](weighted-decay.md).

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727, fall 2004 (PDF dated 23 September 2004), p. 1, “Tate algebras,” for the coefficient decay condition in the unit-weight field case. The transport theorem for an arbitrary coefficient function satisfying the displayed bound is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.isRestricted_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Restricted.lean#L97 "MvPowerSeries.isRestricted_map").
