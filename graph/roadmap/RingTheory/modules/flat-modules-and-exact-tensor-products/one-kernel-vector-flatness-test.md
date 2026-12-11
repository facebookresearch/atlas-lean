# Testing flatness by a factorization that kills one kernel vector

Let $M$ be a module over a commutative ring $R$ with identity. Flatness of $M$ is equivalent to the following test. For any $n\geq0$, any linear map $u:R^n\to M$, and any $v\in R^n$ with $u(v)=0$, there are $k\geq0$ and linear maps

$$
R^n\xrightarrow{a}R^k\xrightarrow{b}M
$$

such that $b\circ a=u$ and $a(v)=0$. The first map must kill the specified vector; it is not required to kill the whole kernel of $u$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.81.1(1),(2), Tag 058D](https://stacks.math.columbia.edu/tag/058D), the single-vector factorization equivalence.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Theorem (9.24)(1),(4), p. 58, and the coordinate interpretation in the solution to Exercise (9.25), p. 191.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Flat.iff_forall_exists_factorization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L196 "Module.Flat.iff_forall_exists_factorization").
