# Factoring through a finite free module while killing a prescribed image

Fix a commutative unital ring $R$ and a flat $R$-module $M$. Suppose $K$ is a finitely generated $R$-module, $N$ is a finitely generated free $R$-module, and $f:K\to N$ and $u:N\to M$ are linear maps satisfying $u\circ f=0$. Then for some $k\geq0$ there are $R$-linear maps $a:N\to R^k$ and $b:R^k\to M$ with

$$
b\circ a=u,\qquad a\circ f=0.
$$

The module $K$ need not be free and $f$ need not be injective.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.81.1(1),(4), Tag 058D](https://stacks.math.columbia.edu/tag/058D), for a finite-rank coordinate module and a finitely generated submodule of its kernel. The declaration uses the image of a map from a finitely generated module and allows an arbitrary finite free source for $u$.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Theorem (9.24)(5),(6), p. 58, for finitely many simultaneous relations and a composable pair with free coordinate modules.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Flat.exists_factorization_of_comp_eq_zero_of_free](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L255 "Module.Flat.exists_factorization_of_comp_eq_zero_of_free").
