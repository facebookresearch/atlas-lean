# Maps from finitely presented modules to flat modules factor through finite free modules

Let $R$ be a commutative ring with identity. If $P$ is a finitely presented $R$-module and $M$ is a flat $R$-module, every $R$-linear map $u:P\to M$ has a factorization

$$
P\xrightarrow{a}R^k\xrightarrow{b}M,\qquad u=b\circ a
$$

for some nonnegative integer $k$ and $R$-linear maps $a,b$. The rank and the two maps may depend on $u$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.81.2, Tag 058E](https://stacks.math.columbia.edu/tag/058E), the implication from flatness to factorization; the declaration does not assert the converse in this signature.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Theorem (9.24)(1),(3), p. 58, in the same direction.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Flat.exists_factorization_of_finitePresentation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L269 "Module.Flat.exists_factorization_of_finitePresentation").
