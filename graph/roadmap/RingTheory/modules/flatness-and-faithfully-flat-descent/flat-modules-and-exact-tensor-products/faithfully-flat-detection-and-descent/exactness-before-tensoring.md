# A faithfully flat tensor factor reflects exactness

Let $F$ be a faithfully flat module over a commutative ring $R$ with identity. Take any two composable $R$-linear maps $U\xrightarrow{u}V\xrightarrow{v}W$. Suppose

$$
\operatorname{im}(1_F\otimes u)=\ker(1_F\otimes v)
\quad\text{in } F\otimes_R V.
$$

Then $\operatorname{im}u=\ker v$ in $V$. Exactness is tested at the middle module; one need not assume in advance that $v\circ u=0$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (9.4)(1),(4) and (9.5), p. 55, and solution on p. 188, which recovers the zero composite as part of the argument.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.39.1(2), Tag 00HB](https://stacks.math.columbia.edu/tag/00HB), for the exactness test when the given maps form a complex.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.FaithfullyFlat.lTensor_reflects_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Basic.lean#L361 "Module.FaithfullyFlat.lTensor_reflects_exact").
