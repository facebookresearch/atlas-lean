# The conormal module as an ideal modulo its square

Let $I$ be an ideal of a commutative ring $R$ with identity. Its **conormal module** is the quotient $I/I^2$: its representatives lie in $I$, and two representatives define the same class when their difference belongs to $I^2$. Here $I^2$ consists of finite sums of products of two members of $I$ and is taken as a submodule of $I$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.149.3 (Tag 04ED)](https://stacks.math.columbia.edu/tag/04ED), for the identification of the conormal module of the quotient with $I/I^2$.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §(4.6), p. 19, for the general quotient-module construction used with these two submodules.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.Cotangent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Cotangent.lean#L41 "Ideal.Cotangent").
