# The annihilator cuts out the support of a finite module

For a finitely generated module $M$ over a commutative ring $R$ with identity, one has

$$
\operatorname{Supp}_R(M)=V(\operatorname{Ann}_R(M)).
$$

On the left, the support is the set of prime ideals $P$ for which $M_P\ne0$. The set on the right consists of the primes containing the ideal of scalars that annihilate all of $M$. Finite generation is a condition on the module; the coefficient ring need not be Noetherian.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (13.27)(3), p. 80, equality in the finitely generated case.
- The Stacks Project, *Commutative Algebra*, [Tag 00L2](https://stacks.math.columbia.edu/tag/00L2), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.40.5, the description as a zero locus.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.support_eq_zeroLocus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Support.lean#L215 "Module.support_eq_zeroLocus").
