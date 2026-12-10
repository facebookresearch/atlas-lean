# Nilradical of a commutative ring

Let $R$ be a commutative ring with identity. An element $x \in R$ is *nilpotent* if $x^n = 0$ for some integer $n \ge 1$. The *nilradical* $\operatorname{nil}(R)$ of $R$ is the set of nilpotent elements of $R$, that is, the [radical](../products-and-powers-of-ideals/radical-of-ideal.md) $\sqrt{\langle 0 \rangle}$ of the zero ideal.

## Depends on

- [Radical of an ideal](../products-and-powers-of-ideals/radical-of-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Remarks

- Mathlib defines the nilradical of a commutative semiring as the radical of its zero ideal: [nilradical](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/Lemmas.lean#L47 "nilradical").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, (3.22) (Nilradical), p. 14.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, p. 5.
