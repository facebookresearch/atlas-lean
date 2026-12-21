# Ideal filtrations and the adic filtration

Fix an ideal $I$ in a commutative ring $A$ with identity and an $A$-module $M$.
An $I$-filtration of $M$, indexed here by the nonnegative integers, is a sequence of submodules
$(F_n)_{n\geq 0}$ with $F_0=M$ and

$$
I F_n\subseteq F_{n+1}\subseteq F_n \qquad(n\geq 0).
$$

The $I$-adic filtration is the choice $F_n=I^nM$, with $I^0=A$.
Here $I F_n$ consists of finite sums of products $ax$ with $a\in I$ and $x\in F_n$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Submodule](../../../../../Algebra/modules/submodule.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, [September 3, 2012 version](https://web.mit.edu/18.705/www/12Nts.pdf), §20.11, p. 103.
