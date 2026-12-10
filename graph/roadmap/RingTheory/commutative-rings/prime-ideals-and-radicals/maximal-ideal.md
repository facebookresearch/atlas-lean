# Maximal ideal of a commutative ring

Let $R$ be a commutative ring with identity. An ideal $\mathfrak m$ of $R$ is *maximal* if $\mathfrak m \ne R$ and there is no ideal $\mathfrak a$ of $R$ with $\mathfrak m \subsetneq \mathfrak a \subsetneq R$; that is, $\mathfrak m$ is a maximal element, for inclusion, of the set of proper ideals of $R$.

## Depends on

- [Ideal of a ring](../ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Remarks

- Mathlib defines maximal ideals for every semiring, as the coatoms of its lattice of ideals (left ideals when the semiring is not commutative): [Ideal.IsMaximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maximal.lean#L46 "Ideal.IsMaximal").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, Definition (2.13), p. 8.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, p. 4.
