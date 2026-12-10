# Restriction of a group representation to a subgroup

Let $H$ be a subgroup of a finite group $G$ and let $\rho$ represent $G$ on a module $U$ over a commutative ring $R$ with identity. The restriction $\operatorname{Res}^G_H U$ has underlying $R$-module $U$ and action $h\cdot u=\rho(h)u$ for $h\in H$.

## Depends on

- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

None.

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §4.3, p. 58, paragraph before Lemma 4.3.7; §1.1, pp. 1–2, for the coefficient ring and the left-action convention.
- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Rep.res`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Rep/Res.lean#L42 "Rep.res"), for restriction along a monoid homomorphism.
