# Smith normal form

Let $R$ be a principal ideal domain, $M$ a finitely generated free $R$-module and $N$ a submodule of $M$. Then there are natural numbers $n \le m$, a basis $e_0, \dots, e_{m-1}$ of $M$, a basis $f_0, \dots, f_{n-1}$ of $N$ and nonzero $a_0, \dots, a_{n-1} \in R$ such that $f_i = a_i e_i$ for every $i < n$ and $a_i \mid a_{i+1}$ whenever $i + 1 < n$.

## Idea

In matrix language, every matrix over a principal ideal domain can be brought by invertible row and column operations to a diagonal matrix whose diagonal entries divide each other. Over $\mathbb{Z}$ the operations are those of Gaussian elimination with integer multipliers, combined with the Euclidean algorithm to make the corner entry divide the others. The theorem gives aligned bases of a free module and of any submodule. Applied to a presentation of a finitely generated module, it proves the structure theorem: a finitely generated abelian group is $\mathbb{Z}^r \oplus \mathbb{Z}/a_0 \oplus \dots \oplus \mathbb{Z}/a_{n-1}$ with $a_0 \mid a_1 \mid \cdots$. Over $K[x]$ it gives the rational canonical form of a matrix.

## Statements

- [Smith normal form](smith-normal-form.md)
- [Computing the Smith normal form of an integer matrix](computing-the-smith-normal-form-of-an-integer-matrix.md)
- [Smith normal form with a divisibility chain](exists-smith-normal-form-dvd-chain.md): the same statement under its descriptive name; the main statement is derived from it
- [Submodules of a finite free PID module have finite bases](submodules-of-finite-free-modules-over-a-pid.md)
- [A submodule basis has at most as many elements as an ambient basis](comparing-basis-sizes-for-a-submodule.md)
- [Aligned bases for a submodule](aligned-bases-for-a-submodule.md)
- [Full rank in a tower of submodules](full-rank-in-a-tower-of-submodules.md)
- [Combining bases of a submodule and its quotient](combining-bases-of-a-submodule-and-its-quotient.md)
- [A full-rank submodule is characterized by its torsion quotient](full-rank-iff-the-quotient-is-torsion.md)
- [The determinant gives the index of a full-rank integer submodule](index-of-a-full-rank-integer-submodule.md)
- [A unit determinant tests whether a family is a basis](basis-test-by-a-unit-determinant.md)
- [Free and prime-power parts of a finitely generated PID module](free-and-torsion-parts-over-a-pid.md)

## Related results

- [A finitely generated torsion-free module over a principal ideal domain is free](../finite-torsion-free-module-pid-free.md)
- [Structure theorem for finitely generated modules over a principal ideal domain, invariant factor form](../../../../Algebra/modules/structure-theorem-invariant-factor-form.md)
- [Uniqueness of the rank and the invariant factors over a principal ideal domain](../../../../Algebra/modules/uniqueness-of-invariant-factors.md)
- [Fundamental theorem of finitely generated abelian groups, invariant factor form](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md)
- [From elementary divisors to invariant factors](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/elementary-divisors-equiv-invariant-fact.md)
- [Uniqueness of elementary divisors](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/elementary-divisors-unique.md)
