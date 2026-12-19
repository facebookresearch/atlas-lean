# Graded rings, graded modules, and homogeneous elements

A graded ring is a [ring](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) $S$ together with additive subgroups $S_d$ of its
[abelian group](../../../GroupTheory/group-basics/abelian-group.md) under addition, one for each integer $d \geq 0$, whose direct sum is $S$,

$$
S = \bigoplus_{d \geq 0} S_d,
$$

and with $S_d S_e \subseteq S_{d+e}$ for all $d,e \geq 0$.

For a graded ring $S$, a graded module over it is an $S$-[module](../../../Algebra/modules/module.md) $M$ together with additive subgroups $M_n$, one for each
integer $n$, whose direct sum is $M$,

$$
M = \bigoplus_{n \in \mathbb Z} M_n,
$$

and with $S_d M_e \subseteq M_{d+e}$ whenever $d \geq 0$ and $e \in \mathbb Z$.

The homogeneous elements of $S$ are those lying in some $S_d$ with $d \geq 0$; those of $M$ are the elements lying in some $M_n$ with $n \in \mathbb Z$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Module over a semiring](../../../Algebra/modules/module.md)

## Proof depends on

None.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.56 (Graded rings), tag 00JL, <https://stacks.math.columbia.edu/tag/00JL>.
