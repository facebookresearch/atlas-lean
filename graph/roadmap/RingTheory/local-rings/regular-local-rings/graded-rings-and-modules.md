# Graded rings, graded modules, and homogeneous elements

A graded ring is a [ring](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) $S$ endowed with a direct sum decomposition of its underlying
[abelian group](../../../GroupTheory/group-basics/abelian-group.md)

$$
S = \bigoplus_{d \geq 0} S_d
$$

such that $S_d S_e \subseteq S_{d+e}$ for all $d,e \geq 0$.

A graded module over $S$ is an $S$-[module](../../../Algebra/modules/module.md) $M$ endowed with a direct sum decomposition of
its underlying abelian group

$$
M = \bigoplus_{n \in \mathbb Z} M_n
$$

such that $S_d M_e \subseteq M_{d+e}$ for all $d \geq 0$ and $e \in \mathbb Z$.

An element $f \in S$ is homogeneous if $f \in S_d$ for some $d \geq 0$.
An element $x \in M$ is homogeneous if $x \in M_n$ for some $n \in \mathbb Z$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Module over a semiring](../../../Algebra/modules/module.md)

## Proof depends on

None.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.56 (Graded rings), tag 00JL, <https://stacks.math.columbia.edu/tag/00JL>.
