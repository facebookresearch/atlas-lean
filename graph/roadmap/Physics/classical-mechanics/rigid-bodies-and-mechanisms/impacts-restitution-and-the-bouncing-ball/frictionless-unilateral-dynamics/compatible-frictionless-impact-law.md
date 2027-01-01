# Compatible frictionless impact law

At a feasible configuration $q$ let $M(q)$ be the symmetric positive definite kinetic matrix. Write $J(q)$ for the active indices of the gap functions $\phi_\alpha$ and $V(q)$ for the admissible velocity cone. A **compatible frictionless impact law** is a map $F$ assigning a velocity $w=F(q,v)$ to each such $q$ and input velocity $v\in\mathbb R^d$ subject to three conditions:

1. $w\in V(q)$.
2. There are numbers $a_\alpha\ge 0$ such that $M(q)(w-v)=\sum_{\alpha\in J(q)}a_\alpha d\phi_\alpha(q)$. The empty sum is zero.
3. $w^\top M(q)w\le v^\top M(q)v$.

The second condition concerns the impulse as a covector. The third compares the kinetic energies immediately after and before the impact.

## Depends on

- [Admissible states for unilateral constraints](admissible-states-for-unilateral-constraints.md)
- [Positive definite matrix](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)

## Sources

- P. Ballard and A. Charles, [*An overview of the formulation, existence and uniqueness issues for the initial value problem raised by the dynamics of discrete systems with unilateral contact and dry friction*](https://comptes-rendus.academie-sciences.fr/mecanique/item/10.1016/j.crme.2017.12.010.pdf#page=8), *C. R. Mécanique* 346 (2018), §4.1, p. 228, for the kinetic form; §4.2, p. 229, conditions (i)–(iii), for the outgoing velocity, normal impulse and energy bound.
