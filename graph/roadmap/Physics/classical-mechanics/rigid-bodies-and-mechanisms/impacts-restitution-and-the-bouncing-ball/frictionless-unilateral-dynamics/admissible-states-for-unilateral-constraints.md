# Admissible states for unilateral constraints

Let $Q$ be an open configuration domain in $\mathbb R^d$, with $d\ge 1$. Let $\phi_1,\ldots,\phi_n:Q\to\mathbb R$ be differentiable gap functions. A configuration $q$ is feasible when every $\phi_\alpha(q)\ge 0$. Its active set is $J(q)=\{\alpha:\phi_\alpha(q)=0\}$. Require the covectors $d\phi_\alpha(q)$ for $\alpha\in J(q)$ to be linearly independent at every feasible $q$.

An **admissible state** is a feasible $q$ together with a velocity $v$ in the cone

$$
V(q)=\{w\in\mathbb R^d:d\phi_\alpha(q)[w]\ge 0\text{ for every }\alpha\in J(q)\}.
$$

With no active constraints all velocities are allowed.

## Depends on

- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Sources

- P. Ballard and A. Charles, [*An overview of the formulation, existence and uniqueness issues for the initial value problem raised by the dynamics of discrete systems with unilateral contact and dry friction*](https://comptes-rendus.academie-sciences.fr/mecanique/item/10.1016/j.crme.2017.12.010.pdf#page=8), *C. R. Mécanique* 346 (2018), §4.1, pp. 227–228, for the coordinates; §4.2, p. 229, for the active set, independence and velocity cone; §4.3, p. 230, immediately before Problem P3, for the initial state.
