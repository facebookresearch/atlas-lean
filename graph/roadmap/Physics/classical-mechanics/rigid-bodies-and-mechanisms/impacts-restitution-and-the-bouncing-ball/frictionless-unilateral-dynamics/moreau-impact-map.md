# Moreau impact map

Fix a restitution coefficient $e\in[0,1]$. At each feasible configuration $q$ equip the velocity space $\mathbb R^d$ with the inner product $\langle u,v\rangle_q=u^\top M(q)v$, where $M(q)$ is symmetric positive definite. Write $V(q)$ for the admissible velocity cone, $N(q)=V(q)^\circ$ for its negative polar in this inner product, and $P^q_C$ for nearest-point projection onto a nonempty closed convex set $C$ in this metric.

The **Moreau impact map** is

$$
F_e(q,v)=P^q_{V(q)}v-eP^q_{N(q)}v\qquad(v\in\mathbb R^d).
$$

## Depends on

- [Admissible states for unilateral constraints](admissible-states-for-unilateral-constraints.md)
- [Positive definite matrix](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Negative polar cone](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/polar-cone.md)
- [Nearest-point projection onto a convex set](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)

## Related topics

- [Moreau decomposition](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/moreau-decomposition.md)
- [Compatible frictionless impact law](compatible-frictionless-impact-law.md)

## Sources

- P. Ballard and A. Charles, [*An overview of the formulation, existence and uniqueness issues for the initial value problem raised by the dynamics of discrete systems with unilateral contact and dry friction*](https://comptes-rendus.academie-sciences.fr/mecanique/item/10.1016/j.crme.2017.12.010.pdf#page=8), *C. R. Mécanique* 346 (2018), §4.2, p. 229, the two polar cones and equation (4), including the range of $e$.
