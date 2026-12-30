# Product balance gives a collision invariant for the logarithm

Fix a position in a homogeneous gas of particles of unit mass. Let $f:\mathbb R^3\to(0,\infty)$ be the one-particle velocity density there, so momentum and velocity have the same coordinates. Write $v,v_*$ for the incoming velocities in an elastic binary collision and $v',v'_*$ for the outgoing velocities.

Suppose the incoming and outgoing products agree for every such collision:

$$
f(v)f(v_*)=f(v')f(v'_*).
$$

Then $\log f$ is a collision invariant: for every such collision,

$$
\log f(v)+\log f(v_*)=\log f(v')+\log f(v'_*).
$$

## Depends on

- [Elastic Boltzmann collision operator](elastic-boltzmann-collision-operator.md), for the incoming and outgoing velocities.
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- The product law `Real.log_mul` for nonzero factors.

## Sources

- Mehran Kardar, [*Statistical Mechanics I: Statistical Mechanics of Particles*, Lecture 9](https://ocw.mit.edu/courses/8-333-statistical-mechanics-i-statistical-mechanics-of-particles-fall-2013/ce250b44390106351cb97aafb0060ca7_MIT8_333F13_Lec9.pdf), MIT OpenCourseWare 8.333, Fall 2013, §III.F, p. 59, equations (III.50) and (III.51), at a fixed position.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Real.log_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L132-L134).
