# Trautman recovery theorem

**Theorem (Trautman 1965).** If a classical spacetime satisfies Trautman's curvature conditions and $\widetilde R_{ab} = 4\pi\rho\, t_a t_b$, then locally $\widetilde\nabla$ is a flat compatible connection $\nabla$ shifted by $t \otimes t \otimes \operatorname{grad}\varphi$ with $\nabla^a\nabla_a\varphi = 4\pi\rho$, the pair being unique up to a spatially uniform, time-dependent acceleration.

Setting. $(M, t_a, h^{ab}, \widetilde\nabla)$ is a classical spacetime ([Aristotelian and Galilean spacetime](aristotelian-and-galilean-spacetime.md)), with curvature, Ricci and index conventions as on [Newton–Cartan spacetime structure](newton-cartan-spacetime-structure.md), units with $G = 1$, and $\rho$ a smooth function on $M$. Assume

$$
\widetilde R^a{}_b{}^c{}_d = \widetilde R^c{}_d{}^a{}_b, \qquad \widetilde R^{ab}{}_{cd} = 0, \qquad \widetilde R_{ab} = 4\pi\rho\, t_a t_b .
$$

For a function $\psi$ write $\operatorname{grad}\psi = h^{ab}\nabla_b\psi$, which does not depend on the connection.

1. (Existence.) Every point of $M$ has an open neighborhood $U$ carrying a smooth function $\varphi$ and a torsion-free connection $\nabla$ on $U$ such that $\nabla$ is flat, $\nabla_a t_b = 0$, $\nabla_a h^{bc} = 0$,

    $$
    \widetilde\nabla_X Y = \nabla_X Y + t(X)\, t(Y)\, \operatorname{grad}\varphi
    $$

    for all vector fields $X, Y$ on $U$, and $h^{ab}\nabla_a\nabla_b\varphi = 4\pi\rho$ on $U$.
2. (Uniqueness.) Let $U$ be connected and let $(\nabla, \varphi)$ be as in part 1. A second pair $(\widehat\nabla, \widehat\varphi)$ on $U$ has the same properties if and only if $\widehat\varphi = \varphi + \psi$ and $\widehat\nabla_X Y = \nabla_X Y - t(X)\, t(Y) \operatorname{grad}\psi$ for a smooth $\psi$ with

    $$
    \nabla_X \operatorname{grad}\psi = 0 \quad \text{for every spacelike vector } X ,
    $$

    that is, $\operatorname{grad}\psi$ is constant on each simultaneity slice: the potential is fixed up to a spatially uniform, time-dependent gravitational acceleration, and the flat connection, the inertial structure, changes with it.

The theorem is local: global existence of $(\nabla, \varphi)$ on $M$ needs further hypotheses on $M$ and on the behavior of the fields, which the statement does not assume.

## Depends on

- [Aristotelian and Galilean spacetime](aristotelian-and-galilean-spacetime.md)
- [Newton–Cartan spacetime structure](newton-cartan-spacetime-structure.md)

## Proof depends on

- [Aristotelian and Galilean spacetime](aristotelian-and-galilean-spacetime.md)
- [Newton–Cartan spacetime structure](newton-cartan-spacetime-structure.md)
- [Trautman geometrization theorem](trautman-geometrization-theorem.md)

## Remarks

The curvature formula of the [geometrization theorem](trautman-geometrization-theorem.md) applied to the difference $-t \otimes t \otimes \operatorname{grad}\psi$ shows that $\widehat\nabla$ is flat exactly when $\nabla_X \operatorname{grad}\psi = 0$ for spacelike $X$; then $h^{ab}\nabla_a\nabla_b\psi = 0$, so both pairs solve the same Poisson equation. Together with the geometrization theorem, the recovery theorem shows that, locally, Newton–Cartan spacetimes satisfying the geometrized Poisson equation are exactly the reformulations of Newtonian gravitation on Galilean spacetime, with the gravitational field absorbed into the connection.

## Sources

- A. Trautman, "Foundations and current problems of general relativity", in S. Deser and K. W. Ford (eds.), *Lectures on General Relativity* (Brandeis Summer Institute in Theoretical Physics 1964), Vol. 1, Prentice-Hall, 1965, pp. 1–248.
- D. B. Malament, *Topics in the Foundations of General Relativity and Newtonian Gravitation Theory*, Chicago Lectures in Physics, University of Chicago Press, 2012, Chapter 4 (Trautman's recovery theorem and the uniqueness of the recovered potential and flat connection).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §17.5 (Cartan's "Newtonian spacetime").
