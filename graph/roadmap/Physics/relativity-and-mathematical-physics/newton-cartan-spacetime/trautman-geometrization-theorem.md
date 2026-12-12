# Trautman geometrization theorem

**Theorem (Trautman 1965).** If $\varphi$ solves Poisson's equation $\nabla^a\nabla_a\varphi = 4\pi\rho$ on a Galilean spacetime, then $\widetilde\nabla_X Y = \nabla_X Y + t(X)t(Y)\operatorname{grad}\varphi$ is a torsion-free compatible connection satisfying Trautman's curvature conditions with $\widetilde R_{ab} = 4\pi\rho\, t_a t_b$, and its timelike geodesics are the Newtonian free falls.

Setting. $(M, t_a, h^{ab}, \nabla)$ is a Galilean spacetime ([Aristotelian and Galilean spacetime](aristotelian-and-galilean-spacetime.md)), units have Newton's constant $G = 1$, and $\varphi, \rho : M \to \mathbb{R}$ are smooth functions with

$$
\nabla^a \nabla_a \varphi = 4\pi \rho, \qquad \nabla^a := h^{ab} \nabla_b .
$$

Write $\operatorname{grad}\varphi$ for the spacelike vector field $h^{ab}\nabla_b\varphi$ and define $\widetilde\nabla$ by

$$
\widetilde\nabla_X Y = \nabla_X Y + t(X)\, t(Y)\, \operatorname{grad}\varphi
$$

for all vector fields $X, Y$, that is $\widetilde\nabla_a Y^b = \nabla_a Y^b + t_a t_c Y^c\, \nabla^b \varphi$. Curvature and Ricci conventions are those of [Newton–Cartan spacetime structure](newton-cartan-spacetime-structure.md). Then:

1. $\widetilde\nabla$ is torsion-free and $\widetilde\nabla_a t_b = 0$, $\widetilde\nabla_a h^{bc} = 0$, so $(M, t_a, h^{ab}, \widetilde\nabla)$ is a classical spacetime.
2. Its curvature is $\widetilde R(X, Y)Z = t(Z)\big(t(Y)\, \nabla_X \operatorname{grad}\varphi - t(X)\, \nabla_Y \operatorname{grad}\varphi\big)$, and it satisfies $\widetilde R^a{}_b{}^c{}_d = \widetilde R^c{}_d{}^a{}_b$, $\widetilde R^{ab}{}_{cd} = 0$ and

    $$
    \widetilde R_{ab} = 4\pi\rho\, t_a t_b .
    $$

    Hence $(M, t_a, h^{ab}, \widetilde\nabla)$ is a Newton–Cartan spacetime satisfying the geometrized Poisson equation with source $\rho$; $\widetilde\nabla$ is flat if and only if $\nabla_X \operatorname{grad}\varphi = 0$ for every spacelike $X$.
3. Let $\gamma$ be a smooth curve with $t(\dot\gamma) = 1$ (parametrized by absolute time). Then $\widetilde\nabla_{\dot\gamma}\dot\gamma = 0$ if and only if $\nabla_{\dot\gamma}\dot\gamma = -\operatorname{grad}\varphi$. In Galilean coordinates $(t, x^1, x^2, x^3)$ of $\nabla$, writing $\gamma(t) = (t, x(t))$, this is Newton's equation of motion in the potential $\varphi$:

    $$
    \ddot x^i(t) = -\frac{\partial \varphi}{\partial x^i}(t, x(t)), \qquad i = 1, 2, 3 .
    $$

4. Spacelike $\widetilde\nabla$-geodesics coincide with spacelike $\nabla$-geodesics, which are straight lines in the simultaneity slices.

## Depends on

- [Aristotelian and Galilean spacetime](aristotelian-and-galilean-spacetime.md)
- [Newton–Cartan spacetime structure](newton-cartan-spacetime-structure.md)

## Proof depends on

- [Aristotelian and Galilean spacetime](aristotelian-and-galilean-spacetime.md)
- [Newton–Cartan spacetime structure](newton-cartan-spacetime-structure.md)

## Remarks

Part 1 uses $t(\operatorname{grad}\varphi) = t_a h^{ab}\nabla_b\varphi = 0$. In part 2 the quadratic term in the difference tensor $C(X, Y) = t(X)t(Y)\operatorname{grad}\varphi$ vanishes for the same reason, and tracing gives $\widetilde R_{bd} = t_b t_d\, \nabla_a\nabla^a\varphi$. The converse direction is the [Trautman recovery theorem](trautman-recovery-theorem.md).

## Sources

- A. Trautman, "Foundations and current problems of general relativity", in S. Deser and K. W. Ford (eds.), *Lectures on General Relativity* (Brandeis Summer Institute in Theoretical Physics 1964), Vol. 1, Prentice-Hall, 1965, pp. 1–248.
- D. B. Malament, *Topics in the Foundations of General Relativity and Newtonian Gravitation Theory*, Chicago Lectures in Physics, University of Chicago Press, 2012, Chapter 4 (the geometrization of Newtonian gravitation, Trautman's geometrization theorem).
- C. W. Misner, K. S. Thorne and J. A. Wheeler, *Gravitation*, W. H. Freeman, 1973, Chapter 12 (Newtonian gravity in the language of curved spacetime).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §17.3–§17.5 (Newtonian dynamics in spacetime terms, the principle of equivalence, Cartan's "Newtonian spacetime").
