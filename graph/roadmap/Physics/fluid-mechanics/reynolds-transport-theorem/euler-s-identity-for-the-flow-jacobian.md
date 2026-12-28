# Euler's identity for the Jacobian of a flow

Follow each particle of a flow from its starting position to its position at time $t$. The Jacobian determinant of this map changes at a rate equal to the divergence of the velocity at the particle's current position, multiplied by the Jacobian itself.

Let $U \subseteq \mathbb R^3$ be open, $I \subseteq \mathbb R$ an open interval, $t_0 \in I$, and $v : U \times I \to \mathbb R^3$ a continuously differentiable velocity field. Let $U_0 \subseteq U$ be open, and suppose that for every $a \in U_0$ the particle path through $a$, the solution $t \mapsto X(t, a)$ of

$$\frac{\partial X}{\partial t}(t, a) = v\big(X(t, a), t\big), \qquad X(t_0, a) = a,$$

is defined for every $t \in I$ and takes its values in $U$. Then for every $t \in I$ the map $a \mapsto X(t, a)$ is differentiable on $U_0$. Write $D_a X(t, a)$ for its derivative at $a$, a linear map of $\mathbb R^3$, and

$$J(t, a) = \det D_a X(t, a) = \det\Big(\frac{\partial X_i}{\partial a_j}(t, a)\Big)_{i, j = 1}^{3}$$

for its Jacobian determinant. For every $a \in U_0$ the function $t \mapsto J(t, a)$ is differentiable on $I$, and for every $t \in I$

$$\frac{\partial J}{\partial t}(t, a) = (\nabla \cdot v)\big(X(t, a), t\big)\, J(t, a),$$

where $(\nabla \cdot v)(x, t)$ is the divergence of $v(\cdot, t)$ at $x$: the trace of the derivative of $v$ in the space variables.

## Depends on

- [Classical solution of a first-order initial value problem](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/solution-of-a-first-order-initial-value-problem.md): the particle path through $a$, for the right-hand side $(t, x) \mapsto v(x, t)$ on the open set $I \times U$.
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Determinant of a linear map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Divergence](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/div.md)

## Proof depends on

- [The differential of a nonlinear ODE with respect to its initial data](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md): the derivative $D_a X(t, a)$ exists and, as a function of $t$, solves the variational equation $\partial_t Y(t) = D_x v\big(X(t, a), t\big)\, Y(t)$ with $Y(t_0)$ the identity.
- [Jacobi's formula when the derivative is a left multiple of the matrix](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/det-of-mul.md), applied at each time $t$ to the matrix of $D_a X(t, a)$ with $A = D_x v\big(X(t, a), t\big)$.

## Sources

- Mathematical Institute, University of Oxford, *Part A Fluid Dynamics & Waves*, lecture notes, Chapter 1, "Equations of motion", draft date 29 January 2024, [§1.2.6, "Euler's identity", equations (1.15)–(1.20), pp. 1–6 to 1–7](https://courses.maths.ox.ac.uk/pluginfile.php/117218/mod_resource/content/1/fluids1.pdf); the Jacobian (1.2) of the map from Lagrangian to Eulerian coordinates is defined in §1.2.2, p. 1–2.
- Mathematical Institute, University of Oxford, *B5.4 Waves and Compressible Flow*, lecture notes, Hilary Term 2026, [§1.3, equations (1.12)–(1.19), pp. 3–4](https://courses.maths.ox.ac.uk/pluginfile.php/117965/mod_resource/content/5/wcf.pdf).
- G. I. Ogilvie, "Astrophysical fluid dynamics", *J. Plasma Phys.* 82 (2016), 205820301, [doi:10.1017/S0022377816000489](https://doi.org/10.1017/S0022377816000489), read in the accepted manuscript [arXiv:1604.03835v1](https://arxiv.org/abs/1604.03835v1), §10.2, equations (10.5)–(10.11), pp. 54–55, where the identity appears as $D \ln F / Dt = \nabla \cdot u$ for the determinant $F$ of the deformation tensor $\partial x_i / \partial a_j$.
- F. Paulin, *Topologie, analyse et calcul différentiel*, lecture notes, École normale supérieure, preliminary version, 2008–2009, [§7.5, pp. 256–257, Théorème 7.21 (1) and (3)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=256), and [Lemme 7.29 (i)–(ii), pp. 268–269](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=268): a field that is continuous with a continuous derivative in the state variable is semi-Lipschitz (the remark on p. 256 before the theorem), and for such a field the solutions are unique, the map taking the position at one time to the position at another time is continuously differentiable, and its derivative in the initial point solves the variational equation. The three sources above take this for granted: Part A assumes that every dependent variable is continuously differentiable (§1.2.1, p. 1–1), and all three differentiate the map from initial to current positions and interchange its time and space derivatives without proving that this is allowed.
