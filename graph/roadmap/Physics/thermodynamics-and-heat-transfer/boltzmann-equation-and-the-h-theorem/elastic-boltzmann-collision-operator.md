# Elastic Boltzmann collision operator

The spatially homogeneous Boltzmann collision operator $Q(f, f)$ gives the rate of change of a one-particle velocity density due to binary elastic collisions with a kernel $B$: gains from collisions ending at velocity $v$ minus losses from collisions starting there.

Let $f : \mathbb R^3 \to [0, \infty)$ be a velocity density and let $B : (0, \infty) \times [-1, 1] \to [0, \infty)$ be measurable (the collision kernel). For $v, v_* \in \mathbb R^3$ and $\sigma \in S^2$ define the post-collisional velocities

$$
v' = \frac{v + v_*}{2} + \frac{|v - v_*|}{2}\sigma, \qquad v'_* = \frac{v + v_*}{2} - \frac{|v - v_*|}{2}\sigma.
$$

**Definition.** Wherever the integrals are absolutely convergent,

$$
Q(f, f)(v) = \int_{\mathbb R^3}\int_{S^2} B\big(|v - v_*|, \cos\theta\big)\big(f(v')f(v'_*) - f(v)f(v_*)\big)\,d\sigma\,dv_*,
$$

with $\cos\theta = \sigma\cdot(v - v_*)/|v - v_*|$ for $v \ne v_*$ and $d\sigma$ the surface measure on $S^2$. The spatially homogeneous Boltzmann equation is $\partial_tf = Q(f, f)$.

**Properties of the collision map (part of the definition).** For all $v, v_*, \sigma$: $v' + v'_* = v + v_*$, $|v'|^2 + |v'_*|^2 = |v|^2 + |v_*|^2$ and $|v' - v'_*| = |v - v_*|$; the map $(v, v_*, \sigma) \mapsto (v_*, v, -\sigma)$ exchanges $v'$ and $v'_*$; and $(v, v_*, \sigma) \mapsto (v', v'_*, k)$ with $k = (v - v_*)/|v - v_*|$ is an involution on $\{v \ne v_*\}$ that preserves $dv\,dv_*\,d\sigma$ and the value of $B$ (microreversibility of elastic collisions).

**Standing cutoff assumption** (a hypothesis of the pages that build on this one, not an example): $B$ depends only on $|v - v_*|$ and $\cos\theta$, and there are constants $C \ge 0$ and $\gamma \in [0, 1]$ with

$$
\int_{S^2} B(r, \cos\theta)\,d\sigma \le C(1 + r)^\gamma \quad \text{for every } r > 0 .
$$

Hard spheres, $B = r$, satisfy it with $\gamma = 1$, and bounded kernels with $\gamma = 0$. Densities are then taken with $(1 + |v|)^{2 + \gamma} f \in L^1$; the moment $(1 + |v|^2) f \in L^1$ alone does not make the integrals below absolutely convergent when $\gamma > 0$. Without a cutoff (long-range interactions) the gain and loss terms diverge separately and $Q$ needs a weak definition, which is not covered here.

## Depends on

None.

## Proof depends on

None.

## Expansion

Momentum and energy conservation are direct computations from the formulas for $v'$, $v'_*$. The involution property uses $|v' - v'_*| = |v - v_*|$ and $(v' - v'_*)/|v' - v'_*| = \sigma$, so applying the map twice returns $(v, v_*, \sigma)$, and $\cos\theta$ is unchanged because $\sigma\cdot k = k\cdot\sigma$. The Jacobian of the pre/post-collision change of variables is $1$ in the $\sigma$-representation, as the cited review shows.

## Sources

- C. Villani, *A review of mathematical topics in collisional kinetic theory*, in *Handbook of Mathematical Fluid Dynamics*, Vol. I, North-Holland (2002), [doi:10.1016/S1874-5792(02)80004-0](https://doi.org/10.1016/S1874-5792(02)80004-0) (the collision operator, the $\sigma$-representation of elastic collisions and its changes of variables).
- M. Kardar, *Statistical Mechanics I*, MIT OpenCourseWare 8.333, Fall 2013, [Lecture 9, Lecture Note 9 (PDF)](https://ocw.mit.edu/courses/8-333-statistical-mechanics-i-statistical-mechanics-of-particles-fall-2013/resources/lecture-9/), Section III.E, the collision term, Eqs. (III.44)–(III.47).
- L. Boltzmann, *Weitere Studien über das Wärmegleichgewicht unter Gasmolekülen*, Sitzungsberichte der Kaiserlichen Akademie der Wissenschaften in Wien, Mathematisch-Naturwissenschaftliche Classe 66, 275–370 (1872).
