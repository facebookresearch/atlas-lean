# Lanford's theorem

Let $d \ge 2$ and consider $N$ hard spheres of diameter $\varepsilon$ in $\mathbb{R}^d$, sphere $i$ having position $x_i$ and velocity $v_i$. The spheres move freely,

$$\frac{dx_i}{dt} = v_i, \qquad \frac{dv_i}{dt} = 0,$$

as long as $|x_i - x_j| > \varepsilon$ for all $i \ne j$. When two spheres touch, $|x_i - x_j| = \varepsilon$, they collide elastically: with $\nu = (x_i - x_j)/|x_i - x_j|$, the velocities $v_i$ and $v_j$ are replaced by

$$v_i - \bigl(\nu \cdot (v_i - v_j)\bigr)\,\nu \qquad \text{and} \qquad v_j + \bigl(\nu \cdot (v_i - v_j)\bigr)\,\nu .$$

For fixed $N$ and $\varepsilon$ this defines the motion for all times outside a set of initial configurations of measure zero.

Let $f_0 \colon \mathbb{R}^d \times \mathbb{R}^d \to [0, \infty)$ be a continuous probability density such that $f_0(x, v)\, e^{\beta |v|^2 / 2}$ is bounded for some $\beta > 0$. Let the initial positions and velocities of the $N$ spheres be random, with the density

$$\frac{1}{Z_N}\, \mathbf{1}_{\{|x_i - x_j| > \varepsilon \text{ for all } i \ne j\}} \prod_{i=1}^{N} f_0(x_i, v_i)$$

on $(\mathbb{R}^d \times \mathbb{R}^d)^N$, where $Z_N$ normalizes the total mass to $1$: the spheres are independent with law $f_0$, conditioned not to overlap. Let $f_N^{(1)}(t, x, v)$ be the density of the position and velocity of one sphere at time $t$.

**Theorem.** There is a time $T > 0$, depending only on $d$, on $\beta$ and on the bound for $f_0\, e^{\beta |v|^2/2}$, such that in the Boltzmann–Grad limit

$$N \to \infty, \qquad N \varepsilon^{d-1} = 1,$$

the densities $f_N^{(1)}$ converge on $[0, T]$ to the solution $f$ of the Boltzmann equation

$$\partial_t f + v \cdot \nabla_x f = \int_{\mathbb{R}^d} \int_{S^{d-1}} \bigl( f(v')\, f(v_1') - f(v)\, f(v_1) \bigr)\, \bigl(\omega \cdot (v - v_1)\bigr)_+ \, d\omega\, dv_1, \qquad f|_{t = 0} = f_0,$$

where $v' = v + (\omega \cdot (v_1 - v))\,\omega$ and $v_1' = v_1 - (\omega \cdot (v_1 - v))\,\omega$, and where the variables $t$ and $x$ are omitted on the right. The convergence is in the sense of observables: for every continuous function $\varphi$ with compact support on $\mathbb{R}^d$,

$$\int_{\mathbb{R}^d} f_N^{(1)}(t, x, v)\, \varphi(v)\, dv \longrightarrow \int_{\mathbb{R}^d} f(t, x, v)\, \varphi(v)\, dv$$

uniformly for $t \in [0, T]$ and locally uniformly in $x$. This is the convergence of Definition 6.2.1 of Gallagher, Saint-Raymond and Texier, in which their Theorem 8 is stated, for the first marginal; their Remark 3.1.1 describes the convergence of observables as uniform in $t$ and $x$.

The time $T$ is a fraction of the average time before the first collision of a sphere. The Boltzmann equation is not reversible in time, while the motion of the spheres is; the theorem says that the motions that contradict the Boltzmann equation have a probability that tends to $0$.

## Expansion

This page is still to be broken down. A good expansion has definition pages for the hard-sphere flow, for the marginals of a symmetric density on the configurations of $N$ spheres and for the Boltzmann equation with the hard-sphere kernel on $\mathbb{R}^d \times \mathbb{R}^d$ (the [elastic Boltzmann collision operator](../boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md) is the operator on the right-hand side, in another parametrization of the collisions), a statement page for the existence of the hard-sphere flow outside a null set, statement pages for the uniform bounds on the two hierarchies of equations that the marginals and their limits satisfy, and then the convergence theorem with its notion of convergence made exact.

## Sources

- I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-range Potentials*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2013: Theorem 4 with Remark 3.1.1 for the statement, Theorem 8 with Definition 6.2.1 for its exact form, with the time $T$ and the uniformity, equations (1.0.1), (1.0.2), (2.1.1) and (2.1.2) for the dynamics and the Boltzmann equation, Proposition 4.1.1 for the existence of the motion, and Section 6.1.2 for the initial density (numbering read in arXiv:1208.5753v2).
- O. E. Lanford III, *Time evolution of large classical systems*, in *Dynamical Systems, Theory and Applications*, Lecture Notes in Physics 38, Springer, 1975, pp. 1–111.
