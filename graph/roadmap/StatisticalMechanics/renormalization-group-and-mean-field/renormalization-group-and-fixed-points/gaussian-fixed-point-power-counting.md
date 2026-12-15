# Power counting at the Gaussian fixed point

The rescaling that leaves the Gaussian fixed-point Hamiltonian invariant multiplies a perturbation by the $p$-th power of the field by $b^{y_p}$, with $y_p = d - p\,(d - 2)/2$; the quartic coupling has $y_4 = 4 - d$, irrelevant for $d > 4$ and relevant for $d < 4$.

Let $d \ge 1$ and $n \ge 1$ be integers, let $K > 0$ and $b > 1$. The fixed-point Hamiltonian of the [momentum-shell renormalization group of the Gaussian model](gaussian-model-momentum-shell-rg.md), for an $n$-component field $\vec m(\mathbf x) \in \mathbb R^n$ on $\mathbb R^d$ with an implicit short-distance cutoff, is

$$
\beta H^*[\vec m] = \frac K2 \int d^d x\, (\nabla \vec m)^2.
$$

Consider the rescaling $\mathbf x' = \mathbf x / b$, $\vec m(\mathbf x) = \zeta\, \vec m'(\mathbf x')$ with a factor $\zeta > 0$, on its own: the coarse-graining step of the renormalization group is left out. For an integer $p \ge 1$, write $m^p$ for a power of degree $p$ of the field, such as $\vec h \cdot \vec m$ for $p = 1$ and $(\vec m \cdot \vec m)^{p/2}$ for even $p$.

**Theorem.**

1. Under this rescaling $\beta H^*$ keeps its form with $K \mapsto b^{d-2} \zeta^2 K$, so it is invariant exactly for $\zeta = b^{1 - d/2}$.
2. With $\zeta = b^{1 - d/2}$, the perturbed Hamiltonian $\beta H^* + u_p \int d^d x\, m^p$ becomes $\beta H^* + u_p\, b^d \zeta^p \int d^d x'\, m'^p$. Thus the coupling scales as $u_p' = b^{y_p}\, u_p$, with

    $$
    y_p = d - p\, \frac{d - 2}{2} = p - d\left(\frac p2 - 1\right).
    $$

3. In particular $y_1 = 1 + d/2$ and $y_2 = 2$, the exponents $y_h$ and $y_t$ of the field and of the quadratic coupling; $y_4 = 4 - d$, so the quartic coupling is irrelevant for $d > 4$, relevant for $d < 4$ and marginal at this order for $d = 4$; and $y_6 = 6 - 2d$, which is positive only for $d < 3$. For $d = 2$, every $y_p = 2$ is positive.

## Depends on

- [Momentum-shell renormalization group of the Gaussian model](gaussian-model-momentum-shell-rg.md): the Gaussian fixed point $\beta H^*$ and the exponents $y_t$ and $y_h$
- [Linearized RG operator, scaling dimensions, and Widom scaling](linearized-rg-and-scaling-dimensions.md): relevant, marginal and irrelevant couplings

## Proof depends on

None.

## Sources

- M. Kardar, *8.334 Statistical Mechanics II: Statistical Physics of Fields*, MIT OpenCourseWare, Spring 2014, Lecture Note 8, §III.G "The Gaussian Model (Renormalization Group)", p. 52, eqs. (III.69)–(III.71). <https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec8/>
- D. Tong, *Statistical Field Theory*, University of Cambridge Part III Mathematical Tripos lecture notes, Michaelmas Term 2017, §3.3.1 "In the Vicinity of the Fixed Point", pp. 69–71, eq. (3.24) (a one-component field, $K = 1$, couplings $g_n$ of $\phi^n$ for even $n$, with scaling dimension $\Delta_\phi = (d-2)/2$ of the field and $\zeta$ for $b$). <https://davidtong.org/pdfs/teaching/statistical-field-theory/sft.pdf>
