# Momentum-shell renormalization group of the Gaussian model

Integrating out the Fourier modes of an $n$-component Gaussian model in the shell $\Lambda/b < q < \Lambda$, rescaling momenta by $b$ and renormalizing the field gives a Gaussian Hamiltonian again; when the field factor keeps the gradient coefficient fixed, $t \mapsto b^2 t$ and $h \mapsto b^{1 + d/2} h$, so that $y_t = 2$ and $y_h = 1 + d/2$.

Let $d \ge 1$ and $n \ge 1$ be integers, let $\Lambda > 0$ be a momentum cutoff and $b > 1$ a rescaling factor. The *Gaussian model* truncates the Landau–Ginzburg expansion after its quadratic terms: for an $n$-component field $\vec m(\mathbf x) \in \mathbb R^n$ in a system of volume $V$, with couplings $t \ge 0$, $K > 0$, $L$, …, finitely many of them nonzero, and a uniform field $\vec h \in \mathbb R^n$,

$$
\beta H[\vec m] = \int d^d x \left[\frac t2\, \vec m^2 + \frac K2\, (\nabla \vec m)^2 + \frac L2\, (\nabla^2 \vec m)^2 + \cdots - \vec h \cdot \vec m\right].
$$

Write $\vec m(\mathbf q) = \int d^d x\, e^{i \mathbf q \cdot \mathbf x}\, \vec m(\mathbf x)$ for the field's Fourier transform. With the Brillouin zone approximated by the ball $|\mathbf q| \le \Lambda$, the partition function is

$$
Z = \int \mathcal D \vec m(\mathbf q)\, \exp\left[-\int_0^{\Lambda} \frac{d^d q}{(2\pi)^d}\, \frac{t + K q^2 + L q^4 + \cdots}{2}\, |\vec m(\mathbf q)|^2 + \vec h \cdot \vec m(\mathbf 0)\right],
$$

where $q = |\mathbf q|$ and $\int d^d q / (2\pi)^d$ stands for the $V \to \infty$ limit of $V^{-1} \sum_{\mathbf q}$ over the modes of the system. Assume that the quadratic symbol $t + K q^2 + L q^4 + \cdots$ is strictly positive for $0 < q \le \Lambda$, so that every mode integrated below has a normalizable weight. (A negative $L$ can break this: with $K = \Lambda = 1$, $t = 0$, $L = -2$ and no higher terms the symbol is $-1$ at $q = 1$.) If $t = 0$, the weight does not confine the mode $\mathbf q = 0$ in a finite volume; that mode is then held fixed or left out of $\mathcal D \vec m$, and the identities below are read in that way. One step of the *momentum-shell renormalization group* with factor $b$ consists of:

1. *coarse-graining:* split the modes into $\tilde{\vec m}(\mathbf q)$ with $q < \Lambda/b$ and $\vec \sigma(\mathbf q)$ with $\Lambda/b \le q \le \Lambda$, and integrate out the $\vec \sigma$;
2. *rescaling:* set $\mathbf q' = b\, \mathbf q$, which restores the cutoff to $\Lambda$;
3. *renormalizing:* set $\tilde{\vec m}(\mathbf q'/b) = z\, \vec m'(\mathbf q')$ for a factor $z > 0$.

**Theorem.**

1. The quadratic Hamiltonian couples no mode of $\tilde{\vec m}$ to a mode of $\vec \sigma$, so integrating out $\vec \sigma$ gives, up to a constant factor,

    $$
    Z = e^{-V \delta f_b(t)} \int \mathcal D \tilde{\vec m}(\mathbf q)\, \exp\left[-\int_0^{\Lambda/b} \frac{d^d q}{(2\pi)^d}\, \frac{t + K q^2 + L q^4 + \cdots}{2}\, |\tilde{\vec m}(\mathbf q)|^2 + \vec h \cdot \tilde{\vec m}(\mathbf 0)\right],
    $$

    where

    $$
    \delta f_b(t) = \frac n2 \int_{\Lambda/b}^{\Lambda} \frac{d^d q}{(2\pi)^d}\, \ln\left(t + K q^2 + L q^4 + \cdots\right)
    $$

    does not depend on $\tilde{\vec m}$: the modes $\tilde{\vec m}$ keep their Gaussian weight, with upper cutoff $\Lambda/b$.
2. After the three steps, again up to a constant factor, $Z = e^{-V \delta f_b(t)} \int \mathcal D \vec m'(\mathbf q')\, e^{-\beta H'[\vec m']}$, where $\beta H'$ is a Gaussian Hamiltonian of the same form with the renormalized parameters

    $$
    t' = z^2 b^{-d}\, t, \qquad h' = z\, h, \qquad K' = z^2 b^{-d-2}\, K, \qquad L' = z^2 b^{-d-4}\, L, \qquad \ldots
    $$

3. With $z = b^{1 + d/2}$ the gradient coefficient stays fixed, $K' = K$, the higher-gradient couplings scale to zero ($L' = b^{-2} L$, …), and

    $$
    t' = b^2\, t, \qquad h' = b^{1 + d/2}\, h.
    $$

    So $t = h = L = \cdots = 0$ is a fixed point, with fixed-point Hamiltonian $\beta H^* = \frac K2 \int d^d x\, (\nabla \vec m)^2$, with two types of relevant perturbation in this Gaussian family: the mass direction $t$, with exponent $y_t = 2$, and the $n$ components of the field $\vec h$, each with exponent $y_h = 1 + d/2$.

## Depends on

- [Landau–Ginzburg functional and Ornstein–Zernike correlation length](../landau-ginzburg-and-critical-scaling/landau-ginzburg-functional-and-ornstein-zernike.md): the Landau–Ginzburg functional, whose quadratic terms form the Gaussian model
- [Linearized RG operator, scaling dimensions, and Widom scaling](linearized-rg-and-scaling-dimensions.md): RG exponents $y_i$ and relevant directions

## Proof depends on

- [Gaussian integral](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): integrating out each decoupled shell mode

## Sources

- M. Kardar, *8.334 Statistical Mechanics II: Statistical Physics of Fields*, MIT OpenCourseWare, Spring 2014, Lecture Note 8: §III.F, p. 48, eqs. (III.49)–(III.52) (the Gaussian model and its Fourier modes), and §III.G "The Gaussian Model (Renormalization Group)", pp. 50–52, eqs. (III.61)–(III.69). <https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec8/>
- D. Tong, *Statistical Field Theory*, University of Cambridge Part III Mathematical Tripos lecture notes, Michaelmas Term 2017, §3.3 "The Gaussian Fixed Point", pp. 67–68, eqs. (3.19)–(3.22) (the case $n = 1$, $K = 1$, $L = \cdots = h = 0$, with $t = \mu_0^2$ and $z = b^{(d+2)/2}$). <https://davidtong.org/pdfs/teaching/statistical-field-theory/sft.pdf>
