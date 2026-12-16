# First-order momentum-shell recursion relations of the Landau–Ginzburg Hamiltonian

At first order in the quartic coupling $u$, a momentum-shell renormalization-group step maps the $n$-component Landau–Ginzburg Hamiltonian to one of the same form, with $t$ shifted by an integral over the shell; with the field renormalized by $z = b^{1 + d/2}$, the Gaussian point $t^* = u^* = 0$ is fixed and $u$ scales as $b^{4 - d}$.

Let $d \ge 1$ and $n \ge 1$ be integers, let $\Lambda > 0$ be a momentum cutoff, $b > 1$ a rescaling factor, $K > 0$, $u \ge 0$, $t > -K \Lambda^2 / b^2$ (so that $t + K q^2 > 0$ on the shell $\Lambda/b \le q \le \Lambda$), and $V > 0$ the volume. With the Fourier modes and the momentum integrals of the [momentum-shell renormalization group of the Gaussian model](gaussian-model-momentum-shell-rg.md), the Landau–Ginzburg Hamiltonian of an $n$-component field $\vec m$ is

$$
\beta H[\vec m] = \int_0^{\Lambda} \frac{d^d q}{(2\pi)^d}\, \frac{t + K q^2}{2}\, |\vec m(\mathbf q)|^2 + U[\vec m], \qquad U[\vec m] = u \int d^d x\, \left(\vec m(\mathbf x) \cdot \vec m(\mathbf x)\right)^2.
$$

Split the modes into $\tilde{\vec m}(\mathbf q)$ for $q < \Lambda/b$ and $\vec \sigma(\mathbf q)$ for $\Lambda/b \le q \le \Lambda$, and write $\langle O \rangle_\sigma$ for the average of $O$ over $\vec \sigma$ with the Gaussian weight $\exp\left[-\int_{\Lambda/b}^{\Lambda} \frac{d^d q}{(2\pi)^d}\, \frac{t + K q^2}{2}\, |\vec \sigma(\mathbf q)|^2\right]$, normalized by its integral $Z_\sigma$. Integrating out $\vec \sigma$ gives the coarse-grained Hamiltonian

$$
\beta \tilde H[\tilde{\vec m}] = V \delta f_b^0 + \int_0^{\Lambda/b} \frac{d^d q}{(2\pi)^d}\, \frac{t + K q^2}{2}\, |\tilde{\vec m}(\mathbf q)|^2 - \ln \left\langle e^{-U[\tilde{\vec m} + \vec \sigma]} \right\rangle_\sigma,
$$

where $V \delta f_b^0$ comes from $Z_\sigma$ and does not depend on $\tilde{\vec m}$. At first order in $u$, $-\ln \langle e^{-U} \rangle_\sigma$ is replaced by its first cumulant $\langle U \rangle_\sigma$.

**Theorem.**

1. *Coarse-graining.* At first order in $u$, the coarse-grained Hamiltonian equals, up to a term $u V \delta f_b^1$ that does not depend on $\tilde{\vec m}$,

    $$
    \beta \tilde H[\tilde{\vec m}] = V \delta f_b^0 + \int_0^{\Lambda/b} \frac{d^d q}{(2\pi)^d}\, \frac{\tilde t + \tilde K q^2}{2}\, |\tilde{\vec m}(\mathbf q)|^2 + \tilde u \int d^d x\, (\tilde{\vec m} \cdot \tilde{\vec m})^2,
    $$

    with the same three parameters

    $$
    \tilde t = t + 4 u (n + 2) \int_{\Lambda/b}^{\Lambda} \frac{d^d k}{(2\pi)^d}\, \frac{1}{t + K k^2}, \qquad \tilde K = K, \qquad \tilde u = u.
    $$

2. *Rescaling and renormalizing.* Setting $\mathbf q = b^{-1} \mathbf q'$ and $\tilde{\vec m} = z\, \vec m'$ gives a Hamiltonian of the same form with

    $$
    t' = b^{-d} z^2\, \tilde t, \qquad K' = b^{-d-2} z^2\, K, \qquad u' = b^{-3d} z^4\, u.
    $$

3. *Recursion relations.* With $z = b^{1 + d/2}$, so that $K' = K$, the point $t^* = u^* = 0$ is a fixed point, and

    $$
    t'_b = b^2 \left[t + 4 u (n + 2) \int_{\Lambda/b}^{\Lambda} \frac{d^d k}{(2\pi)^d}\, \frac{1}{t + K k^2}\right], \qquad u'_b = b^{4 - d}\, u.
    $$

4. *Differential form.* Setting $b = e^{\ell}$ and expanding to first order in an infinitesimal $\delta \ell$ gives

    $$
    \frac{dt}{d\ell} = 2 t + \frac{4 u (n + 2) K_d \Lambda^d}{t + K \Lambda^2}, \qquad \frac{du}{d\ell} = (4 - d)\, u,
    $$

    where $K_d = S_d / (2\pi)^d$ with $S_d = 2\pi^{d/2} / \Gamma(d/2)$; so $u(\ell) = u_0\, e^{(4 - d) \ell} = u_0\, b^{4 - d}$.

## Depends on

- [Momentum-shell renormalization group of the Gaussian model](gaussian-model-momentum-shell-rg.md): the three steps of the momentum-shell RG and the field factor $z = b^{1 + d/2}$
- [Landau–Ginzburg functional and Ornstein–Zernike correlation length](../landau-ginzburg-and-critical-scaling/landau-ginzburg-functional-and-ornstein-zernike.md): the Landau–Ginzburg Hamiltonian with its quartic term

## Proof depends on

- [Gaussian integral](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): integrating out each decoupled shell mode, whose weight is normalizable because $t + K q^2 > 0$ on the shell
- [Gaussian central second moment](../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/integral-sub-sq-gaussian-real.md): the variance of each shell mode, which gives the propagator $1/(t + K k^2)$ in the first cumulant

## Sources

- M. Kardar, *8.334 Statistical Mechanics II: Statistical Physics of Fields*, MIT OpenCourseWare, Spring 2014, Lecture Note 10, §IV.E "Perturbative RG (First Order)", pp. 59–62, eqs. (IV.28)–(IV.44); Lecture Note 9, §IV.A, p. 53, eqs. (IV.2)–(IV.6) (the quartic term in Fourier space and the Gaussian two-point function), and §IV.D, p. 57, eq. (IV.24) (the shell factor $S_d / (2\pi)^d$). <https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec10/>, <https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec9/>
- D. Tong, *Statistical Field Theory*, University of Cambridge Part III Mathematical Tripos lecture notes, Michaelmas Term 2017, §3.5 "The Epsilon Expansion", p. 90 (the formula $\Omega_{d-1} = 2\pi^{d/2} / \Gamma(d/2)$ for the total surface measure of $\{x \in \mathbb R^d : |x| = 1\}$, which is $S_d$ here). <https://davidtong.org/pdfs/teaching/statistical-field-theory/sft.pdf>
