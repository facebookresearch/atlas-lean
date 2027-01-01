# Miles–Howard stability theorem

Miles (1961) and Howard (1961) state that an inviscid, stably stratified parallel shear flow is linearly stable to all normal-mode perturbations whenever the local gradient Richardson number is at least one quarter everywhere in the domain.

Let $z_1 < z_2$, $\rho_0 > 0$ and $g > 0$, let $U \in C^2([z_1, z_2]; \mathbb{R})$ and $\bar{\rho} \in C^1([z_1, z_2]; \mathbb{R})$ be the background horizontal velocity and density of a Boussinesq stratified parallel shear flow bounded by rigid horizontal planes at $z = z_1$ and $z = z_2$, and let $N^2(z) = -(g/\rho_0)\,\bar{\rho}'(z)$ be the squared buoyancy frequency, with one-sided derivatives at the endpoints. Consider a normal-mode vertical velocity perturbation $w'(x, z, t) = \operatorname{Re}(\hat{w}(z) e^{ik(x - ct)})$ with real wavenumber $k > 0$, complex phase speed $c \in \mathbb{C}$, and $\hat{w} \in C^2([z_1, z_2]; \mathbb{C})$ satisfying the Taylor–Goldstein boundary-value problem

$$
\hat{w}''(z) + \left(\frac{N^2(z)}{(U(z) - c)^2} - \frac{U''(z)}{U(z) - c} - k^2\right)\hat{w}(z) = 0, \qquad \hat{w}(z_1) = \hat{w}(z_2) = 0.
$$

Miles (1961, Theorem 1, pp. 499–502), Howard (1961, pp. 509–510) and Drazin and Reid (2004, Section 44, pp. 327–330) state that if

$$
N^2(z) \ge \frac{1}{4}\,U'(z)^2 \quad \text{for every } z \in [z_1, z_2],
$$

that is, if the local gradient Richardson number $\operatorname{Ri}(z) = N^2(z)/U'(z)^2$ is at least $\frac{1}{4}$ wherever $U'(z) \neq 0$ and $N^2(z) \ge 0$ wherever $U'(z) = 0$, then for every $k > 0$ and every $c$ with $\operatorname{Im} c \neq 0$ every solution $\hat{w}$ of the problem above vanishes identically on $[z_1, z_2]$. In particular, no exponentially growing normal mode ($\operatorname{Im} c > 0$) exists.

## Remarks

- Howard (1961, pp. 509–510) states the identity behind the theorem: for $\operatorname{Im} c > 0$, the function $G(z) = \hat{w}(z)/(U(z) - c)^{1/2}$, with a smooth branch of the square root on the lower half-plane (where $U - c$ takes its values), satisfies

    $$
    \int_{z_1}^{z_2} \left(|G'(z)|^2 + k^2 |G(z)|^2\right) dz + \int_{z_1}^{z_2} \left(N^2(z) - \frac{1}{4}U'(z)^2\right) \frac{|G(z)|^2}{|U(z) - c|^2}\,dz = 0.
    $$

- Modes with $\operatorname{Im} c < 0$ are the complex conjugates of modes with $\operatorname{Im} c > 0$, since $U$ and $N^2$ are real.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. W. Miles, *On the stability of heterogeneous shear flows*, J. Fluid Mech. 10(4) (1961), 496–508, [DOI:10.1017/s0022112061000305](https://doi.org/10.1017/s0022112061000305), Theorem 1, pp. 499–502 (not read; unverified).
- L. N. Howard, *Note on a paper of John W. Miles*, J. Fluid Mech. 10(4) (1961), 509–512, [DOI:10.1017/s0022112061000317](https://doi.org/10.1017/s0022112061000317), pp. 509–510 (not read; unverified).
- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press (2004), [DOI:10.1017/cbo9780511616938](https://doi.org/10.1017/cbo9780511616938), Section 44, pp. 327–330 (not read; unverified).
