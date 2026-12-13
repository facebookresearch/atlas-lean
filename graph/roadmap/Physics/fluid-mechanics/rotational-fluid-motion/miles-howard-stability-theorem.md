# Miles–Howard stability theorem

An inviscid, stably stratified parallel shear flow is linearly stable to all normal-mode perturbations whenever the local gradient Richardson number is at least one quarter everywhere in the domain.

Let $U \in C^2([z_1, z_2]; \mathbb{R})$ and $N^2 \in C^0([z_1, z_2]; \mathbb{R})$ with $N^2(z) \ge 0$ be the background horizontal velocity and squared buoyancy frequency of a Boussinesq stratified parallel shear flow bounded by rigid horizontal planes at $z = z_1 < z_2$. Consider a normal-mode vertical velocity perturbation $w'(x, z, t) = \operatorname{Re}(\hat{w}(z) e^{ik(x - ct)})$ with real wavenumber $k > 0$, complex phase speed $c = c_r + i c_i \in \mathbb{C}$, and nontrivial $\hat{w} \in C^2([z_1, z_2]; \mathbb{C})$ satisfying the Taylor–Goldstein equation

$$
\hat{w}''(z) + \left(\frac{N^2(z)}{(U(z) - c)^2} - \frac{U''(z)}{U(z) - c} - k^2\right)\hat{w}(z) = 0, \qquad \hat{w}(z_1) = \hat{w}(z_2) = 0.
$$

Define the local gradient Richardson number $\operatorname{Ri}(z) = N^2(z) / (U'(z))^2$ where $U'(z) \neq 0$ (and $+\infty$ where $U'(z) = 0$ and $N^2(z) > 0$). If $c_i > 0$, then setting $G(z) = \hat{w}(z) / (U(z) - c)^{1/2}$ (with a smooth branch of the square root on the lower half-plane, where $U - c$ takes its values ($\operatorname{Im}(U - c) = -c_i < 0$)) yields Howard's identity

$$
\int_{z_1}^{z_2} \left(|G'(z)|^2 + k^2 |G(z)|^2\right) dz + \int_{z_1}^{z_2} \left(N^2(z) - \frac{1}{4}(U'(z))^2\right) \frac{|G(z)|^2}{|U(z) - c|^2}\,dz = 0.
$$

Consequently, if $N^2(z) \ge \frac{1}{4}(U'(z))^2$ for all $z \in [z_1, z_2]$ (equivalently $\operatorname{Ri}(z) \ge \frac{1}{4}$ everywhere), then no exponentially growing normal mode ($c_i > 0$) exists.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. W. Miles, *On the stability of heterogeneous shear flows*, J. Fluid Mech. 10(4) (1961), 496–508, Theorem 1, pp. 499–502, [DOI:10.1017/s0022112061000305](https://doi.org/10.1017/s0022112061000305).
- L. N. Howard, *Note on a paper of John W. Miles*, J. Fluid Mech. 10(4) (1961), 509–512, pp. 509–510, [DOI:10.1017/s0022112061000317](https://doi.org/10.1017/s0022112061000317).
- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press (2004), Section 44, pp. 327–330, [DOI:10.1017/cbo9780511616938](https://doi.org/10.1017/cbo9780511616938).
