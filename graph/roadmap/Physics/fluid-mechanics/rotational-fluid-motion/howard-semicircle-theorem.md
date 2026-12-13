# Howard's semicircle theorem

The complex phase speed of every unstable normal mode of an inviscid, stably stratified parallel shear flow lies inside the semicircle in the upper half-plane whose diameter is the range of the background flow velocity.

Let $U \in C^2([z_1, z_2]; \mathbb{R})$ and $N^2 \in C^0([z_1, z_2]; \mathbb{R})$ with $N^2(z) \ge 0$ on $[z_1, z_2]$, and set $U_{\min} = \min_{[z_1, z_2]} U$ and $U_{\max} = \max_{[z_1, z_2]} U$. Suppose $\hat{w} \in C^2([z_1, z_2]; \mathbb{C})$ is a nontrivial solution of the Taylor–Goldstein boundary-value problem

$$
\hat{w}''(z) + \left(\frac{N^2(z)}{(U(z) - c)^2} - \frac{U''(z)}{U(z) - c} - k^2\right)\hat{w}(z) = 0, \qquad \hat{w}(z_1) = \hat{w}(z_2) = 0,
$$

with real wavenumber $k > 0$ and complex phase speed $c = c_r + i c_i$ satisfying $c_i > 0$. Then $c$ lies strictly inside Howard's semicircle:

$$
\left(c_r - \frac{U_{\min} + U_{\max}}{2}\right)^2 + c_i^2 \le \left(\frac{U_{\max} - U_{\min}}{2}\right)^2,
$$

and in particular $U_{\min} < c_r < U_{\max}$ and $0 < c_i \le (U_{\max} - U_{\min})/2$. Moreover, when $N^2 > 0$ somewhere on $[z_1, z_2]$ where $\hat{w} \neq 0$, the inequality is strict.

## Depends on

- [Miles–Howard stability theorem](miles-howard-stability-theorem.md)

## Proof depends on

None.

## Sources

- L. N. Howard, *Note on a paper of John W. Miles*, J. Fluid Mech. 10(4) (1961), 509–512, pp. 510–511, [DOI:10.1017/s0022112061000317](https://doi.org/10.1017/s0022112061000317).
- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press (2004), Section 44, pp. 330–332, [DOI:10.1017/cbo9780511616938](https://doi.org/10.1017/cbo9780511616938).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 9.4.2, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
