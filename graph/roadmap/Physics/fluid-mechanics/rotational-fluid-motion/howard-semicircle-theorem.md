# Howard's semicircle theorem

Howard (1961) states that the complex phase speed of every unstable normal mode of an inviscid, stably stratified parallel shear flow lies in the semicircle in the upper half-plane whose diameter is the range of the background flow velocity.

Let $z_1 < z_2$, let $U \in C^2([z_1, z_2]; \mathbb{R})$ and $N^2 \in C^0([z_1, z_2]; \mathbb{R})$ with $N^2(z) \ge 0$ on $[z_1, z_2]$, and set $U_{\min} = \min_{[z_1, z_2]} U$ and $U_{\max} = \max_{[z_1, z_2]} U$. Let $k > 0$, let $c \in \mathbb{C}$ with $\operatorname{Im} c > 0$, and suppose $\hat{w} \in C^2([z_1, z_2]; \mathbb{C})$, not identically zero, solves the Taylor–Goldstein boundary-value problem

$$
\hat{w}''(z) + \left(\frac{N^2(z)}{(U(z) - c)^2} - \frac{U''(z)}{U(z) - c} - k^2\right)\hat{w}(z) = 0, \qquad \hat{w}(z_1) = \hat{w}(z_2) = 0.
$$

Howard (1961, pp. 510–511) and Drazin and Reid (2004, Section 44, pp. 330–332) state that then $c$ lies in Howard's semicircle,

$$
\left(\operatorname{Re} c - \frac{U_{\min} + U_{\max}}{2}\right)^2 + (\operatorname{Im} c)^2 \le \left(\frac{U_{\max} - U_{\min}}{2}\right)^2,
$$

that $U_{\min} < \operatorname{Re} c < U_{\max}$, and that $\operatorname{Im} c \le (U_{\max} - U_{\min})/2$.

## Remarks

- Howard (1961, pp. 510–511) phrases the result as $c$ lying inside the semicircle, with strict inequality for unstable modes. The bound above is stated with $\le$; the strict inequalities $U_{\min} < \operatorname{Re} c < U_{\max}$ are part of the statement.
- Since $\operatorname{Im} c > 0$, $U(z) - c \neq 0$ on $[z_1, z_2]$, so the equation may equivalently be multiplied through by $U(z) - c$.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. N. Howard, *Note on a paper of John W. Miles*, J. Fluid Mech. 10(4) (1961), 509–512, [DOI:10.1017/s0022112061000317](https://doi.org/10.1017/s0022112061000317), pp. 510–511 (not read; unverified).
- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press (2004), [DOI:10.1017/cbo9780511616938](https://doi.org/10.1017/cbo9780511616938), Section 44, pp. 330–332 (not read; unverified).
