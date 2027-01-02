# Kronecker’s double-series identity for the elliptic theta function

Let $\tau\in\mathbb C$ satisfy $\operatorname{Im}\tau>0$. Put $e(w)=\exp(2\pi i w)$, $a(z)=\operatorname{Im}z/\operatorname{Im}\tau$, and $\xi=(1+\tau)/2$. Use the zero-characteristic theta function $\theta(z;\tau)=\sum_{k\in\mathbb Z}e(\tau k^2/2+kz)$, with $\theta'$ denoting the derivative in $z$. If $z_1,z_2\in\mathbb C$ have $a(z_1),a(z_2)\notin\mathbb Z$, then

$$
\sum_{\substack{m,n\in\mathbb Z\\(a(z_1)+m)(a(z_2)+n)>0}}\operatorname{sgn}(a(z_1)+m)\,e(\tau mn+nz_1+mz_2)
=\frac{\theta'(\xi;\tau)}{2\pi i}\,\frac{\theta(z_1+z_2-\xi;\tau)}{\theta(z_1-\xi;\tau)\,\theta(z_2-\xi;\tau)}.
$$

Here $\operatorname{sgn}(t)$ is $1$ for positive $t$ and $-1$ for negative $t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Polishchuk, "Massey and Fukaya products on elliptic curves", Advances in Theoretical and Mathematical Physics 4 (2000), 1187–1207, doi:10.4310/atmp.2000.v4.n6.a1, §§2.2–2.3, equation (2.3.4), pp. 1194–1195.
