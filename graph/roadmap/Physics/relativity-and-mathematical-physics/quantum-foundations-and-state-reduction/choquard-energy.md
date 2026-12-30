# Choquard energy at fixed mass

Take $u\in H^1(\mathbb R^3;\mathbb C)$: its real and imaginary parts and
their weak first derivatives are square integrable. Functions equal almost
everywhere are identified. With Lebesgue measure and Euclidean distance, put

$$
\begin{aligned}
 M(u)&=\int_{\mathbb R^3}|u(x)|^2\,dx,\\
 \mathcal E(u)&=\int_{\mathbb R^3}|\nabla u(x)|^2\,dx
   -\int_{\mathbb R^3}\int_{\mathbb R^3}
     \frac{|u(x)|^2|u(y)|^2}{|x-y|}\,dy\,dx.
\end{aligned}
$$

The gradient term sums the squared moduli of the three weak derivatives.
The second integral is the Newtonian interaction $D(|u|^2,|u|^2)$, with no
factor of $1/2$; the kernel can be set to zero on the diagonal.
For real $N>0$ define

$$
e(N)=\inf\{\mathcal E(u):u\in H^1(\mathbb R^3;\mathbb C),\ M(u)=N\}.
$$

The infimum is taken in the extended reals. A mass-$N$ minimizer has
$M(u)=N$ and $\mathcal E(u)=e(N)$.

## Depends on

- [Sobolev space on Euclidean space](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use $k=1$, $p=2$ componentwise.
- [Weak derivative](../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Newtonian interaction energy](newtonian-interaction-energy-positive.md): the convention for $D$.

## Proof depends on

- [Sobolev inequality on Euclidean space](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md): use the $H^1$ to $L^6$ estimate in dimension three.
- [Hölder's inequality](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): interpolate to $L^4$ so that the density lies in the domain $L^1\cap L^2$ of $D$.

## Expansion

Source check: compare the kinetic and interaction coefficients after rescaling the wave function.

## Sources

- E. Lenzmann, *Uniqueness of ground states for pseudorelativistic Hartree equations*, Analysis & PDE 2 (2009), §3, (3.4)–(3.5), with $2m=1$, wave function $\sqrt{2}\,u$, mass $2N$ and energy divided by two (not read; unverified).
