# Ideal-attraction transform and pressure supports

Adding an ideal quadratic attraction to a pressure is a convex variational transform. Its active shifts are exactly its maximizing densities, and its complete pressure subdifferential is the convex hull of explicitly transformed supports of the original pressure.

Let $Q=Q_\phi$ and $H=H_\phi$ be the pressure and canonical thermodynamic function of a potential in the stable bounded radial family. For $a>0$, define

$$
(T_aQ)(\beta,h)
:=\sup_{u\in\mathbb{R}}
\left\{Q(\beta,h+\beta au)-\frac{\beta a}{2}u^2\right\}.
$$

A value $u$ attaining the supremum is an **active shift**, and its shifted parameter is

$$
x_u=(\beta,h+\beta au).
$$

For $0<a\leq2(A+1)$,

$$
(T_aQ)(\beta,h)
=\max_{d\geq0}
\left\{hd-H(\beta,d)+\frac{\beta a}{2}d^2\right\}.
$$

The active shifts are exactly the maximizing densities in this formula. On each compact parameter set they form a nonempty compact set in a common bounded interval, uniformly over the radial family and the permitted masses. The transform is finite and convex, and $0\leq T_aQ-Q\leq C_Da$ on compact $D$.

If $u$ is active, then for every $r\in\mathbb{R}$,

$$
Q(x_u+(0,r))\leq Q(x_u)+ur+\frac{r^2}{2\beta a}.
$$

Consequently every support $(e,d)\in\partial Q(x_u)$ has $d=u$. The full subdifferential of the transform is

$$
\partial(T_aQ)(\beta,h)
=\operatorname{conv}
\bigcup_{u\ \mathrm{active}}
\left\{\left(e+\frac{a}{2}u^2,u\right):(e,u)\in\partial Q(x_u)\right\}.
$$

Every generator displayed on the right is itself an actual supporting slope of $T_aQ$.

## Depends on

- [Stable bounded radial potential family and thermodynamic functions](stable-bounded-radial-family-and-thermodynamic-functions.md)

## Sources

- OpenAI, *A radial continuum phase transition with algebraic decay* (24 September 2026), Section 4, Definition 4.1, Propositions 4.2 and 4.4, and Lemma 4.3, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-radial-continuum-phase-transition-with-algebraic-decay-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
