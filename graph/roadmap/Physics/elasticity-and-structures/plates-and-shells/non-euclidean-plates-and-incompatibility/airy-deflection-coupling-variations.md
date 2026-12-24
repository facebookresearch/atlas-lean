# First variations of the Airy–deflection coupling

Let $\omega\subset\mathbb R^2$ be a bounded simply connected Lipschitz domain, and put $V=H^2_0(\omega)$ over the reals. For an Airy potential $v\in V$ and a deflection $w\in V$, consider the coupling term

$$
M(v,w)=-\frac12\int_\omega [w,w]v\,dx,
$$

where the bracket uses weak derivatives. For every test direction $z\in V$ the two derivatives with respect to the real parameter $t$ satisfy

$$
\left.\frac{d}{dt}M(v+tz,w)\right|_{t=0}
=-\frac12\int_\omega [w,w]z\,dx,
$$

$$
\left.\frac{d}{dt}M(v,w+tz)\right|_{t=0}
=-\int_\omega [z,w]v\,dx
=-\int_\omega [v,w]z\,dx.
$$

## Depends on

- [Monge–Ampère bracket of Sobolev plate fields](sobolev-monge-ampere-bracket.md)
- [Derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Moving a clamped test function into the Monge–Ampère bracket](clamped-bracket-integration-by-parts.md)
- [Derivative of a sum](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md)
- [Derivative of a product](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)

## Sources

- E. Fabbrini, A. A. León Baldelli and P. Cesana, Applied Mathematical Modelling 148 (2025), 116234, [arXiv:2501.15959v1, §3, Remark 3.2 and proof of Theorem 3.1, (5)–(8), p. 5](https://arxiv.org/pdf/2501.15959v1#page=5). The variations here concern just the mixed term in (5), with the paper's Airy variable $v$.
