# Logarithmic asymptotics of the square-lattice Green profile

Let $L=\mathbb Z+i\mathbb Z$ with the positive graph Laplacian $(\Delta_L g)(z)=4g(z)-g(z+1)-g(z-1)-g(z+i)-g(z-i)$, and let $\delta_0$ be $1$ at $0$ and $0$ elsewhere. There are a function $g:L\to\mathbb R$ with $\Delta_Lg=\delta_0$ and a constant $c_0$ such that

$$
g(z)=-\frac{1}{2\pi}\log|z|+c_0+O\bigl(|z|^{-2}\bigr)\qquad(|z|\to\infty).
$$

In particular $g(z)-g(z-a)\to0$ as $|z|\to\infty$ for every $a\in L$. One such $g$ is $-a/4$, where $a(z)=\sum_{n\ge0}\bigl(\mathbb P(S_n=0)-\mathbb P(S_n=z)\bigr)$ is the potential kernel of simple random walk $(S_n)$ on $L$ started at $0$; it satisfies $\frac14\sum_{|e|=1}a(z+e)-a(z)=\delta_0(z)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

A good expansion links:

- a page for the function $g(z)=-\frac{1}{4\pi^2}\int_{[-\pi,\pi]^2}\frac{1-\cos(x\theta+y\phi)}{4-2\cos\theta-2\cos\phi}\,d\theta\,d\phi$, $z=x+iy$, with $\Delta_Lg=\delta_0$ and $g=-a/4$;
- a page for the decay $O(|z|^{-2})$ of the Fourier coefficients of a bounded function on the torus that is smooth except at one point $\xi_0$, with derivatives of order $k\le3$ bounded by a multiple of $|\xi-\xi_0|^{-k}$;
- a page for the logarithmic behaviour of $\int_{\mathbb R^2}\chi(\xi)(1-\cos(z\cdot\xi))|\xi|^{-2}\,d\xi$ for a smooth radial cutoff $\chi$.

It also compares the statement with the two results cited below for the same estimate.

## Sources

- R. Kenyon, *Conformal invariance of domino tiling*, Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), Lemma 12, equation (3), p. 13 (not read; unverified), for the normalization by the positive graph Laplacian; it cites A. Stöhr, "Über einige lineare partielle Differenzengleichungen mit konstanten Koeffizienten III", *Mathematische Nachrichten* 3 (1954), 330–357, as listed there (not read; unverified)
- G. F. Lawler and V. Limic, *Random Walk: A Modern Introduction*, Cambridge Studies in Advanced Mathematics 123, Cambridge University Press, 2010, Section 4.4.1, Propositions 4.4.2 and 4.4.3 and Theorem 4.4.4 (not read; unverified), for the potential kernel in two dimensions

The main result is derived here.
