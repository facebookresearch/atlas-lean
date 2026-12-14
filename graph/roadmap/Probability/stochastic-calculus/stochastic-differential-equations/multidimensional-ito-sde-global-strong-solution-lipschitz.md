# Global strong solutions of multidimensional Itô SDEs with Lipschitz coefficients

Let $T>0$ and $d,m\geq 1$. Let $W$ be a standard $m$-dimensional Brownian motion, and let $\xi$ be an $\mathbb{R}^d$-valued initial condition independent of $W$ with $\mathbb{E}|\xi|^2<\infty$. Let $b:[0,T]\times\mathbb{R}^d\to\mathbb{R}^d$ and $\sigma:[0,T]\times\mathbb{R}^d\to\mathbb{R}^{d\times m}$ be measurable. Suppose that for some $C>0$ and all $t\in[0,T]$ and $x,y\in\mathbb{R}^d$,

$$
|b(t,x)|+\|\sigma(t,x)\|_{\mathrm F}\leq C(1+|x|)
$$

and

$$
|b(t,x)-b(t,y)|+\|\sigma(t,x)-\sigma(t,y)\|_{\mathrm F}\leq C|x-y|.
$$

Then the Itô SDE

$$
dX_t=b(t,X_t)\,dt+\sigma(t,X_t)\,dW_t,\qquad X_0=\xi,
$$

has a global strong solution with continuous paths and $\mathbb{E}\int_0^T|X_s|^2\,ds<\infty$. It is pathwise unique: any two strong solutions on the same filtered probability space with the same $W$ and $\xi$ are indistinguishable.

## Depends on

- [Multidimensional Brownian motion](../construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Itô integral process](../it-integral/ito-integral-2.md)

## Proof depends on

- [Itô isometry for progressive integrands](../it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)

## Sources

- G. A. Pavliotis, *Stochastic Processes and Applications: Diffusion Processes, the Fokker–Planck and Langevin Equations*, Texts in Applied Mathematics 60, Springer, 2014, [doi:10.1007/978-1-4939-1323-7](https://doi.org/10.1007/978-1-4939-1323-7); read in the author's November 11, 2015 manuscript at <https://www.ma.imperial.ac.uk/~pavl/PavliotisBook.pdf>: Section 3.3, Definition 3.5 and Theorem 3.6, equations (3.35)–(3.39), pp. 57–58.
