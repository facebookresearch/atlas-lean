# The paths of a regular diffusion before and after its overall minimum

Let $(P_x)$ be a [regular diffusion](regular-diffusion-on-an-interval.md) on $(A,B)$ with a scale function $s$ such that $s(A)=-\infty$ and $s(B)<\infty$. Let $b\in(A,B)$ and $\gamma=\inf\{X_t:0\le t<\zeta\}$.

1. $P_b$-almost surely there is exactly one $\rho\in[0,\zeta)$ with $X_\rho=\gamma$.
2. For $z\in(A,B)$ let $\nu_z=\inf\{t>\rho:X_t=z\}$, which is finite almost surely on $\{\gamma<z\}$. For all bounded measurable functions $u$ on $(A,B)$ and $F,K$ on $\Omega$,

    $$
    E_b\bigl[u(\gamma)\,F\bigl((X_{t\wedge\rho})_{t\ge0}\bigr)\,K\bigl((X_{\nu_z+t})_{t\ge0}\bigr);\ \gamma<z\bigr]
    =\int_{(A,\,z\wedge b)}u(y)\;E_b\bigl[F\bigl((X_{t\wedge T_y})_{t\ge0}\bigr)\mid T_y<\zeta\bigr]\;E_z\bigl[K\mid T_y=\infty\bigr]\;P_b(\gamma\in dy).
    $$

So, given $\gamma=y$, the path up to the minimum has the law of the path up to $T_y$ conditioned on a visit to $y$, and for every $z>y$ the path after the next visit to $z$ is independent of it and has the law of the diffusion started at $z$ and conditioned not to visit $y$.

## Depends on

- [Regular diffusions on an interval and their scale functions](regular-diffusion-on-an-interval.md)
- [Hitting probabilities and overall minimum of a regular diffusion that drifts upwards](hitting-probabilities-and-overall-minimum.md)

## Proof depends on

- [Hitting probabilities and overall minimum of a regular diffusion that drifts upwards](hitting-probabilities-and-overall-minimum.md)
- [A regular diffusion leaves each point at once in both directions](leaving-a-point-at-once.md), for item 1
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md), to pass from continuous to measurable functions

## Expansion

The proof replaces the minimum by the lowest level of a finite grid that the path reaches, and shows that a second visit to this level after a visit to $z$ is negligible when the grid is refined. A source check compares the formula with the cited article.

## Sources

- L. C. G. Rogers, *Williams' characterisation of the Brownian excursion law: proof and applications*, Séminaire de Probabilités XV, Lecture Notes in Mathematics 850, Springer (1981), 227–250, [Numdam](http://www.numdam.org/item/SPS_1981__15__227_0/), Section 3, Theorem 3.4 and equations (18)–(22) (pp. 237–238), as background.

The statement in this form and its proof are derived here.
