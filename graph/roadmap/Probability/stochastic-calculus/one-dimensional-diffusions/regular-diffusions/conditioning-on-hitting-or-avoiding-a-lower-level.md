# Conditioning a regular diffusion on hitting or avoiding a lower level

Let $(P_x)$ be a [regular diffusion](regular-diffusion-on-an-interval.md) on $(A,B)$ with a scale function $s$ such that $s(A)=-\infty$ and $s(B)<\infty$. Put $h=s(B)-s$ on $(A,B)$ and, for $c\in(A,B)$, $h_c=s-s(c)$ on $(c,B)$. Let $t\ge0$ and $\Gamma\in\mathcal F_t$.

1. For $A<y<x<B$,

    $$
    P_x\bigl(\Gamma\cap\{t<T_y\wedge\zeta\}\mid T_y<\zeta\bigr)=\frac1{h(x)}\,E_x\bigl[h(X_t);\ \Gamma\cap\{t<T_y\wedge\zeta\}\bigr].
    $$

2. For $A<c<x<B$,

    $$
    P_x\bigl(\Gamma\cap\{t<\zeta\}\mid T_c=\infty\bigr)=\frac1{h_c(x)}\,E_x\bigl[h_c(X_t);\ \Gamma\cap\{t<T_c\wedge\zeta\}\bigr].
    $$

So conditioning on a visit to the lower level $y$ gives, up to the time $T_y$, the Doob transform of $X$ by $h$, and conditioning on no visit to $c$ gives the Doob transform by $h_c$ of $X$ killed at $c$. For $y'<y<x$ the laws of $(X_{t\wedge T_y})_{t\ge0}$ under $P_x(\,\cdot\mid T_y<\zeta)$ and under $P_x(\,\cdot\mid T_{y'}<\zeta)$ are the same.

3. For bounded Borel functions $f$ on $(c,B)$ let $P^{(c)}_uf(x)=E_x[f(X_u);\,u<T_c\wedge\zeta]$ and $Q^{(c)}_uf=h_c^{-1}P_u^{(c)}(h_cf)$. These $Q_u^{(c)}$ form a semigroup, and under $P_x(\,\cdot\mid T_c=\infty)$ the process is a Markov process on $(c,B)$ with the transition operators $Q^{(c)}_u$. If $f$ is continuous, so is $Q^{(c)}_uf$. In the same way $X$ before $T_y$ under $P_x(\,\cdot\mid T_y<\zeta)$ has the transition operators $h^{-1}P^{(y)}_uh$ of the Doob transform of the semigroup killed at $T_y$. These kernels describe the path on $[0,T_y)$; the law of the stopped path $(X_{t\wedge T_y})_{t\ge0}$, which is held at $y$ from $T_y$ on, is obtained from it, as $T_y<\zeta$ almost surely under $P_x(\,\cdot\mid T_y<\zeta)$ and $X_{T_y}=y$.

In terms of generators: the *diffusion with the generator* $h_c^{-1}\mathcal G\,h_c$ means the Markov process on $(c,B)$ with the transition operators $Q^{(c)}_u$. If $f$ is a function on $(c,B)$ and $x\in(c,B)$ is a point at which $h_cf$ lies in the domain of the pointwise generator $\mathcal G^{(c)}$ of the killed semigroup $P^{(c)}$, then $(Q^{(c)}_uf(x)-f(x))/u\to h_c(x)^{-1}\mathcal G^{(c)}(h_cf)(x)$ as $u\downarrow0$; the formula is one at the points of $(c,B)$, not at $c$. The same holds for $h$ and the semigroup killed at $T_y$, on $(y,B)$.

## Depends on

- [Regular diffusions on an interval and their scale functions](regular-diffusion-on-an-interval.md)

## Proof depends on

- [Hitting probabilities and overall minimum of a regular diffusion that drifts upwards](hitting-probabilities-and-overall-minimum.md)
- [A regular diffusion leaves each point at once in both directions](leaving-a-point-at-once.md), for the continuity in item 3

## Related results

- [Backward generator of a one-dimensional diffusion](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/diffusion-generator.md)

## Expansion

The proof applies the Markov property at the time $t$ to the conditioning event. A source check compares the transforms with the cited article.

## Sources

- L. C. G. Rogers, *Williams' characterisation of the Brownian excursion law: proof and applications*, Séminaire de Probabilités XV, Lecture Notes in Mathematics 850, Springer (1981), 227–250, [Numdam](http://www.numdam.org/item/SPS_1981__15__227_0/), Section 3, Theorem 3.4 and equations (18)–(22) (pp. 237–238), for the two transformed generators, as background.

The statement in this form and its proof are derived here.
