# Feller's test for explosion

Whether a one-dimensional diffusion reaches the boundary of its interval in finite time is decided by the behaviour of an explicit integral at the endpoints.

**Theorem (Feller's test for explosion).** Let $-\infty\le\ell<r\le\infty$, let $b,\sigma:(\ell,r)\to\mathbb R$ be Borel with $\sigma(x)\ne0$ for all $x$ and $1/\sigma^2$, $b/\sigma^2$ locally integrable on $(\ell,r)$, and let $X$ be a weak solution of $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ started at $x\in(\ell,r)$ up to its exit time $S=\lim_n\inf\{t:X_t\notin(a_n,b_n)\}$, where $a_n\downarrow\ell$, $b_n\uparrow r$. Fix $c\in(\ell,r)$, let $p(x)=\int_c^x\exp\bigl(-\int_c^y2b(z)\sigma(z)^{-2}dz\bigr)dy$ be the scale function, and

$$v(x)=\int_c^xp'(y)\int_c^y\frac{2\,dz}{p'(z)\sigma(z)^2}\,dy\qquad(x\in(\ell,r)).$$

Then $\Pr_x(S=\infty)=1$ for every $x\in(\ell,r)$ if and only if $v(\ell+)=v(r-)=\infty$.

## Expansion

Define the scale function and speed measure and show that p(X) is a local martingale. Show that v solves the ordinary differential equation (1/2) sigma^2 v'' + b v' = 1 almost everywhere, with v' locally absolutely continuous and v(c) = v'(c) = 0, and that exp(-t) times a related function of X is a supermartingale. Use this to show finiteness of v at an endpoint forces positive probability of reaching it in finite time, and infiniteness at both endpoints prevents explosion, by optional stopping at the exit times of the approximating intervals.

## Depends on

- [Locally Lipschitz SDEs up to the exit time](../../stochastic-differential-equations/locally-lipschitz-sdes-explosion-and-exit-times.md)

## Proof depends on

- [Locally Lipschitz SDEs up to the exit time](../../stochastic-differential-equations/locally-lipschitz-sdes-explosion-and-exit-times.md)
- [Itô's formula for Itô processes with locally integrable coefficients](../../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)
- [Optional stopping for martingales at two bounded stopping times](../../../martingales/optional-stopping-theorem/expected-stopped-value-eq.md)

## Sources

- I. Karatzas and S. E. Shreve, Brownian Motion and Stochastic Calculus, 2nd ed., Springer (1991), Chapter 5, Theorem 5.5.29, <https://doi.org/10.1007/978-1-4612-0949-2>.
- W. Feller, The parabolic differential equations and the associated semi-groups of transformations, Annals of Mathematics 55 (1952), 468-519, <https://doi.org/10.2307/1969644>.
