# Hitting probabilities and overall minimum of a regular diffusion that drifts upwards

Let $(P_x)$ be a [regular diffusion](regular-diffusion-on-an-interval.md) on $(A,B)$ with a scale function $s$ such that $s(A)=-\infty$ and $s(B)<\infty$. Put $h(y)=s(B)-s(y)>0$ and $\gamma=\inf\{X_t:0\le t<\zeta\}$. For every $x\in(A,B)$:

1. $P_x(T_y<\zeta)=1$ for $x\le y<B$, and $P_x(T_y<\zeta)=h(x)/h(y)$ for $A<y\le x$. So $P_x(T_y=\infty)=\frac{s(x)-s(y)}{h(y)}$ for $A<y\le x$.
2. $P_x$-almost surely $X_t\to B$ as $t\uparrow\zeta$, $\gamma>A$, and $\gamma$ is attained.
3. $P_x(\gamma<y)=P_x(\gamma\le y)=h(x)/h(y)$ for $A<y\le x$. So $\gamma$ has a continuous distribution function, and $P_x(\gamma<x)=1$.
4. For each $y\in(A,x)$, $P_x$-almost surely $T_{y'}\to T_y$ in $[0,\infty]$ as $y'\to y$.

## Depends on

- [Regular diffusions on an interval and their scale functions](regular-diffusion-on-an-interval.md)

## Proof depends on

- [A regular diffusion leaves each point at once in both directions](leaving-a-point-at-once.md), for item 4

## Expansion

The proof lets the ends of an exit interval tend to $A$ and to $B$. A source check compares items 2 and 3 with the cited article.

## Sources

- L. C. G. Rogers, *Williams' characterisation of the Brownian excursion law: proof and applications*, Séminaire de Probabilités XV, Lecture Notes in Mathematics 850, Springer (1981), 227–250, [Numdam](http://www.numdam.org/item/SPS_1981__15__227_0/), Section 3, Theorem 3.4 and equations (18)–(22) (pp. 237–238), for the law of the minimum, as background.
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter VII, Section 3 (not read; unverified), as background.

The proofs are derived here.
