# Parallel transport along a surface path

Let $\Sigma$ be a smooth surface and $\gamma:[a,b]\to\Sigma$ a piecewise smooth curve, and put $p=\gamma(a)$ and $q=\gamma(b)$. Given a tangent vector $w\in T_p\Sigma$, there is a unique parallel tangent field $t\mapsto w(t)$ along $\gamma$ such that $w(a)=w$. The vector $w(b)\in T_q\Sigma$ is called the parallel transport of $w$ along $\gamma$ in $\Sigma$, and is written $\iota_\gamma(w)$.

Here a smooth surface is a connected subset of $\mathbb R^3$ that, in suitable coordinates, is locally the graph of a smooth function. A tangent field along a smooth curve is parallel when its derivative at each time is perpendicular to the tangent plane at that point. Along a piecewise smooth curve, a parallel tangent field is continuous and parallel on each smooth arc, as on the definition page linked below.

## Proof sketch

First assume that $\gamma$ is smooth and lies in one chart $(u,v)\mapsto s(u,v)$ of $\Sigma$, with $\gamma(t)=s(u(t),v(t))$. Put $U(t)=s_u(u(t),v(t))$ and $V(t)=s_v(u(t),v(t))$, and let $\nu(t)$ be the unit normal of $\Sigma$ at $\gamma(t)$. The conditions $w(t)\in T_{\gamma(t)}\Sigma$ and $w'(t)\perp T_{\gamma(t)}\Sigma$ read

$$\langle w(t),\nu(t)\rangle=0,\qquad \langle w'(t),U(t)\rangle=0,\qquad \langle w'(t),V(t)\rangle=0.$$

Written in components, this is a system of ordinary differential equations for the components of $w$. The existence and uniqueness theorem for such systems gives a solution with $w(a)=w$. Its length is constant, so the solution is defined on the whole interval $[a,b]$.

If $\gamma$ is only piecewise smooth, or if no single chart covers it, cut it into smooth arcs $\gamma_1,\dots,\gamma_n$, each lying in one chart, and apply the smooth case to the arcs one after the other.

## Expansion

Derived here, not stated by the cited sources: the system above is linear, and transport is a linear map.

- On a smooth arc in one chart, differentiating $\langle w,\nu\rangle=0$ gives $\langle w',\nu\rangle=-\langle w,\nu'\rangle$. Since $w'$ is perpendicular to the tangent plane, $w'=\langle w',\nu\rangle\,\nu$. So a tangent field $w$ is parallel exactly when $w'=-\langle w,\nu'\rangle\,\nu$ and $\langle w(a),\nu(a)\rangle=0$. This is a linear equation in $\mathbb R^3$ with smooth coefficients on the closed arc. Extended constantly beyond the ends of the arc, its right-hand side is globally Lipschitz in $w$, so it has exactly one solution for each initial vector. Every solution starting in the tangent plane stays in it, because $\langle w,\nu\rangle$ then has zero derivative.
- Sums and scalar multiples of parallel fields along $\gamma$ are parallel. By uniqueness, $\iota_\gamma:T_p\Sigma\to T_q\Sigma$ is therefore linear. Applying the same argument to the reversed curve shows that $\iota_\gamma$ is invertible.

## Remarks

The source's claims beyond the statement above. "From Exercise 16.1, it follows that parallel transport $\iota_\gamma: \mathrm T_p\to\mathrm T_q$ is an isometry. In general, the parallel transport $\iota_\gamma: \mathrm T_p\to\mathrm T_q$ depends on the choice of $\gamma$; that is, for another curve $\gamma_1$ connecting $p$ to $q$ in $\Sigma$, the parallel transports $\iota_{\gamma_1}$ and $\iota_\gamma$ might be different." (p. 135)

## Depends on

- [Parallel tangent field along a surface path](parallel-tangent-field.md)
- [Tangent plane of a smooth embedded surface](../tangent-plane-of-an-embedded-surface.md)

## Proof depends on

- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Sources

- Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, [v7, Proposition–Definition 16.2, p. 134, with the sketch of proof and the remarks after it, p. 135](https://arxiv.org/pdf/2012.11814v7#page=134). It defines smooth surfaces in §8B, p. 76, and parallel tangent fields along smooth curves in §16A, p. 134. The proof applies its Theorem A.29 on ordinary differential equations and its Exercise 16.1(a), the constant length of a parallel field.
