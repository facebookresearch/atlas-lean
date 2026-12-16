# Benaim-Hofbauer-Sorin stochastic approximation of differential inclusions

Benaim, Hofbauer and Sorin extended the dynamical-systems approach to stochastic approximation from ODEs to differential inclusions: limit sets of approximate solutions are internally chain transitive, which settles the long-run behavior of fictitious play.

**Setting.** Let $\Phi:\mathbb{R}^m\rightrightarrows\mathbb{R}^m$ have nonempty compact convex values, a closed graph, and linear growth: $\sup_{w\in\Phi(x)}\|w\|\le c(1+\|x\|)$. Solutions are absolutely continuous $\mathbf{x}:\mathbb{R}\to\mathbb{R}^m$ with $\dot{\mathbf{x}}(t)\in\Phi(\mathbf{x}(t))$ almost everywhere; $\mathcal{S}_x$ denotes the solutions with $\mathbf{x}(0)=x$. A continuous $z:[0,\infty)\to\mathbb{R}^m$ is an asymptotic pseudotrajectory if for every $T>0$

$$
\lim_{t\to\infty}\ \inf_{\mathbf{x}\in\mathcal{S}_{z(t)}}\ \sup_{0\le h\le T}\|z(t+h)-\mathbf{x}(h)\|=0 .
$$

Its limit set is $L(z)=\bigcap_{t\ge 0}\overline{z([t,\infty))}$. A compact set $L$ is internally chain transitive if it is invariant (each point of $L$ lies on a solution contained in $L$) and any two points of $L$ are joined, for every $\varepsilon>0$ and $T>0$, by an $(\varepsilon,T)$-chain of solution pieces lying in $L$.

**Theorem (Benaim, Hofbauer and Sorin 2005).**

- The limit set of every bounded asymptotic pseudotrajectory of $\Phi$ is internally chain transitive.
- If $L$ is internally chain transitive and meets the basin of attraction of an attractor $A$ of $\Phi$, then $L\subseteq A$.
- Bounded sequences with $x_{n+1}-x_n-\gamma_{n+1}U_{n+1}\in\gamma_{n+1}\Phi(x_n)$, step sizes $\gamma_n>0$ with $\gamma_n\to 0$ and $\sum_n\gamma_n=\infty$, and noise whose weighted partial sums over windows of length at most $T$ vanish uniformly for each $T$, interpolate to bounded asymptotic pseudotrajectories.
- For discrete fictitious play in a finite game, $x_{n+1}=x_n+\frac{1}{n+1}(b_{n+1}-x_n)$ with $b_{n+1}$ a best reply to $x_n$; hence the limit set of empirical frequencies is internally chain transitive for $\dot x\in BR(x)-x$ and lies in every global attractor of that inclusion.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Compactness of solution sets (closed graph, convex values, linear growth) shows that shifted pseudotrajectories converge to solutions, giving invariance of $L(z)$.
- Splice pieces of $z$ to build $(\varepsilon,T)$-chains inside $L(z)$.
- Prove the attractor property via a Lyapunov-type characterization of attractors and their basins.
- Fictitious play: the noise is zero and $\gamma_n=1/n$, so the interpolated empirical process is an asymptotic pseudotrajectory of the best-response inclusion.

## Sources

- Benaim, M., Hofbauer, J., and Sorin, S. (2005). Stochastic approximations and differential inclusions. SIAM Journal on Control and Optimization 44, 328-348. [doi:10.1137/s0363012904439301](https://doi.org/10.1137/s0363012904439301)
