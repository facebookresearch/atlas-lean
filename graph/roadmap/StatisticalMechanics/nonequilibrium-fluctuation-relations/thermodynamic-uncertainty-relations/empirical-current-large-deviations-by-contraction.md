# Large deviations of the empirical current by contraction

**Theorem (Gingrich, Horowitz, Perunov and England, Eq. (2) and the following discussion, Eqs. (9)–(10), and the contraction preceding Eq. (11)).** Let $X=(X_t)_{t\ge 0}$ be an ergodic continuous-time Markov jump process on a finite state space $S$, started in its stationary law $\pi$. Its transition rates $r(y,z)\ge 0$ for distinct $y,z\in S$ satisfy $r(z,y)>0$ whenever $r(y,z)>0$. Let $E$ consist of one oriented pair for each unordered positive-rate edge. For $T>0$ and $e=(y,z)\in E$, let $J_T(e)$ count jumps from $y$ to $z$ minus jumps from $z$ to $y$ in $(0,T]$. Define $j_T=(J_T(e)/T)_{e\in E}\in\mathbb R^E$ and $p_T=(p_T(y))_{y\in S}\in\mathcal P(S)$, where $\mathcal P(S)$ is the set of probability laws on $S$ and $p_T(y)=T^{-1}\int_0^T \mathbf{1}_{\{X_t=y\}}\,dt$.

For $p\in\mathcal P(S)$ and $e=(y,z)\in E$, write $j^p(e)=p(y)r(y,z)-p(z)r(z,y)$ and $a^p(e)=2\sqrt{p(y)p(z)r(y,z)r(z,y)}$. Extend each $j\in\mathbb R^E$ antisymmetrically to reversed edges and by zero to all other pairs. Call $j$ conservative if $\sum_{z\in S}j(y,z)=0$ for every $y\in S$. The level-2.5 joint rate function of $(p_T,j_T)$ is

$$
I_{\mathrm{joint}}(p,j)=\begin{cases}
\displaystyle\sum_{e\in E}\Psi(j(e),j^p(e),a^p(e)), & j\text{ conservative},\\
+\infty, & \text{otherwise},
\end{cases}
$$

where for $x,b\in\mathbb R$ and $a>0$,

$$
\Psi(x,b,a)=x\bigl[\operatorname{arsinh}(x/a)-\operatorname{arsinh}(b/a)\bigr]-\sqrt{a^2+x^2}+\sqrt{a^2+b^2}.
$$

As $T\to\infty$, $j_T$ satisfies a large deviation principle on $\mathbb R^E$ at speed $T$ with rate function

$$
I(j)=\inf_{p\in\mathcal P(S)}I_{\mathrm{joint}}(p,j)\qquad(j\in\mathbb R^E).
$$

**Boundary convention and goodness.** For an edge $e=(y,z)$, put $u=p(y)r(y,z)$ and $v=p(z)r(z,y)$. When $u,v>0$, maximizing over $\theta$ in the expression below gives Eq. (10) with $b=u-v$ and $a=2\sqrt{uv}$:

$$
\sup_{\theta\in\mathbb R}\bigl\{\theta x-u(e^\theta-1)-v(e^{-\theta}-1)\bigr\}.
$$

When $a^p(e)=0$, use this same supremum, allowing $+\infty$, as the value of the summand at $x=j(e)$. This is an editorial boundary convention, not a prescription stated in Eq. (10).

Each summand is lower semicontinuous as a supremum of continuous functions and is nonnegative by taking $\theta=0$. If $M$ bounds the transition rates, then taking $\theta=L\operatorname{sgn}(x)$ for any $L>0$ bounds the summand below by $L|x|-2M(e^L-1)$. Thus the edge cost grows superlinearly in $|x|$ uniformly in $p$. The simplex $\mathcal P(S)$ is compact, and the conservative-current constraint is closed, so the joint rate function has compact sublevel sets and is good.

The infimum is the one defining [Current Rate](current-fluctuation-bound/current-rate.md) in its setting. Projection onto the current coordinate is continuous, so the contraction principle applied to the good joint rate function gives the rate function of the observed current.

## Depends on

- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Large deviation principle for a sequence of measures](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md)
- [Current Rate](current-fluctuation-bound/current-rate.md)

## Proof depends on

- [Joint large deviations of the empirical measure and current of a Markov chain](joint-large-deviations-of-empirical-measure-and-current.md): the joint large deviation principle to which contraction is applied

## Sources

- T. R. Gingrich, J. M. Horowitz, N. Perunov and J. L. England, Dissipation bounds all steady-state current fluctuations, Phys. Rev. Lett. 116 (2016), 120601. arXiv:1512.02212v3, Eq. (2) and the following discussion (p. 2), Eq. (9) (p. 3), Eq. (10) (p. 4), and the contraction preceding Eq. (11) (p. 4). <https://arxiv.org/abs/1512.02212v3>
