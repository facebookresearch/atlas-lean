# Invariant law and bias of Euler for OU

Fix parameters $\theta>0$, $\sigma>0$ and a step size $h>0$, and put $a=1-\theta h$. The [Euler–Maruyama scheme](euler-maruyama-scheme-for-ou.md) for the centred scalar Ornstein–Uhlenbeck equation $dX_t=-\theta X_t\,dt+\sigma\,dW_t$ is the recursion

$$
Y_{n+1}=a\,Y_n+\sigma\sqrt{h}\,\xi_{n+1},
$$

with $\xi_{n+1}\sim\mathcal{N}(0,1)$ independent of $Y_n$. Its one-step law sends a probability measure $\mu$ on $\mathbb{R}$ to the law of $aY+\sigma\sqrt h\,\xi$ for independent $Y\sim\mu$ and $\xi\sim\mathcal N(0,1)$: the image of $\mu$ under $y\mapsto ay$ convolved with $\mathcal{N}(0,\sigma^2h)$. A probability measure $\mu$ is *invariant* when its one-step law is $\mu$.

**Theorem.** The range $0<\theta h<2$ is equivalent to $|a|<1$. In this range $\theta(2-\theta h)>0$, and the unique invariant probability measure of the scheme is

$$
\mu_h=\mathcal{N}\!\left(0,\ v_h\right),\qquad v_h:=\frac{\sigma^2}{\theta\,(2-\theta h)}.
$$

Its mean is $0$, its variance is $v_h$, and its relative variance bias against the exact stationary OU variance $v_\infty:=\sigma^2/(2\theta)$ is

$$
\frac{v_h-v_\infty}{v_\infty}=\frac{\theta h}{2-\theta h}>0 .
$$

## Sources

- T. J. Sargent and J. Stachurski, [“AR(1) Processes,” §§39.3–39.3.1, equations (39.4)–(39.5) and “Stationary distributions”](https://intro.quantecon.org/ar1_processes.html#stationarity-and-asymptotic-stability). For $|a|<1$ the stationary law is Gaussian with variance $c^2/(1-a^2)$; §39.3.1 explicitly states that no other distribution on the real line is invariant. Here $a=1-\theta h$ and $c^2=\sigma^2h$.
- S. Särkkä and A. Solin, [*Applied Stochastic Differential Equations*, example 6.8, printed p. 91, equations (6.73)–(6.75)](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=99), Cambridge University Press, 2019. The continuous stationary variance is $q/(2\lambda)$, here $\sigma^2/(2\theta)$. The relative bias is derived here.
