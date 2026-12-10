# Invariant law and bias of Euler for OU

The Euler–Maruyama scheme for a scalar Ornstein–Uhlenbeck process is a Gaussian AR(1) recursion. When $0<\theta h<2$ it has a unique invariant law, which is centred Gaussian. Its variance overshoots the exact OU invariant variance by the relative amount $\theta h/(2-\theta h)$.

## Setting

Fix parameters $\theta>0$, $\sigma>0$ and a step size $h>0$. The scalar OU equation is

$$
dX_t=-\theta X_t\,dt+\sigma\,dW_t ,
$$

where $W$ is a standard one-dimensional Brownian motion. From a deterministic start $X_0=x_0\in\mathbb{R}$, the exact process at time $t\ge 0$ has law $\mathcal{N}\!\left(x_0e^{-\theta t},\ \tfrac{\sigma^2}{2\theta}(1-e^{-2\theta t})\right)$. Its invariant law is $\mathcal{N}(0,\sigma^2/(2\theta))$.

The Euler–Maruyama chain with step $h$ is

$$
Y_{n+1}=a\,Y_n+\sigma\sqrt{h}\,\xi_{n+1},\qquad a:=1-\theta h,\qquad n\ge 0,
$$

where $(\xi_n)_{n\ge 1}$ are i.i.d. $\mathcal{N}(0,1)$ and are independent of $Y_0$. A probability measure $\mu$ on $\mathbb{R}$ is *invariant* for the chain if $Y_0\sim\mu$ implies $Y_1\sim\mu$.

## Theorem

Let $\theta>0$, $\sigma>0$, $h>0$ and $a=1-\theta h$.

1. **Stable range.** Suppose $0<\theta h<2$, which is equivalent to $|a|<1$. Then the Euler chain has exactly one invariant probability measure, namely

$$
\mu_h=\mathcal{N}\!\left(0,\ v_h\right),\qquad v_h:=\frac{\sigma^2}{\theta\,(2-\theta h)} .
$$

   The denominator $\theta(2-\theta h)$ is strictly positive on this range. Compared with the exact invariant variance $v_\infty:=\sigma^2/(2\theta)$, the variance bias is

$$
\frac{v_h-v_\infty}{v_\infty}=\frac{\theta h}{2-\theta h}>0 ,
$$

   so $v_h=v_\infty\bigl(1+\tfrac{\theta h}{2}+O(h^2)\bigr)$ as $h\downarrow 0$. The invariant mean is $0$, which equals the exact invariant mean.

2. **Outside the stable range.** Suppose $\theta h\ge 2$, which is equivalent to $a\le -1$. For every deterministic start $Y_0=x_0\in\mathbb{R}$,

$$
\operatorname{Var}(Y_n)=\sigma^2h\sum_{k=0}^{n-1}a^{2k}\ \ge\ n\,\sigma^2h\ \longrightarrow\ \infty\qquad(n\to\infty).
$$

   This part only asserts divergence of the variance from deterministic starts. It makes no claim about whether an invariant probability measure exists for $\theta h\ge 2$.

The theorem concerns this linear scalar scheme only. It does not assert geometric ergodicity of Euler schemes for general SDEs. In particular, no convergence rate in total variation or any other metric is claimed here.

## Proof sketch

*Transient moments.* Unrolling the recursion from $Y_0=x_0$ gives

$$
Y_n=a^nx_0+\sigma\sqrt{h}\sum_{j=1}^{n}a^{\,n-j}\xi_j ,
$$

so $Y_n\sim\mathcal{N}\bigl(a^nx_0,\ \sigma^2h\sum_{k=0}^{n-1}a^{2k}\bigr)$. These are the finite-step mean and variance formulas.

*Part 2.* If $a\le -1$ then $a^{2k}\ge 1$ for every $k\ge 0$, which gives the lower bound $n\sigma^2h$. This bound diverges because $\sigma^2h>0$.

*Existence in part 1.* Let $Y_0\sim\mathcal{N}(0,v)$ be independent of $\xi_1$. Then $Y_1\sim\mathcal{N}(0,a^2v+\sigma^2h)$. The fixed-point equation $v=a^2v+\sigma^2h$ has the unique solution $v=\sigma^2h/(1-a^2)$ because $1-a^2>0$. Since $1-a^2=\theta h(2-\theta h)$, this solution is $v_h$.

*Uniqueness in part 1.* Let $\mu$ be any invariant probability measure and let $\varphi$ be its characteristic function. Invariance and independence give

$$
\varphi(u)=\varphi(au)\,e^{-\sigma^2hu^2/2},\qquad u\in\mathbb{R}.
$$

Iterating this identity $n$ times gives

$$
\varphi(u)=\varphi(a^nu)\exp\!\Bigl(-\tfrac{\sigma^2hu^2}{2}\sum_{k=0}^{n-1}a^{2k}\Bigr).
$$

Since $|a|<1$, we have $a^nu\to 0$. Because $\varphi$ is continuous with $\varphi(0)=1$, letting $n\to\infty$ yields $\varphi(u)=e^{-v_hu^2/2}$. Hence $\mu=\mu_h$. This argument also covers $a=0$, where $\theta h=1$ and $\varphi(u)=e^{-\sigma^2hu^2/2}$ follows immediately. It covers $a<0$ as well.

*Bias.* Divide $v_h$ by $v_\infty$ to get $v_h/v_\infty=2/(2-\theta h)$. Subtracting $1$ gives $\theta h/(2-\theta h)$. Expanding $(1-\theta h/2)^{-1}$ gives the first-order term $\theta h/2$.

## Remarks

- Convergence of the law of $Y_n$ to $\mu_h$ from a deterministic start follows from the transient formulas, because $a^nx_0\to 0$ and $\sum_{k<n}a^{2k}\to 1/(1-a^2)$. This page states only that consequence and claims no rate beyond it.

## Depends on

- [Euler–Maruyama scheme for OU](euler-maruyama-scheme-for-ou.md)
- [Stationary Ornstein–Uhlenbeck process](../../ornstein-uhlenbeck-process/is-stationary-ornstein-uhlenbeck.md)

## Proof depends on

- [Euler–Maruyama scheme for OU](euler-maruyama-scheme-for-ou.md)
- [Stationary Ornstein–Uhlenbeck process](../../ornstein-uhlenbeck-process/is-stationary-ornstein-uhlenbeck.md)
- [Finite-step Euler moments](euler-ou-transient-mean-and-variance.md)
- [Characteristic function of an independent sum](../../../characteristic-functions/independence-and-characteristic-functions/characteristic-function-independent-sum.md)

## Sources

- T. J. Sargent and J. Stachurski, [“AR(1) Processes,” §§39.3–39.3.1, equations (39.4)–(39.5) and “Stationary distributions”](https://intro.quantecon.org/ar1_processes.html#stationarity-and-asymptotic-stability). For $|a|<1$ the stationary law is Gaussian with variance $c^2/(1-a^2)$; §39.3.1 explicitly states that no other distribution on the real line is invariant. Their [equations (39.2)–(39.3)](https://intro.quantecon.org/ar1_processes.html#moving-average-representation) also hold without $|a|<1$. With $a=1-\theta h$ and $c^2=\sigma^2h$, the finite-sum variance has $n$ terms each at least $c^2$ when $\theta h\ge2$.
- S. Särkkä and A. Solin, [*Applied Stochastic Differential Equations*, example 6.8, printed p. 91, equations (6.73)–(6.75)](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=99), Cambridge University Press, 2019. The continuous stationary variance is $q/(2\lambda)$, here $\sigma^2/(2\theta)$. Substitution in the two sourced variance formulas gives the relative bias on this page.
