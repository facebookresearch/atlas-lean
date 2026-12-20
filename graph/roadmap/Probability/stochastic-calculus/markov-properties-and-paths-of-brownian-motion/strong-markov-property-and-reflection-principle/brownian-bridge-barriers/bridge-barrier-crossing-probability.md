# Barrier crossing probability of a Brownian bridge

A Brownian bridge from $x$ to $y$ on $[0,T]$, with both endpoints below a level $b$, reaches $b$ with probability $\exp(-2(b-x)(b-y)/T)$.

## Statement

Fix a horizon $T>0$, a barrier level $b\in\mathbb{R}$ and endpoints $x,y\in\mathbb{R}$ with

$$
x<b, \qquad y<b.
$$

Let $W$ be a standard real Brownian motion whose paths are all continuous, and let $X_t = x + \tfrac{t}{T}(y-x) + W_t - \tfrac{t}{T}W_T$ for $0\le t\le T$, the explicit process $B^y$ of the page [Brownian bridge from x to y](brownian-bridge.md): the Brownian bridge from $x$ to $y$ on $[0,T]$ with unit variance rate built from $W$. Then

$$
P\Big(\max_{0\le t\le T} X_t \ge b\Big) = \exp\!\Big(-\frac{2(b-x)(b-y)}{T}\Big).
$$

The same value holds for the strict event $\{\max_{0\le t\le T} X_t > b\}$, and the survival probability is $P(\max_{0\le t\le T} X_t < b) = 1-\exp(-2(b-x)(b-y)/T)$.

**Variance rate.** If the bridge is built from $\sigma W$ with $\sigma>0$, the crossing probability is $\exp(-2(b-x)(b-y)/(\sigma^2 T))$. In other words, replace $T$ by $\sigma^2 T$.

**Boundary cases.** For $x,y\in\mathbb{R}$ with $x\ge b$ or $y\ge b$, the crossing probability equals $1$, and the formula equals $1$ when $x=b$ or $y=b$. For $x,y<b$ the probability lies strictly in $(0,1)$; it tends to $1$ as $T\to\infty$ and to $0$ as $T\downarrow 0$.

**Lower barrier.** For $a<x$ and $a<y$, $P(\min_{0\le t\le T} X_t \le a) = \exp(-2(x-a)(y-a)/T)$.

## Depends on

- [Brownian bridge from x to y](brownian-bridge.md)

## Proof depends on

- [Reflection principle](../reflection-principle.md)

## Sources

- M. Giles, [*Module 4: Monte Carlo path simulation*, slide 34, “Barrier crossing”](https://people.maths.ox.ac.uk/gilesm/mc/module_4/module_4_1.pdf#page=34), first display: with upper barrier $B$ and both endpoints below it, the exponent is $-2(B-S_n)(B-S_{n+1})/(b^2 h)$. His $b$ is volatility, $h$ the time increment.
- P. V. Shevchenko, [“Addressing the bias in Monte Carlo pricing of multi-asset options with multiple barriers through discrete sampling,” §2.3, equations (10)–(11)](https://arxiv.org/pdf/0904.1157#page=6), *Journal of Computational Finance* 6(3) (2003), 1–20. For one asset take log-price endpoints $x,y$ and log barrier $b$. Then the two logarithmic ratios in (11) are $b-x$ and $b-y$. On that interval pinning the endpoints removes the constant drift.
