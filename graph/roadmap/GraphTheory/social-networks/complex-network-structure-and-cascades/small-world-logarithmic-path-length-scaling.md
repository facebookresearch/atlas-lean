# Logarithmic distance scaling in small-world networks

Adding random long-range shortcuts to a one-dimensional ring reduces typical graph distances from linear order $\Theta(n)$ to logarithmic order $\Theta(\log n)$. The Bollobás–Chung cycle-plus-matching model exhibits logarithmic diameter scaling, and the Barbour–Reinert continuum shortcut model exhibits logarithmic typical-distance scaling.

## Statement

1. (**Bollobás–Chung theorem.**) Let $G_n$ be the graph obtained by taking the cycle $C_n$ on $n$ vertices ($n$ even) together with a uniformly random perfect matching of its $n$ vertices. Then the diameter $\operatorname{diam}(G_n)$ satisfies

    $$
    \operatorname{diam}(G_n) = \bigl(1 + o(1)\bigr)\log_2 n
    $$

    with probability tending to $1$ as $n \to \infty$. More precisely, there exists an absolute constant $c > 0$ such that with probability tending to $1$,

    $$
    \log_2 n - c < \operatorname{diam}(G_n) \le \log_2 n + \log_2\log_2 n + c.
    $$

2. (**Barbour–Reinert small-world typical distance.**) Consider a continuous circle of circumference $L > 0$ on which random chord shortcuts of length $0$ are placed between independent uniformly random pairs of points as a Poisson process of total mean $\frac{1}{2} \rho L$ (fixed density $\rho > 0$). Let $D_L$ be the shortest-path distance between two independent uniformly chosen points on the circle. Then as $\rho L \to \infty$,

    $$
    \rho\, D_L - \frac{1}{2} \log(\rho L) \xrightarrow{d} W,
    $$

    where $W$ is a finite real random variable (explicitly characterized via a pair of independent Yule branching processes), so $D_L = \frac{1}{2\rho} \log(\rho L) + O_p(1/\rho)$ instead of the linear $\Theta(L)$ scaling at $\rho = 0$.

## Proof idea

In both models, growing metric balls of radius $r$ simultaneously from two target vertices $u$ and $v$ encounters shortcuts at rate proportional to the ball's perimeter, generating a supercritical branching process of newly reached intervals whose total length grows exponentially like $e^{\alpha r}$ (for Bollobás–Chung, $2^r$ vertices). The two expanding balls first collide at radius $r \approx \frac{1}{2\alpha} \log n$, yielding total distance $\Theta(\log n)$, while counting-argument lower bounds show that bounded-degree graphs of maximum degree $3$ require diameter at least $(1 - o(1)) \log_2 n$.

## Depends on

- [Watts–Strogatz graph law](watts-strogatz-small-world-model.md)
- [Newman–Watts shortcut graph law](../../not-yet-classified/watts-strogatz-rewiring/newman-watts.md)

## Proof depends on

- [Watts–Strogatz graph law](watts-strogatz-small-world-model.md)
- [Newman–Watts shortcut graph law](../../not-yet-classified/watts-strogatz-rewiring/newman-watts.md)

## Sources

- B. Bollobás and F. R. K. Chung, ["The diameter of a cycle plus a random matching"](https://doi.org/10.1137/0401033), *SIAM Journal on Discrete Mathematics* 1 (1988), no. 3, 328–333, Theorem 1.
- A. D. Barbour and G. Reinert, ["Small worlds"](https://doi.org/10.1002/rsa.1018), *Random Structures & Algorithms* 19 (2001), no. 1, 54–74, Theorem 1.1 and Theorem 2.1.
