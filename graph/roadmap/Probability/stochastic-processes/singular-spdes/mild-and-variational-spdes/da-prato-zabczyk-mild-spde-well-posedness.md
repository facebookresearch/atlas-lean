# Da Prato–Zabczyk well-posedness for semilinear mild SPDEs

Under global Lipschitz and linear-growth conditions on the drift $F$ and noise operator $B$, the semilinear Hilbert-space SPDE $dX = (A X + F(X))\,dt + B(X)\,dW$ admits a unique global continuous mild solution for every $L^p$ initial datum.

Let $H$ and $U$ be separable Hilbert spaces, let $A$ generate a $C_0$-semigroup $(S(t))_{t \ge 0}$ on $H$, and let $(W_t)_{t \in [0, T]}$ be a $Q$-Wiener or cylindrical Wiener process with $U_0 = Q^{1/2}(U)$. Assume $F : H \to H$ and $B : H \to L_2(U_0, H)$ satisfy global Lipschitz and linear-growth bounds: there exists $L < \infty$ such that for all $x, y \in H$,

$$
\|F(x) - F(y)\|_H + \|B(x) - B(y)\|_{L_2(U_0, H)} \le L \|x - y\|_H, \qquad \|F(x)\|_H + \|B(x)\|_{L_2(U_0, H)} \le L(1 + \|x\|_H).
$$

**Theorem (Da Prato–Zabczyk mild well-posedness).** For every $p > 2$ (and also $p = 2$ when $(S(t))_{t \ge 0}$ is a contraction semigroup) and every $\mathcal{F}_0$-measurable initial condition $\xi \in L^p(\Omega; H)$, there exists a unique predictable process $X$ in $L^p(\Omega; C([0, T], H))$ solving the **mild integral equation** almost surely for all $t \in [0, T]$:

$$
X(t) = S(t)\xi + \int_0^t S(t - s) F(X(s))\, ds + \int_0^t S(t - s) B(X(s))\, dW_s.
$$

Moreover, $X$ depends continuously on $\xi$ in $L^p(\Omega; C([0, T], H))$ and satisfies $\mathbb{E}[\sup_{t \in [0, T]} \|X(t)\|_H^p] \le C(T, L, p)(1 + \mathbb{E}[\|\xi\|_H^p])$.

## Depends on

- [Stochastic convolution and Da Prato–Kwapień–Zabczyk factorization method](stochastic-convolution-and-factorization-method.md)
- [Hille–Yosida generation theorem](../../../markov-chains/markov-processes-from-transition-semigroups/hille-yosida-contraction-generation.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)

## Proof depends on

- [Stochastic convolution and Da Prato–Kwapień–Zabczyk factorization method](stochastic-convolution-and-factorization-method.md)
- [Hille–Yosida generation theorem](../../../markov-chains/markov-processes-from-transition-semigroups/hille-yosida-contraction-generation.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)

## Sources

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge University Press (2014), Chapter 7, Theorem 7.2 and Theorem 7.5, [Cambridge](https://doi.org/10.1017/CBO9781107295513).
- W. Liu and M. Röckner, *Stochastic Partial Differential Equations: An Introduction*, Springer (2015), Appendix F, [Springer](https://doi.org/10.1007/978-3-319-22354-4).
