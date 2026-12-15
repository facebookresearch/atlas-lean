# The Markov identity at a countably valued stopping time

Let $X$ be a progressively measurable process on a filtered probability space $(\Omega,\mathcal A,\mathbb P,(\mathcal G_s)_{s\ge0})$, with values in a metric space $E$ with its Borel σ-algebra. Let $(K_t)_{t\ge0}$ be a time-homogeneous transition function: for every $t\ge0$ and $x\in E$, $K_t(x,\cdot)$ is a probability measure and $K_0(x,\cdot)=\delta_x$. For each Borel set $B\subseteq E$, the map $(t,x)\mapsto K_t(x,B)$ is jointly Borel measurable, and for all $s,t\ge0$ and all $x\in E$ the Chapman–Kolmogorov equation holds:

$$
K_{s+t}(x,B)=\int_E K_t(y,B)\,K_s(x,dy).
$$

Suppose $X$ is Markov for $\mathcal G$ with this transition function. That is, for every $s,t\ge0$ and bounded Borel $f:E\to\mathbb R$, the conditional expectation of $f(X_{s+t})$ given $\mathcal G_s$ is $K_tf(X_s)$ almost surely, where $K_tf(x)=\int_E f(y)\,K_t(x,dy)$.

Let $\sigma$ be a $[0,\infty]$-valued stopping time whose finite values lie in a countable set and for which $\mathbb P(\sigma<\infty)=1$. Write $\mathcal G_\sigma$ for the events $A\in\mathcal A$ with $A\cap\{\sigma\le s\}\in\mathcal G_s$ for all $s\ge0$. Then for every $t\ge0$ and bounded Borel $f$,

$$
\mathbb E[f(X_{\sigma+t})\mid\mathcal G_\sigma]=K_tf(X_\sigma)\qquad\text{almost surely}.
$$

Use a fixed state for $X_\infty$ on the null event $\{\sigma=\infty\}$.

## Depends on

- [Filtrations, progressive processes, and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Uniqueness of the conditional expectation from its integrals](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Proof

For $A\in\mathcal G_\sigma$ and each finite value $r$, the event $A_r=A\cap\{\sigma=r\}$ belongs to $\mathcal G_r$: subtract $A\cap\{\sigma<r\}$ from $A\cap\{\sigma\le r\}$, expressing the former by a union over rational times below $r$. On $A_r$ use the deterministic-time identity at $r$. Summing over $r$ gives equality of the integrals over $A$; the omitted infinite-time event is null, and the sums converge absolutely by boundedness. The same partition shows $X_\sigma$ is $\mathcal G_\sigma$-measurable: on $\{\sigma\le s\}$ test its inverse images on the pieces $\{\sigma=r\}$ for $r\le s$. Hence $K_tf(X_\sigma)$ is a version of the conditional expectation.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986), Ch. 4, equations (1.3)–(1.6) (time-homogeneous transition function), Proposition 1.3 and its proof (discrete stopping times), and equations (1.16)–(1.17).
