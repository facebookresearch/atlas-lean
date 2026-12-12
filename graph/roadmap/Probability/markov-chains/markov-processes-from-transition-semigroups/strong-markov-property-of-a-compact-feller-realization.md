# Strong Markov property of a compact Feller realization

Let $X$ be the coordinate process under the càdlàg realization with a fixed Borel starting law $\nu$ for a Feller semigroup $(T_t)_{t\geq 0}$ on a compact metric space $E$, with transition kernels $(K_t)$. Let $(\mathcal F_t)$ be the natural filtration of $X$, and write $\mathcal F_{t+}=\bigcap_{u>t}\mathcal F_u$. Then $X$ is strong Markov for the right-continuous filtration $(\mathcal F_{t+})$. For each almost surely finite stopping time $\tau$ of that filtration, $t\geq0$ and bounded Borel $f:E\to\mathbb R$,

$$\mathbb E[f(X_{\tau+t})\mid \mathcal F^+_\tau]=\int f(y)\,K_t(X_\tau,dy)\qquad\text{almost surely},$$

where $\mathcal F^+_\tau$ is the stopping-time sigma-algebra of $(\mathcal F_{t+})$.

## Depends on

- [Càdlàg realization by right limits of a compact Feller process](right-limit-realization-of-a-feller-process.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Markov kernels are determined by integrals of continuous functions](kernel-ext-of-forall-integral-continuous.md)

## Proof

For a continuous $f$, write the kernel integral as $T_tf$. First extend the deterministic-time Markov identity from $\mathcal F_s$ to $\mathcal F_{s+}$. For $t>0$, choose $s_n\downarrow s$ with $s_n<s+t$. For any $A\in\mathcal F_{s+}$, use the deterministic-time identity at $s_n$ to test $f(X_{s+t})$ against $\mathbf 1_A$. Its conditional expectation at $s_n$ is $T_{s+t-s_n}f(X_{s_n})$. The operator term tends uniformly to $T_tf$ by strong continuity and the contraction semigroup law. Right continuity of $X$ and continuity of $T_tf$ give almost sure convergence of the evaluations to $T_tf(X_s)$. Bounded convergence proves the identity on $\mathcal F_{s+}$. The $t=0$ identity is measurability.

For a stopping time $\tau$ taking countably many values, decompose a test event $A\in\mathcal F^+_\tau$ over the values $s$ of $\tau$. Each $A\cap\{\tau=s\}$ is in $\mathcal F_{s+}$, so the deterministic-time identity applies on that piece. Sum the identities; boundedness ensures absolute convergence.

For an arbitrary almost surely finite $\tau$, let $\tau_n=2^{-n}\lceil2^n\tau\rceil$ when $\tau$ is finite, and let $\tau_n=\infty$ otherwise. For $s\geq0$,

$$\{\tau_n\leq s\}=\{\tau\leq 2^{-n}\lfloor2^n s\rfloor\}\in\mathcal F_{s+},$$

so each $\tau_n$ is a stopping time. The dyadic grids are nested, and $0\leq\tau_n-\tau<2^{-n}$ where $\tau$ is finite, so $\tau_n\downarrow\tau$ there. For $A\in\mathcal F^+_\tau$, the intersection $A\cap\{\tau_n\leq s\}$ is the intersection of $A\cap\{\tau\leq s\}$ with $\{\tau_n\leq s\}$; both belong to $\mathcal F_{s+}$. Hence $\mathcal F^+_\tau\subseteq\mathcal F^+_{\tau_n}$. For each $s$, adaptedness makes $X_{\tau_n\wedge s}$ measurable with respect to $\mathcal F_{s+}$ by splitting over the grid points up to $s$ and the remaining event $\{\tau_n>s\}$. Right continuity gives the same measurability for its limit $X_{\tau\wedge s}$. On $\{\tau\leq s\}$ this limit is $X_\tau$, so $X_\tau$ is $\mathcal F^+_\tau$-measurable, with any fixed state used on $\{\tau=\infty\}$.

Right continuity gives convergence at $\tau_n$ and $\tau_n+t$. Since $f$ and $T_tf$ are continuous and bounded, pass to the limit in the two expectations against $\mathbf 1_A$ for $A\in\mathcal F^+_\tau$. This yields equality on continuous tests for the finite measures $B\mapsto\mathbb E[\mathbf1_A\mathbf1_{\{X_{\tau+t}\in B\}}]$ and $B\mapsto\mathbb E[\mathbf1_A K_t(X_\tau,B)]$. Both have mass $\mathbb P(A)$. If it is positive, divide by this mass and apply determination by continuous tests to the two resulting probability measures, viewed as constant Markov kernels. If the mass is zero, both measures vanish. Thus the measures agree and the conditional identity holds for every bounded Borel test.

For $0\leq t_1\leq\cdots\leq t_k$, apply the conditional identity at $\tau+t_{k-1},\ldots,\tau+t_1,\tau$ to a product $\prod_i f_i(X_{\tau+t_i})$ of bounded Borel tests. The resulting conditional expectation is obtained by starting with $f_k$ and successively taking the transition-kernel integral across each time gap, multiplying by the test at the earlier time, and finally integrating across $t_1$ from $X_\tau$. Products of indicators determine the conditional finite-dimensional laws.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), [Chapter 4, Theorem 2.7](https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658) (the strong Markov conclusion for the right-continuous version of the natural filtration).
