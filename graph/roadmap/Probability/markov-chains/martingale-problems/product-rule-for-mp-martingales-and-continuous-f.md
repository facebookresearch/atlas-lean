# Product rule for martingale-problem martingales and continuous finite-variation factors

Let $X$ solve the [martingale problem](martingale-problems-generic-definition.md) for $L$ with respect to $(\mathcal F_t)$, with càdlàg paths in $E$, let $f\in\mathcal D(L)$, and let $k$ be a bounded measurable function on $E$ (for instance bounded continuous). Put $V_t=\exp\bigl(-\int_0^tk(X_s)\,ds\bigr)$, a continuous adapted process of finite variation. Then

$$f(X_t)\,V_t-f(X_0)-\int_0^tV_s\,(Lf-kf)(X_s)\,ds$$

is an $(\mathcal F_t)$-martingale. The proof uses only the fixed-time martingale identities and Fubini, with no stochastic integral: for $s\le t$ and $B\in\mathcal F_s$,

$$\mathbb E\bigl[\mathbf 1_B\bigl(f(X_t)V_t-f(X_s)V_s\bigr)\bigr]=\mathbb E\Bigl[\mathbf 1_B\int_s^tV_r\,(Lf-kf)(X_r)\,dr\Bigr].$$

For $k=0$, $V\equiv1$ and the statement is the martingale property of $f(X_t)-f(X_0)-\int_0^tLf(X_s)\,ds$.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [Conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/README.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Proof

Fix a finite horizon $T$. Write $F_r=f(X_r)$, $G_r=Lf(X_r)$, and $H_r=k(X_r)V_r$. The adapted càdlàg process $X$ is jointly measurable, so the Borel test functions composed with $X$ are jointly measurable as well. The functions in the martingale problem are bounded, and $V_r\leq\exp(T\|k\|_\infty)$ for $0\leq r\leq T$. Thus the integrands below are bounded on finite time intervals. The process $V$ is absolutely continuous, with

$$V_t=V_s-\int_s^tH_r\,dr.$$

For $0\leq s\leq t\leq T$ and $B\in\mathcal F_s$, the product increment is

$$F_tV_t-F_sV_s=V_s(F_t-F_s)-\int_s^tH_rF_t\,dr.$$

Since $\mathbf1_B V_s$ is bounded and $\mathcal F_s$-measurable, the martingale identity replaces the first term in expectation against $\mathbf1_B$ by $\mathbb E[\mathbf1_B V_s\int_s^tG_u\,du]$. For the second term, $\mathbf1_BH_r$ is bounded and $\mathcal F_r$-measurable for $s\leq r\leq t$. Applying the same identity at $r$ gives

$$\mathbb E[\mathbf1_BH_rF_t]=\mathbb E\!\left[\mathbf1_BH_r\left(F_r+\int_r^tG_u\,du\right)\right].$$

Fubini on the triangle $s\leq r\leq u\leq t$ combines the two terms involving $G_u$: its coefficient is $V_s-\int_s^uH_r\,dr=V_u$. The other term is $-H_uF_u$, giving the displayed fixed-time identity. The compensated product is adapted and integrable, so this identity for every $B\in\mathcal F_s$ proves the martingale property. No right-continuity of the test process $f(X)$ is used.

### Constant discount

For a constant potential $k\equiv\lambda$, $V_t=e^{-\lambda t}$. The compensation is $\int_0^t e^{-\lambda r}(Lf-\lambda f)(X_r)\,dr$. This is the fixed-discount formula in Ethier and Kurtz, Chapter 4, Lemma 3.2, equation (3.5), with the initial value subtracted here. It is not a change of measure.

## Expansion

Keep the integrating factor identity separate from the fixed-time martingale argument when breaking down this proof. The constant-discount formula does not replace the argument for a state-dependent potential.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 2, Problem 22 (p. 92), for the fixed-time product calculation with measurable adapted processes and no right-continuity assumption on the martingale. Chapter 4, Lemma 3.2, equation (3.5) (pp. 174–175), states the constant-discount formula.
