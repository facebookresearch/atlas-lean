# Conditional law of a solution prefix given the Brownian past

**Lemma (Yamada and Watanabe, Lemma 1, pp. 159–160).** Let $(X,B)$ be a real-valued weak solution of the Itô equation $dX_s=b(X_s)\,ds+\sigma(X_s)\,dB_s$ with Borel coefficients $b,\sigma:\mathbb R\to\mathbb R$ and deterministic initial value $X_0=x\in\mathbb R$. Let $W=C([0,\infty),\mathbb R)$ with the Borel sigma-field for uniform convergence on compact intervals, and let $R$ be the law of $B$ on $W$. For $t\ge 0$, write $\mathcal W_t=\sigma(w\mapsto w(s):0\le s\le t)$. Let $Q(w,\cdot)$ be a regular conditional law of $X$ given the full Brownian path $B=w$, and let $Q_t(w,\cdot)$ be a regular conditional law of $X$ given $B|_{[0,t]}=w|_{[0,t]}$, viewed as a kernel on $W$. Then for every $A\in\mathcal W_t$,

$$
Q(w,A)=Q_t(w,A)\qquad\text{for }R\text{-almost every }w.
$$

In particular, $w\mapsto Q(w,A)$ has a $\mathcal W_t$-measurable version.

**Proof.** As in Lemma 1, test the two kernels against a bounded Borel function $g$ of the Brownian path. The Brownian martingale representation writes $g(B)=c+M_\infty$, where $c$ is constant and $M$ is the square-integrable stochastic integral of an integrand adapted to the Brownian past. Split this representation at $t$. Since $X$ is adapted, the indicator of $\{X\in A\}$ is measurable at time $t$ in the solution filtration. The tail $M_\infty-M_t$ has conditional mean zero in that filtration, so it does not contribute to the expectation against the indicator. The other term, $c+M_t$, depends only on the Brownian past up to a null set. Conditioning on that past therefore replaces the indicator by $Q_t(B,A)$ in the remaining expectation. The tail also has zero expectation against $Q_t(B,A)$, so the resulting expectation is the expectation of $g(B)Q_t(B,A)$. By the defining identity for $Q$, the original expectation is that of $g(B)Q(B,A)$. Equality for every bounded Borel test function gives the asserted almost-sure identity.

## Depends on

- [Regular conditional distributions](../../foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Sources

- T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential equations*, J. Math. Kyoto Univ. 11 (1971), 155–167, Definition 1 and Remark 1 (pp. 156–157) and Lemma 1 in the proof of Proposition 1 (pp. 159–160).
