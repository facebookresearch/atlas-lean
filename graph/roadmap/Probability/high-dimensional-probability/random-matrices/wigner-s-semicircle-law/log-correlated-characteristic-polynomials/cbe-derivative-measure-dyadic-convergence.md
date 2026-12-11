# Dyadic convergence of the circular beta-ensemble derivative measure

Fix $\beta>0$ and $\sigma\in\{1,i,-i\}$. On one probability space take the independent rotationally invariant Verblunsky coefficients $\gamma_r$ of the infinite OPUC recursion, with $|\gamma_r|^2\sim\operatorname{Beta}(1,\beta(r+1)/2)$, and use their Prüfer phases $\Psi_r$. Set $\varphi_0=0$ and

$$
\varphi_{r+1}(\theta)=\varphi_r(\theta)+2\operatorname{Re}\!\left[\sigma\log(1-\gamma_r e^{i\Psi_r(\theta)})\right].
$$

For $k\ge1$ define the random measure $\mathcal D_k(\theta)\,d\theta$ on the circle and its mass $\mathcal B_k$ by

$$
\mathcal D_k(\theta)=\frac{1}{2\pi}\exp\!\left(\sqrt{\frac\beta2}\,\varphi_k(\theta)-\log k\right)
\left(\sqrt2\log k-\sqrt{\frac\beta4}\,\varphi_k(\theta)\right)_+,
\qquad \mathcal B_k=\int_0^{2\pi}\mathcal D_k(\theta)\,d\theta,
$$

where $a_+=\max(a,0)$. There is an almost surely finite, nonatomic random measure $\mathcal D_\infty$ such that $\mathcal D_{2^j}(\theta)\,d\theta$ converges to $\mathcal D_\infty$ almost surely in the weak-* topology of finite measures (testing against continuous functions on the circle), and $\mathcal B_{2^j}$ converges almost surely to the finite total mass $\mathcal B_\infty=\mathcal D_\infty(S^1)$.

## Depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)
- [Atomless measure](../../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)

## Proof depends on

The proof prerequisites from §9 are identified below.

## Expansion

State separately the two log-normalizer asymptotics (Lemma 9.2, p. 90), the dyadic upper-envelope estimate (Lemma 9.3, p. 91), the vanishing critical exponential mass and entropic-window bound (Lemma 9.4, pp. 91–92), and convergence of the differentiated martingale against test functions (Lemma 9.5, pp. 92–94). Link the transfer of the limit in (9.6) and the nonatomicity estimates (9.7)–(9.8), p. 94. The positive-part masses $\mathcal B_{2^j}$ are not themselves claimed to be a martingale.

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm C\beta\mathrm E$ ensemble*, Forum Math. Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129). Equations (1.5)–(1.6), p. 3, give the infinite coefficient and phase conventions, (1.10)–(1.11), p. 4, give the field and measure, and Theorem 1.6, p. 5, gives the dyadic limits and nonatomicity. The argument is §9, pp. 89–94, especially equation (9.6) and the nonatomicity estimates (9.7)–(9.8). Positivity of the limiting mass is separately recorded in Remark 1.7, p. 5, using Theorems 1.3, 1.4 and 1.6.
