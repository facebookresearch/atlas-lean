# Gordin's martingale approximation central limit theorem

Gordin's theorem: a stationary ergodic square-integrable sequence that is a martingale difference sequence plus a coboundary, for instance when the conditional expectations E[X_n | F_0] are summable in L2, satisfies the central limit theorem.

**Theorem (Gordin).** Let $(\Omega,\mathcal F,P)$ carry an invertible measure-preserving ergodic map $T$ and a sub-$\sigma$-field $\mathcal F_0$ with $\mathcal F_0\subset T^{-1}\mathcal F_0$; set $\mathcal F_k=T^{-k}\mathcal F_0$. Let $X_0\in L^2$ be $\mathcal F_0$-measurable with $EX_0=0$, $X_k=X_0\circ T^k$ and $S_n=X_0+\dots+X_{n-1}$. If

$$
\sum_{n\ge0}\big\|E[X_n\mid\mathcal F_0]\big\|_{2}<\infty,
$$

then $X_0=D_0+Z_0-Z_0\circ T$, where $D_0\in L^2$ is $\mathcal F_0$-measurable with $E[D_0\mid\mathcal F_{-1}]=0$ (so $(D_0\circ T^k)_k$ is a stationary martingale difference sequence for $(\mathcal F_k)$) and $Z_0\in L^2$. The limit $\sigma^2=\lim_nES_n^2/n=ED_0^2$ exists, and $S_n/\sqrt n$ converges in distribution to $N(0,\sigma^2)$, read as the point mass at $0$ when $\sigma^2=0$. More generally, the conclusion holds whenever $X_0=D_0+Z_0-Z_0\circ T$ with $D_0$ an $\mathcal F_0$-measurable square-integrable martingale difference as above and $Z_0\in L^2$.

## Expansion

The series $\sum_{n\ge0}E[X_n\mid\mathcal F_0]$ converges in $L^2$ and yields $Z_0\in L^2$ and a martingale difference $D_0$ with $X_0=D_0+Z_0-Z_0\circ T$; then $S_n$ equals a martingale with stationary ergodic differences plus a telescoping term bounded in $L^2$. The martingale central limit theorem (Billingsley-Ibragimov) for stationary ergodic martingale differences gives the limit, and the coboundary contributes $O(1)$ in $L^2$. Pages needed: the coboundary decomposition and the stationary ergodic martingale CLT.

## Depends on

- [McLeish's martingale central limit theorem](../../central-limit-theorems/mcleish-s-martingale-central-limit-theorem/tendsto-in-distribution-martingale-mc-le.md)

## Proof depends on

- [McLeish's martingale central limit theorem](../../central-limit-theorems/mcleish-s-martingale-central-limit-theorem/tendsto-in-distribution-martingale-mc-le.md)
- [Martingale CLT under the conditional-variance normalization](../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)

## Sources

- P. Hall and C. C. Heyde, Martingale Limit Theory and Its Application, Academic Press (1980), Chapter 5 (Limit Theory for Stationary Processes via Corresponding Results for Approximating Martingales), <https://doi.org/10.1016/B978-0-12-319350-6.50011-6>
- F. Merlevède, M. Peligrad and S. Utev, Recent advances in invariance principles for stationary sequences, Probability Surveys 3 (2006), 1-36, Sections 2-4, <https://doi.org/10.1214/154957806100000202>
