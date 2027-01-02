# Discretization-invariant Bayesian inversion with Besov priors

For linear inverse problems with Gaussian white noise and Besov priors, conditional-mean reconstructors of fully discretized models converge to the continuum reconstructor as the discretizations of the unknown and of the data are refined jointly or one after the other; refining only one of them does not reach the continuum in general.

**Theorem (Lassas–Saksman–Siltanen).** Let $S$ be a separable Hilbert space and $E$ a centred Gaussian random variable in $S$ with injective trace-class covariance $C_E$ and dense essential range; set $Z=C_E^{1/2}S$ (with $\langle z,z'\rangle_Z=\langle C_E^{-1/2}z,C_E^{-1/2}z'\rangle_S$) and $S^1=C_ES$ with the norm $\|C_Ez\|_{S^1}=\|z\|_S$. Let $1<p<\infty$, $s\in\mathbb{R}$, $t<s-d/p$, $Y=B^t_{pp}(\mathbb{T}^d)$, and let $U=\sum_{\ell\ge1}\ell^{-(s/d+1/2-1/p)}X_\ell\psi_\ell$ with i.i.d. $X_\ell$ of density $c_pe^{-|x|^p}$ and an orthonormal wavelet basis $(\psi_\ell)$ regular enough to characterize $B^s_{pp}(\mathbb{T}^d)$ and $Y$ by its coefficients (the $B^s_{pp}$ prior), independent of $E$. Give $Y$ the coefficient norm $\|u\|_Y^p=\sum_{\ell\ge1}\ell^{pt/d+p/2-1}|u_\ell|^p$ for $u=\sum_\ell u_\ell\psi_\ell$. Let $A:Y\to S^1$ be bounded linear, $M=AU+E$, and for $m\in S$ and continuous $g:Y\to\mathbb{R}$ with $|g(u)|\le a\,e^{a\|u\|_Y}$ define the reconstructor

$$
R_M(g(U)\mid m)=\frac{E\bigl[g(U)\exp\bigl(-\tfrac12\|AU\|_Z^2+\langle C_E^{-1}AU,m\rangle_S\bigr)\bigr]}{E\bigl[\exp\bigl(-\tfrac12\|AU\|_Z^2+\langle C_E^{-1}AU,m\rangle_S\bigr)\bigr]} .
$$

Let $T_n$ be the truncation of the wavelet expansion to its first $n$ terms, $U_n=T_nU$, and let $P_k:S\to S$ be finite-rank projections with range in $S^1$, symmetric in $Z$, with $P_kz\to z$ in $S$ for every $z\in S$, $P_kz\to z$ in $S^1$ for every $z\in\operatorname{Ran}A$, and $\sup_k\|P_k\|_{\mathcal{L}(S^1)}<\infty$. For a realization $m=Au+\epsilon$ and $m_k=P_kAu+P_k\epsilon$, the reconstructors $R_{M_{kn}}(g(U_n)\mid m_k)$ of the discrete models $M_{kn}=P_kAT_nU+P_kE$ satisfy

$$
\lim_{n,k\to\infty}R_{M_{kn}}(g(U_n)\mid m_k)=R_M(g(U)\mid m),
$$

the limit being joint, and the limits in $n$ for fixed $k$ and in $k$ for fixed $n$ also exist.

The reconstructor is a version of the conditional expectation $E[g(U)\mid M=m]$ defined for every $m\in S$, which is what allows data from the practical model to be inserted. The hypothesis $p>1$ gives finite exponential moments of $\|U\|_Y$ of every order; the case $p=1$ needs separate quantitative estimates and is not covered by this statement.

## Expansion

Show that $U$ is well defined in $B^t_{pp}$ with $E\exp(\tfrac12\|U\|_{B^t_{pp}}^p)<\infty$ when $t<s-d/p$, hence $E\exp(\lambda\|U\|_Y)<\infty$ for all $\lambda>0$ when $p>1$, and that $\|T_n\|\le1$ with $T_ny\to y$. Derive the reconstructor formula from the Cameron–Martin formula for the shifted noise law, first for the model $\Theta_{kn}=P_kAT_nU+E$ with continuum noise, and prove convergence of the reconstructors by dominated convergence, using the majorant $\exp(c\|U\|_Y)$ that follows from the uniform operator bounds. Show that, for data in the range of $P_k$, the reconstructors of $\Theta_{kn}$ and $M_{kn}$ coincide because $P_kE$ is white in the $Z$ inner product on $\operatorname{Ran}P_k$, and use $m_k\to m$ in $S$.

## Depends on

- [Posterior measure of a potential](../posterior.md)

## Proof depends on

- [Posterior measure of a potential](../posterior.md)

## Sources

- M. Lassas, E. Saksman and S. Siltanen, *Discretization-invariant Bayesian inversion and Besov space priors*, Inverse Problems and Imaging 3(1) (2009), 87–122, Definition 9, Lemma 10, Proposition 11, Theorems 4, 5 and 7, <https://doi.org/10.3934/ipi.2009.3.87>.
