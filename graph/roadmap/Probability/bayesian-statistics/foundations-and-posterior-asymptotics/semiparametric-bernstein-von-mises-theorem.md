# Semiparametric Bernstein-von Mises theorem

For a smooth real functional of an infinite-dimensional parameter, the marginal posterior is asymptotically normal, centred at an efficient estimator with the efficient variance, provided the prior introduces no bias in the least-favourable direction.

**Theorem (Castillo–Rousseau; first-order case).** Let $\{P_\eta^n:\eta\in S\}$ be a model, $\eta_0\in S$, $(H,\langle\cdot,\cdot\rangle_L)$ a Hilbert space containing $S-\eta_0$, and $\ell_n$ the log-likelihood. Assume the expansion

$$
\ell_n(\eta)-\ell_n(\eta_0)=-\frac n2\|\eta-\eta_0\|_L^2+\sqrt n\,W_n(\eta-\eta_0)+R_n(\eta,\eta_0),
$$

where $h\mapsto W_n(h)$ is almost surely linear and $W_n(h)\Rightarrow N(0,\|h\|_L^2)$ for every $h\in H$, and let $\psi$ be a real functional with $\psi(\eta)=\psi(\eta_0)+\langle\psi_0,\eta-\eta_0\rangle_L+r(\eta,\eta_0)$ for some $\psi_0\in H$. Let $A_n$ be measurable sets with $\Pi(A_n\mid Y^n)=1+o_P(1)$, set $\eta_t=\eta-t\psi_0/\sqrt n$, and assume that for every $t\in\mathbb{R}$, $\eta_t\in S$ for large $n$ and

$$
\sup_{\eta\in A_n}\bigl|t\sqrt n\,r(\eta,\eta_0)+R_n(\eta,\eta_0)-R_n(\eta_t,\eta_0)\bigr|=o_P(1),\qquad \frac{\int_{A_n}e^{\ell_n(\eta_t)-\ell_n(\eta_0)}d\Pi(\eta)}{\int_{A_n}e^{\ell_n(\eta)-\ell_n(\eta_0)}d\Pi(\eta)}\to1\ \text{in probability}.
$$

Then, with $\hat\psi_n=\psi(\eta_0)+W_n(\psi_0)/\sqrt n$, the posterior law of $\sqrt n(\psi(\eta)-\hat\psi_n)$ converges weakly in probability to $N(0,\|\psi_0\|_L^2)$.

In the regular i.i.d. tangent-space setting, with $\psi_0$ the efficient influence function and $W_n(\psi_0)$ its normalized empirical sum, $\|\psi_0\|_L^2$ is the efficient variance and $\hat\psi_n$ is an efficient estimator. The second condition (change of measure along the least-favourable direction) is the no-bias condition; the source gives Gaussian process, random histogram and density examples where it holds, and discusses priors for which it fails.

## Expansion

Compute the posterior Laplace transform $E[e^{t\sqrt n(\psi(\eta)-\hat\psi_n)}\mid Y^n,\eta\in A_n]$ by inserting the functional expansion and the LAN expansion. Show that the exponent equals $\ell_n(\eta_t)-\ell_n(\eta)+t^2\|\psi_0\|_L^2/2$ plus the uniformly negligible remainder, using linearity of $W_n$ and $\|\eta_t-\eta_0\|_L^2-\|\eta-\eta_0\|_L^2=-2t\langle\psi_0,\eta-\eta_0\rangle_L/\sqrt n+t^2\|\psi_0\|_L^2/n$. Apply the change-of-measure condition to obtain the Gaussian Laplace transform, and conclude weak convergence in probability from convergence of Laplace transforms on a neighbourhood of zero.

## Depends on

- [Bernstein-von Mises theorem for regular parametric models](bernstein-von-mises-theorem.md)

## Proof depends on

- [Bernstein-von Mises theorem for regular parametric models](bernstein-von-mises-theorem.md)

## Sources

- I. Castillo and J. Rousseau, *A Bernstein–von Mises theorem for smooth functionals in semiparametric models*, Annals of Statistics 43(6) (2015), 2353–2383, Theorem 2.1 (case A1) and Assumption A, <https://doi.org/10.1214/15-AOS1336>.
- P. J. Bickel and B. J. K. Kleijn, *The semiparametric Bernstein–von Mises theorem*, Annals of Statistics 40(1) (2012), 206–237, <https://doi.org/10.1214/11-AOS921>.
