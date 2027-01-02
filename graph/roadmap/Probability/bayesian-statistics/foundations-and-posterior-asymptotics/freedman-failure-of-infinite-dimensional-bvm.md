# Freedman's failure of the Bernstein-von Mises theorem in infinite dimensions

In the Gaussian sequence model with a Gaussian prior, posterior and frequentist laws of the squared estimation error have different scales and oscillating relative centres, so credible balls fail to be confidence balls.

**Theorem (Freedman).** Observe $Y_i=\beta_i+n^{-1/2}\varepsilon_i$, $i\ge1$, with $\varepsilon_i$ i.i.d. $N(0,1)$, and give $\beta$ the prior with independent coordinates $\beta_i\sim N(0,\tau_i^2)$, where $\tau_i^2\,i^{\alpha}\to A$ as $i\to\infty$ for constants $0<A<\infty$ and $1<\alpha<\infty$. Let $\hat\beta=E[\beta\mid Y]$ and $T_n=\|\beta-\hat\beta\|_2^2$.

1. (Bayesian) Under the joint law, $T_n=C_n+D_n^{1/2}Z_n$ where $Z_n$ has mean $0$, variance $1$ and is asymptotically $N(0,1)$, independent of $Y$, with $C_n\sim Cn^{-1+1/\alpha}$, $D_n\sim Dn^{-2+1/\alpha}$, $C=A^{1/\alpha}\int_0^\infty\frac{du}{1+u^\alpha}$ and $D=2A^{1/\alpha}\int_0^\infty\frac{du}{(1+u^\alpha)^2}$.
2. (Frequentist) For fixed $\beta\in\ell_2$, $T_n=C_n+F_n^{1/2}U_n(\beta)+G_n(\beta)^{1/2}V_n(\beta,\varepsilon)$, where $V_n(\beta,\cdot)$ has mean $0$, variance $1$ and is asymptotically $N(0,1)$; for $\beta$ drawn from the prior, $U_n(\beta)$ has mean $0$, variance $1$ and is asymptotically $N(0,1)$, with $F_n\sim Fn^{-2+1/\alpha}$, $G_n(\beta)\sim Gn^{-2+1/\alpha}$ for prior-almost every $\beta$, $F=2A^{1/\alpha}\int_0^\infty\frac{u^{2\alpha}du}{(1+u^\alpha)^4}$, $G=2A^{1/\alpha}\int_0^\infty\frac{(2u^\alpha+1)du}{(1+u^\alpha)^4}$.
3. For prior-almost every $\beta$: $G<D$, so the frequentist variance of $T_n$ is asymptotically smaller than its posterior variance; and $\limsup_nU_n(\beta)=\infty$, $\liminf_nU_n(\beta)=-\infty$, so along subsequences the frequentist law of $T_n$ is centred to the right, and along others to the left, of its posterior law by arbitrarily large multiples of $n^{-1+1/(2\alpha)}$.

The truth-dependent term $F_n^{1/2}U_n(\beta)$ comes from the squared bias $\sum_i(1-w_{ni})^2\beta_i^2$ of the posterior mean, with $w_{ni}=n\tau_i^2/(1+n\tau_i^2)$; it fluctuates on the scale of interest, so the posterior and sampling laws of $T_n$ do not merge, in contrast with the parametric Bernstein–von Mises theorem.

## Expansion

Compute the posterior: given $Y$ the $\beta_i$ are independent $N(w_{ni}Y_i,w_{ni}/n)$, so $T_n$ given $Y$ is $\sum_iv_{ni}\xi_i^2$ with $v_{ni}=w_{ni}/n$ and i.i.d. standard normal $\xi_i$. Prove the asymptotics of $\sum_iv_{ni}$ and $\sum_iv_{ni}^2$ by comparison with integrals and the Lindeberg central limit theorem for weighted chi-squares. Under $P_\beta$, decompose $\beta_i-\hat\beta_i=(1-w_{ni})\beta_i-w_{ni}n^{-1/2}\varepsilon_i$, expand the square, and analyze the deterministic bias term under the prior through a Lindeberg argument and a law-of-the-iterated-logarithm-type oscillation, the cross and noise terms by the central limit theorem.

## Depends on

None.

## Proof depends on

- [Bernstein-von Mises theorem for regular parametric models](bernstein-von-mises-theorem.md)

## Sources

- D. Freedman, *Wald lecture: On the Bernstein–von Mises theorem with infinite-dimensional parameters*, Annals of Statistics 27(4) (1999), 1119–1141, Theorems 1–3 and Corollary 1, <https://doi.org/10.1214/aos/1017938917>.
