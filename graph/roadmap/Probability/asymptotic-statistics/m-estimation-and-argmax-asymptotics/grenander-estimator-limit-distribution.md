# Limit distribution of the Grenander estimator

The maximum likelihood estimator of a nonincreasing density, the left derivative of the least concave majorant of the empirical distribution function, converges at rate $n^{1/3}$ to a scaled Chernoff distribution at every positive interior point where the density is positive and has a continuous, strictly negative derivative.

**Theorem (Prakasa Rao; Groeneboom).** Let $X_1, X_2, \dots$ be i.i.d. with a nonincreasing density $f$ on $[0, \infty)$ and distribution function $F$, and let $\hat f_n$ be the left derivative of the least concave majorant $\hat F_n$ of the empirical distribution function $\mathbb{F}_n$ (the Grenander estimator). Let $t_0 > 0$ with $f(t_0) > 0$, $f$ continuously differentiable on a neighbourhood of $t_0$ and $f'(t_0) < 0$. Then

$$
n^{1/3}\bigl(\hat f_n(t_0) - f(t_0)\bigr) \rightsquigarrow \bigl| 4 f(t_0) f'(t_0) \bigr|^{1/3}\, \mathbb{Z},
$$

where $\mathbb{Z} = \operatorname{argmax}_{t \in \mathbb{R}} \{ W(t) - t^2 \}$ for a standard two-sided Brownian motion $W$ with $W(0) = 0$ (Chernoff's distribution).

## Expansion

For $a > 0$ let $\hat s_n(a)$ be the largest maximizer of $s \mapsto \mathbb{F}_n(s) - a s$ over $s \ge 0$ (equivalently of $\hat F_n(s) - a s$). Because $\hat f_n$ is nonincreasing and left-continuous, the switching relation $\hat f_n(t) \ge a \iff t \le \hat s_n(a)$ holds exactly, also at knots. Taking $a = f(t_0) + x n^{-1/3}$, the event becomes a statement about the argmax of the localized process $s \mapsto n^{2/3}\bigl[\mathbb{F}_n(t_0 + s n^{-1/3}) - \mathbb{F}_n(t_0) - f(t_0) s n^{-1/3}\bigr] - x s$, which converges in $\ell^\infty([-K, K])$ to $\sqrt{f(t_0)}\, W(s) + \tfrac12 f'(t_0) s^2 - x s$; the rate theorem gives tightness of the localized maximizer, the argmax continuous mapping theorem gives the limit, and Brownian scaling turns it into Chernoff's variable with the stated constant.

## Depends on

- [Glivenko–Cantelli theorem](../../nonparametric-survival/glivenko-cantelli-theorem/glivenko-cantelli.md)

## Proof depends on

- [Glivenko–Cantelli theorem](../../nonparametric-survival/glivenko-cantelli-theorem/glivenko-cantelli.md)
- [Argmax continuous mapping theorem](argmax-continuous-mapping-theorem.md)
- [Rate-of-convergence theorem for M-estimators](rate-of-convergence-theorem-for-m-estimators.md)

## Sources

- P. Groeneboom and G. Jongbloed, "Nonparametric Estimation under Shape Constraints", *Cambridge University Press*, 2014, Chapter 3, <https://doi.org/10.1017/CBO9781139020893>.
