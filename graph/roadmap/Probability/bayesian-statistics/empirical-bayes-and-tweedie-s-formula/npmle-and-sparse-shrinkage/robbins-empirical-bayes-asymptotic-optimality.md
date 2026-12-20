# Robbins' theorem: asymptotic optimality of nonparametric empirical Bayes

In the Poisson compound problem, replacing the unknown marginal frequencies in Robbins' formula by empirical frequencies gives a rule converging at every count to the oracle Bayes rule, and when the mixing distribution has known bounded support its truncated version attains the oracle Bayes risk asymptotically.

**Theorem (Robbins).** Let $G$ be a probability measure on $(0,\infty)$ with $\int\theta\,G(d\theta)<\infty$, let $(\theta_i,X_i)$, $i\ge1$, be i.i.d. with $\theta_i\sim G$ and $X_i\mid\theta_i\sim\mathrm{Poisson}(\theta_i)$, and let $f_G(x)=\int e^{-\theta}\theta^x/x!\,G(d\theta)$, which is positive for every $x\in\{0,1,2,\dots\}$. The Bayes rule under squared error is $\delta_G(x)=E[\theta\mid X=x]=(x+1)f_G(x+1)/f_G(x)$. Let $N_n(x)=\#\{i\le n:X_i=x\}$ and

$$
\delta_n(x)=(x+1)\frac{N_n(x+1)}{N_n(x)}\quad(N_n(x)>0),\qquad \delta_n(x)=0\quad(N_n(x)=0).
$$

1. $\delta_n(x)\to\delta_G(x)$ almost surely for every $x\in\{0,1,2,\dots\}$.
2. If $G((0,M])=1$ for a known $M<\infty$ and $\delta^M_n=\min(\delta_n,M)$, then for a pair $(\theta,X)$ from the same model, independent of $(\theta_i,X_i)_{i\le n}$,

$$
E\bigl[(\delta^M_n(X)-\theta)^2\bigr]\to E\bigl[(\delta_G(X)-\theta)^2\bigr]\qquad(n\to\infty).
$$

Robbins' insight is that the Bayes rule depends on $G$ only through the marginal $f_G$, which can be estimated without estimating $G$. Convergence of Bayes risks requires additional control of the second moment of $\delta_n(X)$, for example through truncation, and is not stated here.

## Expansion

Show that $f_G(x)>0$ for every $x$ since $G$ is supported in $(0,\infty)$, and derive $E[\theta\mid X=x]=(x+1)f_G(x+1)/f_G(x)$ from $\theta e^{-\theta}\theta^x/x!=(x+1)e^{-\theta}\theta^{x+1}/(x+1)!$. By the strong law of large numbers $N_n(x)/n\to f_G(x)$ and $N_n(x+1)/n\to f_G(x+1)$ almost surely; since $f_G(x)>0$, eventually $N_n(x)>0$ and the ratio converges, which proves part 1 for all countably many $x$ simultaneously. For part 2, $\delta_G\le M$ because $\theta\le M$, so $\delta^M_n(X)\to\min(\delta_G(X),M)=\delta_G(X)$ almost surely by part 1 and independence of $X$; since $\delta^M_n(X)$ and $\theta$ both lie in $[0,M]$, the squared error is bounded by $M^2$ and dominated convergence gives the convergence of risks.

## Depends on

- [Robbins' formula](../poisson-posterior-mean-eq.md)

## Proof depends on

- [Robbins' formula](../poisson-posterior-mean-eq.md)

## Sources

- H. Robbins, *An empirical Bayes approach to statistics*, Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability 1 (1956), 157–163, Section 3, [https://projecteuclid.org/euclid.bsmsp/1200501653](https://projecteuclid.org/euclid.bsmsp/1200501653).
- H. Robbins, *The empirical Bayes approach to statistical decision problems*, Annals of Mathematical Statistics 35(1) (1964), 1–20, <https://doi.org/10.1214/aoms/1177703729>.
