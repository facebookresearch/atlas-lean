# Stute–Wang strong law for Kaplan–Meier integrals

Integrals of any integrable function against the Kaplan–Meier estimator converge almost surely, extending the strong law of large numbers to randomly right-censored data with an explicit limit when the support extends beyond the censoring range.

**Theorem (Stute–Wang).** Let $T_1, T_2, \dots$ be i.i.d. lifetimes with continuous distribution function $F$ and $C_1, C_2, \dots$ i.i.d. censoring times with continuous distribution function $G$, independent of the lifetimes, and observe $X_i = \min(T_i, C_i)$, $\delta_i = \mathbf{1}\{T_i \le C_i\}$. Let $\hat F_n$ be the Kaplan–Meier estimator, $H$ the distribution function of $X$, and $\tau_H = \inf\{t : H(t) = 1\} \le \infty$. Then for every Borel function $\varphi$ with $\int |\varphi|\, dF < \infty$,

$$
\int \varphi\, d\hat F_n \to \int_{\{t < \tau_H\}} \varphi\, dF + \mathbf{1}\{\tau_H \in A\}\,\varphi(\tau_H)\,F\{\tau_H\} \quad \text{almost surely and in mean},
$$

where $A$ is the set of atoms of $H$ (empty under continuity, so that the second term vanishes). In particular $\int \varphi\, d\hat F_n \to \int \varphi\, dF$ almost surely whenever $F$ is concentrated on $(-\infty, \tau_H)$.

## Expansion

The node needs: the representation of $\int\varphi\, d\hat F_n = \sum_i W_{in}\varphi(X_{(i)})$ with Kaplan–Meier jump weights $W_{in}$; the reduction to $\varphi \ge 0$ by treating the positive and negative parts separately and subtracting the limits; for $\varphi \ge 0$, the observation that $(\int\varphi\, d\hat F_n)$ is a reverse supermartingale with respect to a suitable decreasing filtration (Stute–Wang's key lemma), giving almost sure convergence by the reverse supermartingale convergence theorem; identification of the limit through the strong law at grid times and approximation of $\varphi$ by step functions; and uniform integrability for convergence in mean.

## Depends on

- [Kaplan–Meier jump at an observation time](../../nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/kaplan-meier-estimator/km-mass.md)
- [Consistency of the Kaplan–Meier estimator at a grid time](../../nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/consistency-of-the-kaplan-meier-estimator/ae-tendsto-km-survival.md)

## Proof depends on

- [Kaplan–Meier jump at an observation time](../../nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/kaplan-meier-estimator/km-mass.md)
- [Consistency of the Kaplan–Meier estimator at a grid time](../../nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/consistency-of-the-kaplan-meier-estimator/ae-tendsto-km-survival.md)

## Sources

- W. Stute and J.-L. Wang, "The strong law under random censorship", *The Annals of Statistics*, 1993, Theorem 1.1, <https://doi.org/10.1214/aos/1176349273>.
