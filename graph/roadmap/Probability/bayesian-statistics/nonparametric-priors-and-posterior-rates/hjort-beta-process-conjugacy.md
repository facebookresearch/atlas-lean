# Hjort's beta process: conjugacy for censored survival data

Beta processes on cumulative hazard functions are conjugate for right-censored survival data: the posterior is again a beta process with explicitly updated concentration and base hazard.

**Theorem (Hjort).** Let $A_0$ be a continuous cumulative hazard on $[0,\infty)$ and $c:[0,\infty)\to(0,\infty)$ piecewise continuous. A beta process $A\sim\mathrm{BP}(c,A_0)$ is a nondecreasing process with independent increments, starting at zero with zero deterministic drift, no fixed jumps, and Lévy measure

$$
\nu(ds,du)=c(s)\,u^{-1}(1-u)^{c(s)-1}\,du\,A_0(ds)\qquad\text{on }[0,\infty)\times(0,1).
$$

Let $T_1,\dots,T_n$ be conditionally i.i.d. lifetimes with cumulative hazard $A$, subject to independent right censoring, with counting process $N(s)=\#\{i:\ T_i\le s\text{ observed}\}$ and at-risk process $Y(s)=\#\{i:\ \text{individual }i\text{ at risk at }s\}$. Then the posterior of $A$ is a beta process with concentration $c+Y$ and with fixed jumps at the observed failure times, the continuous and jump parts being determined by

$$
A_0^*(ds)=\frac{c(s)\,A_0(ds)+N(ds)}{c(s)+Y(s)} .
$$

The posterior mean of $A$ is $A_0^*$, which interpolates between the prior guess $A_0$ and the Nelson–Aalen estimator.

At an observed failure time $s$ the posterior has a fixed jump distributed as $\mathrm{Beta}\bigl(\Delta N(s),\,c(s)+Y(s)-\Delta N(s)\bigr)$, so the posterior is a beta process in Hjort's extended sense with fixed points of discontinuity.

## Expansion

Define completely random measures, Lévy–Khintchine representation of nondecreasing independent-increment processes, and the beta process with and without fixed jumps. Discretize time into small intervals, approximate the beta process by independent beta-distributed hazards on the grid atoms, and write the likelihood as a product of binomial terms. Prove conjugacy in the discrete approximation by beta-binomial updating, and pass to the limit using convergence of the Lévy measures. Separate the posterior into its part without fixed jumps and its fixed jumps at observed failure times.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. L. Hjort, *Nonparametric Bayes estimators based on beta processes in models for life history data*, Annals of Statistics 18(3) (1990), 1259–1294, Section 4, <https://doi.org/10.1214/aos/1176347749>.
