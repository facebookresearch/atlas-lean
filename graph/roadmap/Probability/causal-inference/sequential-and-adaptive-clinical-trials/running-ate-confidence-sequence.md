# Confidence sequence for the running average treatment effect under adaptive randomization

Let $(\Omega,\mu)$ be a probability space with a filtration $(\mathcal F_i)_{i\geq0}$. Let $u$
be a measurable sub-exponential uniform boundary of scale $2/p_{\min}$ and one-sided crossing
probability at most $\alpha$. Fix potential outcomes $y_i(0),y_i(1)\in[0,1]$. For round $i$,
the treatment event $T_i$ is observable at time $i+1$. The propensity $p_i$ and predictions
$h_i(0),h_i(1)$ are measurable at time $i$. Almost surely the predictions are in $[0,1]$,
$p_i=\mathbb E[\mathbf1_{T_i}\mid\mathcal F_i]$, and $p_{\min}\le p_i\le1-p_{\min}$
for a fixed $p_{\min}>0$. Write $H_i=h_i(1)-h_i(0)$. For a treated unit set
$R_i=(y_i(1)-h_i(1))/p_i$; for a control unit set $R_i=-(y_i(0)-h_i(0))/(1-p_i)$.
The observed score is $X_i=H_i+R_i$. Let $V_t=\sum_{i\lt t}R_i^2$, let $\bar X_t$ be the mean
of the first $t$ scores, and let $\tau_t=t^{-1}\sum_{i\lt t}(y_i(1)-y_i(0))$ be the running
average treatment effect. With probability at least $1-2\alpha$,
$|\bar X_t-\tau_t|\lt u(V_t)/t$ simultaneously at every positive integer time $t$.
The estimand is the running average of these units' fixed potential-outcome differences,
not a population mean. The measurable boundary has one-sided crossing level $\alpha$ on
this experiment's filtered probability space; the propensity is the actual assignment
probability, not an estimate substituted for it.

## Sources

- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021), DOI 10.1214/20-AOS1991, [publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf), §4.2, (4.3)–(4.4) and Corollary 2, p. 1070.
