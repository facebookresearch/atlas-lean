# The AIPW score with fixed potential outcomes, centred at the predicted contrast

Let
$T \subseteq \Omega$ be an assignment event, $e : \Omega \to \mathbb{R}$ a candidate propensity,
$\hat y_0, \hat y_1 : \Omega \to \mathbb{R}$ outcome predictions and $y_0, y_1 \in \mathbb{R}$
fixed potential outcomes, and let $\psi$ be the AIPW score with the
identity of $\Omega$ as covariate, propensity $e$, outcome regressions $\hat y_0, \hat y_1$ and
observed outcome $y_1$ on $T$ and $y_0$ off it. Then for every $\omega \in \Omega$,
the centered score $\psi(\omega)-(\hat y_1(\omega)-\hat y_0(\omega))$ equals
$(y_1-\hat y_1(\omega))/e(\omega)$ on $T$ and $-(y_0-\hat y_0(\omega))/(1-e(\omega))$ off $T$.

Lean sets $x / 0 = 0$, so a unit with $e(\omega) = 0$ (resp. $e(\omega) = 1$) has its treated
(resp. control) term equal to $0$.

## Sources

- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021), DOI 10.1214/20-AOS1991, [publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf), §4.2, (4.3), p. 1070 (the propensity-weighted estimator, written there with $(Z_t-P_t)/(P_t(1-P_t))$ for a $\{0,1\}$-valued $Z_t$); the source does not state this rewriting separately.
