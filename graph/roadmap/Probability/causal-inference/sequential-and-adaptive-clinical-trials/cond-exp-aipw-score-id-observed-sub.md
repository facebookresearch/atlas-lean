# Conditional mean of the AIPW score with a correct propensity

Let $\mu$ be a finite
measure on $\Omega$, $\mathcal G$ a sub-σ-algebra, $T \subseteq \Omega$ a measurable assignment
event, and $e, \hat y_0, \hat y_1 : \Omega \to \mathbb{R}$ $\mathcal G$-measurable functions,
with $\hat y_0$, $\hat y_1$ integrable. Suppose $e = \mathbb E[\mathbf 1_T \mid \mathcal G]$
almost surely (the propensity is the conditional probability of treatment) and
$\varepsilon \le e \le 1 - \varepsilon$ almost surely for some $\varepsilon > 0$. Let
$y_0, y_1 \in \mathbb{R}$ be fixed potential outcomes and $\psi$ the AIPW score
with the identity of $\Omega$ as covariate, propensity $e$, outcome
regressions $\hat y_0, \hat y_1$ and observed outcome $y_1$ on $T$ and $y_0$ off it. Then,
almost surely,

$\mathbb E[\psi-(\hat y_1-\hat y_0)\mid\mathcal G]=(y_1-\hat y_1)-(y_0-\hat y_0)$.

## Sources

- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021), DOI 10.1214/20-AOS1991, [publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf), §4.2, (4.3) and the following sentence, p. 1070 (the score is conditionally unbiased for $Y_t(1)-Y_t(0)$ when $P_t=\mathbb E_{t-1}Z_t$); the source does not state this centered form.
