# Rank estimation in the accelerated failure time model

In the censored linear (accelerated failure time) model, regression parameters can be estimated by inverting weighted log-rank statistics computed on residuals, giving consistent, asymptotically normal estimators without specifying the error distribution.

**Theorem (Tsiatis; Ying).** Let $(T_i, C_i, Z_i)$, $i = 1, \dots, n$, be i.i.d., with $T_i, C_i > 0$ and $\log T_i = \beta^\top Z_i + \varepsilon_i$, errors $\varepsilon_i$ i.i.d. with an unspecified density $f$ that is bounded with bounded derivative, independent of the bounded covariates $Z_i \in \mathbb{R}^p$, and censoring $C_i$ conditionally independent of $T_i$ given $Z_i$. Observe $(\min(T_i, C_i), \Delta_i, Z_i)$ with $\Delta_i = \mathbf{1}\{T_i \le C_i\}$, let $e_i(b) = \log\min(T_i, C_i) - b^\top Z_i$, fix a deterministic residual horizon $\tau_e$ with $\mathbb{P}(e_1(\beta) > \tau_e) > 0$ (positive probability strictly beyond the cutoff), and for a bounded weight function $\phi$ of bounded variation let

$$
U_\phi(b) = \sum_{i=1}^n \Delta_i\, \mathbf{1}\{e_i(b) \le \tau_e\}\, \phi\bigl(e_i(b)\bigr)\Bigl( Z_i - \frac{\sum_j Z_j\mathbf{1}\{e_j(b) \ge e_i(b)\}}{\sum_j \mathbf{1}\{e_j(b) \ge e_i(b)\}} \Bigr).
$$

(only failures up to $\tau_e$ contribute outer summands; all subjects still at risk enter the averages; since $\mathbb{P}(e_1(\beta) \ge \tau_e + \eta) > 0$ for some $\eta > 0$ and $e_1(b) \ge e_1(\beta) - \|b - \beta\|\sup\|Z\|$, the population at-risk probability $\mathbb{P}(e_1(b) \ge t)$ is bounded away from zero uniformly for $t \le \tau_e$ and $\|b - \beta\| \le \eta/(2\sup\|Z\|)$; positivity merely at the cutoff would not suffice, e.g. under administrative censoring at the cutoff). Assume that the slope matrix of this truncated score, $A_\phi = -\lim_n n^{-1}\partial \mathbb{E}U_\phi(b)/\partial b\,|_{b = \beta}$ exists and is nonsingular. Then (Ying) uniformly over $\|b - \beta\| \le d_n$ for any $d_n \to 0$,

$$
n^{-1/2}U_\phi(b) = n^{-1/2}U_\phi(\beta) - A_\phi\sqrt n(b - \beta) + o_P\bigl(1 + \sqrt n\|b - \beta\|\bigr),
$$

with $n^{-1/2}U_\phi(\beta) \rightsquigarrow N(0, B_\phi)$; consequently every consistent estimator $\hat\beta$ with $n^{-1/2}U_\phi(\hat\beta) = o_P(1)$ satisfies $\sqrt{n}(\hat\beta - \beta) \rightsquigarrow N(0, A_\phi^{-1}B_\phi A_\phi^{-\top})$ (the slope matrix need not be symmetric).

## Expansion

The node needs: the representation of $U_\phi(\beta)$ at the true parameter as a counting-process martingale integral in residual time, with compensator built from the error hazard, giving asymptotic normality with variance $B_\phi$; the uniform asymptotic linearity of the possibly discontinuous score $b \mapsto U_\phi(b)$ in shrinking neighbourhoods, proved by empirical-process arguments (Ying); and the conclusion for approximate roots by inverting the linear approximation. Existence of consistent approximate roots (e.g. minimizers of $\|U_\phi\|$, or roots of the monotone Gehan-weighted version) is a separate step. Efficient weights involve the derivative of the log hazard of the error in residual time and are not claimed here.

## Depends on

- [Regression score of the log-linear model](../../nonparametric-survival/survival-regression-and-large-sample-theory/accelerated-failure-time-models/score.md)
- [Tied log-rank variance term](../../nonparametric-survival/log-rank-test/tied-log-rank-variance-term.md)

## Proof depends on

- [Regression score of the log-linear model](../../nonparametric-survival/survival-regression-and-large-sample-theory/accelerated-failure-time-models/score.md)
- [Tied log-rank variance term](../../nonparametric-survival/log-rank-test/tied-log-rank-variance-term.md)
- [The model compensator is the unique compensator](../../nonparametric-survival/survival-regression-and-large-sample-theory/counting-processes-and-compensators/part-01/ae-forall-eq-compensator.md)

## Sources

- A. A. Tsiatis, "Estimating regression parameters using linear rank tests for censored data", *The Annals of Statistics*, 1990, Theorems 3.1 and 4.1, <https://doi.org/10.1214/aos/1176347504>.
- Z. Ying, "A large sample study of rank estimation for censored regression data", *The Annals of Statistics*, 1993, Theorem 1, <https://doi.org/10.1214/aos/1176349016>.
