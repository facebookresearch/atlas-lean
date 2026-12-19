# Granger non-causality and lagged structural parents without instantaneous effects

Granger causality matches lagged structural parents in a causally sufficient $\mathrm{SVAR}(p)$ with no instantaneous effects ($B_0 = 0$).

Let $(X_t)_{t \in \mathbb{Z}}$ follow a stable $\mathrm{SVAR}(p)$ model $(I_d - B_0) X_t = \sum_{\ell=1}^p B_\ell X_{t-\ell} + \varepsilon_t$ with i.i.d. zero-mean innovations $(\varepsilon_t)$ having mutually independent coordinates and positive finite variances.

Suppose all $d$ series are observed and $B_0 = 0$. Then the reduced-form matrices coincide with the structural matrices ($\Phi_\ell = B_\ell$ for $\ell = 1, \dots, p$), and for distinct $i, j \in V$, $X^{(j)}$ does not linearly Granger-cause $X^{(i)}$ relative to $V$ if and only if $(j, t - \ell) \to (i, t)$ is absent from $\mathcal{G}_{\mathrm{full}}$ for every $\ell \in \{1, \dots, p\}$.

## Depends on

- [Structural vector autoregressive and SVARMA time-series DAG models](structural-var-and-svarma-dag-model.md)
- [Coefficient characterization of Granger non-causality in stationary VAR(p) models](granger-non-causality-var-coefficient-characterization.md)

## Proof depends on

- [Structural vector autoregressive and SVARMA time-series DAG models](structural-var-and-svarma-dag-model.md)
- [Coefficient characterization of Granger non-causality in stationary VAR(p) models](granger-non-causality-var-coefficient-characterization.md)

## Sources

- M. Eichler, *Causal inference in time series analysis*, in C. Berzuini, P. Dawid, and L. Bernardinelli (eds.), *Causality: Statistical Perspectives and Applications*, Wiley (2012), [DOI:10.1002/9781119945710.ch22](https://doi.org/10.1002/9781119945710.ch22), Chapter 22, Sections 22.2–22.3.
- J. Peters, D. Janzing, and B. Schölkopf, *Elements of Causal Inference: Foundations and Learning Algorithms*, MIT Press (2017), [MIT Press](https://mitpress.mit.edu/9780262037310/elements-of-causal-inference/), Chapter 10, Sections 10.3.1–10.3.3.
