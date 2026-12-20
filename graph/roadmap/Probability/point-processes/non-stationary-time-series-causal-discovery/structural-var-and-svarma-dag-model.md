# Structural vector autoregressive and SVARMA time-series DAG models

A structural vector autoregressive moving-average model $\mathrm{SVARMA}(p, q)$ specifies instantaneous acyclic causal effects $B_0$ alongside lagged structural autoregression and moving-average dynamics, defining a full time-series DAG and summary graph in the $\mathrm{SVAR}(p)$ ($q = 0$) case.

Let $d \ge 1$, $p \ge 1$, and $q \ge 0$ be integers. Let $(\varepsilon_t)_{t \in \mathbb{Z}}$ be a sequence of i.i.d. $\mathbb{R}^d$-valued structural innovation vectors whose components $\varepsilon_{t,1}, \dots, \varepsilon_{t,d}$ are mutually independent at each time $t$. A discrete-time $\mathbb{R}^d$-valued stochastic process $(X_t)_{t \in \mathbb{Z}}$ follows a **structural vector autoregressive moving-average model** $\mathrm{SVARMA}(p, q)$ (or **structural VAR**, $\mathrm{SVAR}(p)$, when $q = 0$) if for every $t \in \mathbb{Z}$,

$$
X_t = B_0 X_t + \sum_{\ell=1}^p B_\ell X_{t-\ell} + \varepsilon_t + \sum_{m=1}^q \Theta_m \varepsilon_{t-m},
$$

where $B_0, B_1, \dots, B_p, \Theta_1, \dots, \Theta_q \in \mathbb{R}^{d \times d}$ and the instantaneous matrix $B_0$ is acyclic (permutable to strictly lower-triangular form, so $I_d - B_0$ is invertible with $\det(I_d - B_0) = 1$). Multiplying on the left by $(I_d - B_0)^{-1}$ yields the **reduced-form** $\mathrm{VARMA}(p, q)$ equation

$$
X_t = \sum_{\ell=1}^p \Phi_\ell X_{t-\ell} + u_t + \sum_{m=1}^q \tilde{\Theta}_m u_{t-m},
$$

with reduced-form coefficients $\Phi_\ell = (I_d - B_0)^{-1} B_\ell$, reduced-form innovations $u_t = (I_d - B_0)^{-1} \varepsilon_t$, and reduced-form moving-average matrices $\tilde{\Theta}_m = (I_d - B_0)^{-1} \Theta_m (I_d - B_0)$.

For a $\mathrm{SVAR}(p)$ process ($q = 0$), the **full time-series graph** $\mathcal{G}_{\mathrm{full}}$ is the infinite DAG on vertex set $V \times \mathbb{Z}$ ($V = \{1, \dots, d\}$) containing a directed edge $(j, t - \ell) \to (i, t)$ for $\ell \in \{0, 1, \dots, p\}$ if and only if $(B_\ell)_{ij} \ne 0$. Its **summary graph** $\mathcal{G}_{\mathrm{sum}}$ on $V$ contains a directed edge $j \to i$, for $j \ne i$, whenever $(B_\ell)_{ij} \ne 0$ for at least one $\ell \in \{0, \dots, p\}$.

## Depends on

- [Solution of linear structural equations](../../../ComputerScience/machine-learning/causal-inference/finite-node-linear-structural-equation-models-an/solve.md)
- [Recursive linear structural equations have a unique solution](../../../ComputerScience/machine-learning/causal-inference/finite-node-linear-structural-equation-models-an/eq-solve-iff.md)
- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Recursive linear structural equations have a unique solution](../../../ComputerScience/machine-learning/causal-inference/finite-node-linear-structural-equation-models-an/eq-solve-iff.md)

## Sources

- H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer (2005), [DOI:10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1), Chapter 9, Section 9.1 and Chapter 11.
- J. Peters, D. Janzing, and B. Schölkopf, *Elements of Causal Inference: Foundations and Learning Algorithms*, MIT Press (2017), [MIT Press](https://mitpress.mit.edu/9780262037310/elements-of-causal-inference/), Chapter 10, Sections 10.1–10.2.
