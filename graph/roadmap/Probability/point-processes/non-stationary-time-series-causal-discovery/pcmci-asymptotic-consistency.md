# Oracle soundness and asymptotic consistency of PCMCI and PCMCI+

Under causal sufficiency, causal stationarity, time-series Markov and faithfulness conditions, and pointwise consistent conditional-independence tests whose Type I and Type II errors vanish along a sequence of thresholds $\alpha_T \to 0$, PCMCI consistently recovers the lagged causal graph (and $\mathrm{PCMCI}^+$ recovers the full time-series CPDAG).

Let $(X, \mathcal{G})$ be a $d$-dimensional discrete-time causal process satisfying causal sufficiency, causal stationarity, time-series Markov, and faithfulness with known maximum lag $\tau_{\max} \ge 1$, observed over a sample trajectory $(X_1, \dots, X_T)$ of length $T \to \infty$. Suppose the conditional-independence test family $\mathrm{CI}_T(\cdot; \alpha_T)$ with thresholds $\alpha_T \to 0$ is consistent on every tested finite-lag triple $(U, W, S)$ in the sense that both error probabilities vanish as $T \to \infty$:

$$
\mathbb{P}\bigl(\text{reject } U \perp W \mid S \text{ at level } \alpha_T\bigr) \to \begin{cases} 0 & \text{if } U \perp W \mid S, \\ 1 & \text{if } U \not\perp W \mid S. \end{cases}
$$

1. **Lagged PCMCI consistency (no contemporaneous edges).** If $\mathcal{G}$ has no contemporaneous edges ($\tau = 0$), then Stage 1 recovers a superset $\widehat{\mathcal{P}}_T(X_t^{(j)}) \supseteq \mathcal{P}(X_t^{(j)})$ for all $j \in V$ with probability tending to $1$, and Stage 2 recovers the exact lagged edge set $\mathcal{E}$:

$$
\lim_{T \to \infty} \mathbb{P}\bigl(\widehat{\mathcal{E}}_T = \mathcal{E}\bigr) = 1.
$$

2. **$\mathrm{PCMCI}^+$ consistency (with contemporaneous edges).** Allowing acyclic contemporaneous edges ($\tau = 0$), $\mathrm{PCMCI}^+$ consistently recovers the exact lagged edges together with the completed partially directed acyclic graph (CPDAG) representing the Markov equivalence class of contemporaneous edges as $T \to \infty$.

## Depends on

- [PCMCI two-stage conditional-independence discovery algorithm](pcmci-algorithm-specification.md)
- [Exact d-separation equivalence of momentary conditioning in PCMCI](pcmci-autocorrelation-false-positive-control.md)
- [PC adjacency phase with a d-separation oracle](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/pc-adjacency-dsep-oracle.md)

## Proof depends on

- [PCMCI two-stage conditional-independence discovery algorithm](pcmci-algorithm-specification.md)
- [Exact d-separation equivalence of momentary conditioning in PCMCI](pcmci-autocorrelation-false-positive-control.md)
- [PC adjacency phase with a d-separation oracle](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/pc-adjacency-dsep-oracle.md)

## Expansion

Break down into three sub-results following Runge et al. (2019), Supplementary Theorem S1, and Runge (2020), Theorem 1:

1. **Oracle $\mathrm{PC}_1$ superset soundness:** prove that with an exact conditional-independence oracle, $\mathrm{PC}_1$ never removes any true lagged parent $X_{t-\tau}^{(i)} \in \mathcal{P}(X_t^{(j)})$ because by faithfulness a direct parent cannot be $d$-separated by any subset of past variables.
2. **Oracle MCI exactness and $\mathrm{PCMCI}^+$ CPDAG soundness:** prove that conditioning on $\widehat{\mathcal{P}}(X_t^{(j)}) \setminus \{X_{t-\tau}^{(i)}\} \cup \widehat{\mathcal{P}}(X_{t-\tau}^{(i)})$ removes every false positive retained in $\widehat{\mathcal{P}}$ (Theorem S1), and that contemporaneous collider and Meek rules in $\mathrm{PCMCI}^+$ are order-independent and sound for the time-series CPDAG (Runge 2020, Theorem 1).
3. **Finite-sample to asymptotic lifting:** lift oracle exactness to consistency as $T \to \infty$ via a union bound over the finitely many $(i, j, \tau, S)$ tests evaluated by the algorithm under thresholds $\alpha_T \to 0$ with vanishing Type I and Type II errors.

## Sources

- J. Runge, P. Nowack, M. Kretschmer, S. Flaxman, and D. Sejdinovic, *Detecting and quantifying causal associations in large nonlinear time series datasets*, Science Advances 5 (2019), eaau4996, [DOI:10.1126/sciadv.aau4996](https://doi.org/10.1126/sciadv.aau4996), Supplementary Material Section S3.2, Theorem 1.
- J. Runge, *Discovering contemporaneous and lagged causal relations in autocorrelated nonlinear time series datasets*, Proceedings of the 36th Conference on Uncertainty in Artificial Intelligence (UAI 2020), PMLR 124 (2020), 1388–1397, [PMLR](https://proceedings.mlr.press/v124/runge20a.html), Section 3.2 (Theorem 1) and Section 4.
