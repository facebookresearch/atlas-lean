# Parameterized synthesis and winning populations

For a fixed finite population of system-only, environment-only and shared processes, write $\Sigma_{\mathrm s}$ and $\Sigma_{\mathrm e}$ for the two event alphabets and $\Sigma$ for their union. A System strategy $f:\Sigma^*\to\Sigma_{\mathrm s}\cup\{\varepsilon\}$ proposes one system event after each finite history, or waits. A finite or infinite execution is *compatible* if each system event is exactly what $f$ proposed immediately before it; an environment event need not have been proposed. A finite compatible execution $w$ is fair if $f(w)=\varepsilon$. An infinite compatible execution is fair if, whenever $f$ proposes an event after infinitely many prefixes, infinitely many system events actually occur.

For a sentence $\varphi$, a strategy wins if every fair compatible execution satisfies $\varphi$. Write $\mathrm{Win}(\varphi)$ for the set of triples $(k_{\mathrm s},k_{\mathrm e},k_{\mathrm{se}})$ for which there exist a population of those three sizes and a winning strategy on it.

Fix a fragment $\mathcal F[R]$ (full or two-variable first-order logic, with $R\subseteq\{\sim,<,+1\}$) and sets $N_{\mathrm s},N_{\mathrm e},N_{\mathrm{se}}\subseteq\mathbb N$, where $0\in\mathbb N$. The input to synthesis is a finite partitioned alphabet $A=A_{\mathrm s}\uplus A_{\mathrm e}$ and a sentence $\varphi\in\mathcal F_A[R]$. The question is whether

$$
\mathrm{Win}(\varphi)\cap(N_{\mathrm s}\times N_{\mathrm e}\times N_{\mathrm{se}})\ne\varnothing.
$$

Thus the population is chosen before quantifying over executions. The restriction $(\mathbb N,\{0\},\{0\})$ is the paper’s satisfiability problem; $(\{0\},\{0\},\mathbb N)$ allows only shared processes.

## Depends on

- [Executions with system, environment and shared processes](process-executions.md)
- [First-order logic on process executions](first-order-execution-logic.md)

## Proof depends on

None.

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, §3, Definition 3 and the preceding definitions of compatibility, fairness and winning triples.
