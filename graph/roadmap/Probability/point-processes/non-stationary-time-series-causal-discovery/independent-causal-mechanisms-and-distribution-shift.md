# Independent causal changes across non-stationary regimes

In non-stationary or multi-domain causal models, the independent-changes assumption states that across randomly drawn regimes or time points $C$, the varying conditional mechanisms $P(X_i \mid \mathrm{PA}(X_i), C)$ vary as mutually independent functions of $C$, whereas anti-causal conditionals generically vary dependently.

Let $(X, C)$ follow a non-stationary / heterogeneous-domain structural causal model with DAG $G = (V, E)$ and augmented DAG $\mathcal{G}^{\mathrm{aug}}$, where $C$ is treated as a random variable over the regime or time index space $\mathcal{C}$ and each structural conditional $P(X_i \mid \mathrm{PA}_G(X_i), C)$ is indexed by a mechanism parameter $\theta_i(C)$ (or RKHS conditional-mean embedding $\mu_{X_i \mid \mathrm{PA}_G(X_i)}(C)$).

1. **Independent causal changes (CD-NOD Assumption).** In the causal factorization $P(X \mid C) = \prod_{i=1}^d P(X_i \mid \mathrm{PA}_G(X_i), C)$, the changing causal modules (equivalently, the effective driving parameters $\theta_i(C)$ across vertices $i$ with $(C \to X_i) \in E^{\mathrm{aug}}$) vary **independently** across $C$ as random variables indexed by $C$ (with no shared hidden confounder outside the observed $C$ coupling $\theta_i$ and $\theta_j$).
2. **Markov property and faithfulness (Huang et al., Section 3.1, Assumption 2).** The joint distribution of $X_1, \dots, X_d$, $\{g^l(C)\}_{l=1}^{L}$ and $\{\theta_i(C)\}_{i=1}^{d}$ is Markov and faithful to the augmented graph of Huang et al., which has explicit $g^l(C)$ and $\theta_i(C)$ nodes, and there is no selection bias.

In contrast, in an anti-causal factorization $P(X, Y \mid C) = P(Y \mid C) P(X \mid Y, C)$ when $X \to Y$, both $P(Y \mid C) = \int P(Y \mid x, C) dP(x \mid C)$ and $P(X \mid Y, C) \propto P(Y \mid X, C) P(X \mid C)$ couple the cause and effect modules via Bayes' rule, so they change **generically dependently** across $C$.

## Depends on

- [Non-stationary and heterogeneous-domain structural causal model](non-stationary-scm-with-domain-index.md)
- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Faithfulness to a DAG](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/faithful.md)

## Proof depends on

- [Non-stationary and heterogeneous-domain structural causal model](non-stationary-scm-with-domain-index.md)

## Sources

- B. Huang, K. Zhang, J. Zhang, J. Ramsey, R. Sanchez-Romero, C. Glymour, and B. Schölkopf, *Causal discovery from heterogeneous/nonstationary data*, Journal of Machine Learning Research 21 (2020), 1–53, [JMLR](https://jmlr.org/papers/v21/19-232.html), Section 1, Section 3.1 (Assumptions 1 and 2, and the text after Eq. 2) and Section 4.2.
- J. Peters, D. Janzing, and B. Schölkopf, *Elements of Causal Inference: Foundations and Learning Algorithms*, MIT Press (2017), [MIT Press](https://mitpress.mit.edu/9780262037310/elements-of-causal-inference/), Chapter 2, Section 2.1.
