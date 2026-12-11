# Relative compactness of families of laws on half-line Skorokhod space

Let $(E,r)$ be complete and separable, and let $(X_\alpha)_\alpha$ be a nonempty family of processes with paths in $D_E[0,\infty)$. Consider their path laws on the local $J_1$ Borel space with the weak topology on probability measures. The laws have compact closure if and only if:

1. For every $\eta>0$ and rational $t\ge0$, some compact $\Gamma_{\eta,t}\subseteq E$ satisfies

    $$
    \inf_\alpha \mathbb P\bigl(X_\alpha(t)\in\Gamma_{\eta,t}\bigr)\ge1-\eta.
    $$

2. For every $\eta>0$ and $S>0$, some $\delta>0$ satisfies

    $$
    \sup_\alpha \mathbb P\bigl(w'_{\rm EK}(X_\alpha,\delta,S)\ge\eta\bigr)\le\eta.
    $$

For an empty family the relative compactness and both uniform conditions are vacuous.

## Depends on

- [Skorokhod J1 metric on the half-line](local-j1-metric.md)
- [Ethier–Kurtz half-line oscillation modulus](half-line-oscillation-modulus.md)

## Proof depends on

- [Completeness and separability of half-line Skorokhod space](local-j1-polish.md)
- [Compact closure of step paths with uniformly separated jumps](half-line-separated-step-compactness.md)
- [Regularity of the half-line oscillation modulus](half-line-modulus-regularity.md)
- [Relative compactness of path families on the half-line](half-line-path-relative-compactness.md)
- [Prokhorov’s theorem: tight sets of probability measures are relatively compact](../../prokhorov-theorem-on-a-polish-space.md)

## Expansion

Link the half-line coordinate Borel characterization (Proposition 7.1), the compact-to-tight direction of Prokhorov in the complete separable setting, and the rational-grid step approximation in probability used for the converse direction.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986; 2005 reprint), Chapter 3, Theorem 7.2, (7.7)–(7.8), and proof, pp. 128–129 ([page image](https://www.cmat.edu.uy/~mordecki/digital-library/Ethier-Kurtz-Markov-Processes-Characterization-and-Convergence%282005%29.pdf#page=138)).
