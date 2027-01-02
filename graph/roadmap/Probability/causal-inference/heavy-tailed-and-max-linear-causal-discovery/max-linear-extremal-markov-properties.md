# Critical separation implies max-linear conditional independence

In a recursive max-linear Bayesian network with fixed coefficients $C$, critical separation of two vertex sets by $K$ implies their conditional independence given $X_K$. This conditions on the random vector $X_K$ and does not fix an observed value.

Let $X=C^*\odot Z$ be a recursive max-linear network on a finite DAG $\mathcal D=(V,E)$ with unit innovation coefficients and mutually independent positive atom-free innovations of full support on $(0,\infty)$. Take $\mathcal D$ to be the positive off-diagonal support of $C$. For pairwise disjoint $I,J,K\subseteq V$, denote by $I\perp_{C^*}J\mid K$ the absence of a $*$-connecting path between $I$ and $J$ relative to $K$ in the critical DAG $\mathcal D_K^*(C)$. Then

$$
I\perp_{C^*}J\mid K\quad\Longrightarrow\quad X_I\perp X_J\mid X_K.
$$

The conclusion means that the conditional joint law of $(X_I,X_J)$ given $X_K$ factors into its two conditional marginals for almost every value of $X_K$. For $K=\varnothing$ it is ordinary independence. The converse need not hold for a fixed matrix $C$.

## Depends on

- [Recursive max-linear structural causal model](max-linear-structural-causal-model.md)
- [Star separation in a derived DAG](max-linear-star-separation.md)
- [Regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)

## Proof depends on

- [Source separation and max-linear conditional independence at a fixed context](max-linear-context-specific-independence.md): the context-specific soundness result used in Theorem 5.14.

## Sources

- C. Améndola, C. Klüppelberg, S. L. Lauritzen, and N. M. Tran, *Conditional independence in max-linear Bayesian networks*, Annals of Applied Probability 32 (2022), 1–45, [DOI:10.1214/21-AAP1670](https://doi.org/10.1214/21-AAP1670), Theorem 5.14 and Example 6.3.
