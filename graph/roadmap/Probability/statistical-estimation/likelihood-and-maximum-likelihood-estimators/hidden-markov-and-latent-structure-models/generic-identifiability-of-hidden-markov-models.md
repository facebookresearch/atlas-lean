# Generic identifiability of hidden Markov models from 2k + 1 consecutive observations

Consider a hidden Markov model with $r$ hidden states and $\kappa$ observable states: a stationary Markov chain $(Z_n)_{n \ge 0}$ on $\{1, \dots, r\}$ with transition matrix $A$, started from its stationary distribution, and observations $(X_n)_{n \ge 0}$ on $\{1, \dots, \kappa\}$ that are independent given $(Z_n)$, the law of each $X_n$ depending only on $Z_n$ through the $r \times \kappa$ matrix $B$ of probabilities $P(X_n = l \mid Z_n = i)$. The parameters are $A$ and $B$; the parameter space is a full-dimensional subset of $\mathbb R^{r(r + \kappa - 2)}$. If $k$ satisfies

$$\binom{k + \kappa - 1}{\kappa - 1} \ge r,$$

then the parameters are generically identifiable from the marginal distribution of $2k + 1$ consecutive observations: outside a proper algebraic subvariety of the parameter space, a set of Lebesgue measure zero, the law of $(X_0, \dots, X_{2k})$ determines $A$ and $B$ up to a common permutation of the hidden states (Allman, Matias and Rhodes 2009, Theorem 6). With $\kappa = 2$ the condition is met with $2k + 1 = 2r - 1$ observations, and a larger $\kappa$ allows a smaller $k$.

## Proof depends on

- [A stationary hidden Markov model as a three-variable latent class model](hmm-as-three-variable-latent-class-model.md)
- [Generic full row rank of the clumped hidden Markov matrices](generic-full-row-rank-of-clumped-hmm-matrices.md)
- [Kruskal-rank identifiability of three-variable latent class models](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/kruskal-rank-identifiability-three-variables.md): with $B$ of Kruskal rank at least $2$ and $B_1$, $B_2$ of full row rank; $A$ is then recovered from the second grouped matrix by marginalizing the last observation

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, Identifiability of parameters in latent structure models with many observed variables, Ann. Statist. 37 (2009), 3099–3132; arXiv:0809.5032, Section 6.1, Theorem 6 and the discussion after it, with the definition of genericity in Section 2 and the proof of Theorem 6 in Section 8. <https://arxiv.org/abs/0809.5032>
