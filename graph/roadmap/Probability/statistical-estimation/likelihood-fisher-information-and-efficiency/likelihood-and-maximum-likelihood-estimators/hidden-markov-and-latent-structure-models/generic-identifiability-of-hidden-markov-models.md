# Generic identifiability of hidden Markov models from 2k + 1 consecutive observations

Consider a hidden Markov model with $r$ hidden states and $\kappa$ observable states: a stationary Markov chain $(Z_n)_{n \ge 0}$ on $\{1, \dots, r\}$ with transition matrix $A$, started from its stationary distribution, and observations $(X_n)_{n \ge 0}$ on $\{1, \dots, \kappa\}$ that are independent given $(Z_n)$, the law of each $X_n$ depending only on $Z_n$ through the $r \times \kappa$ matrix $B$ of probabilities $P(X_n = l \mid Z_n = i)$. The parameters are $A$ and $B$; the parameter space is a full-dimensional subset of $\mathbb R^{r(r + \kappa - 2)}$. If $k$ satisfies

$$\binom{k + \kappa - 1}{\kappa - 1} \ge r,$$

then the parameters are generically identifiable from the marginal distribution of $2k + 1$ consecutive observations: outside a proper algebraic subvariety of the parameter space, a set of Lebesgue measure zero, the law of $(X_0, \dots, X_{2k})$ determines $A$ and $B$ up to a common permutation of the hidden states (Allman, Matias and Rhodes 2009, Theorem 6). With $\kappa = 2$ the condition is met with $2k + 1 = 2r - 1$ observations, and a larger $\kappa$ can permit a smaller $k$. For $r=1$ the transition matrix is $(1)$ and one observation determines the sole emission row directly.

## Proof depends on

- [A stationary hidden Markov model as a three-variable latent class model](hmm-as-three-variable-latent-class-model.md)
- [Generic full row rank of the clumped hidden Markov matrices](generic-full-row-rank-of-clumped-hmm-matrices.md)
- [Kruskal’s rank criterion for three-variable latent class models](kruskal-criterion-for-three-variable-latent-class-models.md): for $r\ge2$, with $B$ of Kruskal rank at least $2$ and $B_1$, $B_2$ of full row rank; $A$ is then the unique solution of the linear system $B_2=A\,(B\otimes_{\mathrm{row}}C)$, where $C$, the matrix of the conditional laws of the first $k-1$ of the $k$ observations, comes from $B_2$ by summing over the last one, and $B\otimes_{\mathrm{row}}C$ has rank $r$ because $B_2$ has. The marginal $C$ alone does not suffice: for $k=1$ it is a column of ones

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, Identifiability of parameters in latent structure models with many observed variables, Ann. Statist. 37 (2009), 3099–3132; arXiv:0809.5032, Section 6.1, Theorem 6 and the discussion after it, with the definition of genericity in Section 2 and the proof of Theorem 6 in Section 8. <https://arxiv.org/abs/0809.5032>
