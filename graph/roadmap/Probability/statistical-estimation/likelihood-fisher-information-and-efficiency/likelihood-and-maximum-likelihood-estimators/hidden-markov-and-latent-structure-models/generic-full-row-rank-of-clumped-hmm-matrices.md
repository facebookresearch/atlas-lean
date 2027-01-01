# Generic full row rank of the clumped hidden Markov matrices

In the setting of [a stationary hidden Markov model as a three-variable latent class model](hmm-as-three-variable-latent-class-model.md), with $r$ hidden states, $\kappa$ observable states and $k \ge 1$, suppose

$$\binom{k + \kappa - 1}{\kappa - 1} \ge r.$$

Then for generic stochastic matrices $A$ and $B$ the matrices $B_1$ and $B_2$ have full row rank $r$: some $r \times r$ minor of $B_2$ is a polynomial in the entries of $A$ and $B$ that is not identically zero, and some $r \times r$ minor of $B_1$ is a polynomial in the entries of $A'$ and $B$ that is not identically zero (Allman, Matias and Rhodes 2009, proof of Theorem 6). For fixed $\kappa\ge2$ the left side of the condition increases without bound in $k$, so the condition holds for every large enough $k$.

## Depends on

- [A stationary hidden Markov model as a three-variable latent class model](hmm-as-three-variable-latent-class-model.md)

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, Identifiability of parameters in latent structure models with many observed variables, Ann. Statist. 37 (2009), 3099–3132; arXiv:0809.5032, Section 8, proof of Theorem 6, from equation (7) to the condition on $k$, through the specialization of equation (8). <https://arxiv.org/abs/0809.5032>
