# A stationary hidden Markov model as a three-variable latent class model

Let $(Z_n)_{n \ge 0}$ be a stationary Markov chain on $\{1, \dots, r\}$ with transition matrix $A$, started from its stationary distribution $\pi$, and suppose every entry of $\pi$ is positive. Conditionally on $(Z_n)$, let the observations $X_n$ on $\{1, \dots, \kappa\}$ be independent, the law of each $X_n$ depending only on $Z_n$ through the $r \times \kappa$ matrix $B$ of conditional probabilities $P(X_n = l \mid Z_n = i)$. Fix $k \ge 1$, and let $A' = \operatorname{diag}(\pi)^{-1} A^{\mathsf T} \operatorname{diag}(\pi)$, the transition matrix from $Z_i$ to $Z_{i-1}$. Let $B_1$ and $B_2$ be the $r \times \kappa^k$ matrices of the conditional laws of $(X_{k-1}, \dots, X_0)$ and of $(X_{k+1}, \dots, X_{2k})$ given $Z_k$. With $\otimes_{\mathrm{row}}$ the row-wise tensor product (row $i$ of $M \otimes_{\mathrm{row}} N$ is the tensor product of the rows $i$ of $M$ and $N$), they are

$$B_1 = A'\bigl(B \otimes_{\mathrm{row}} \bigl(\cdots A'\bigl(B \otimes_{\mathrm{row}} (A' B)\bigr)\cdots\bigr)\bigr), \qquad B_2 = A\bigl(B \otimes_{\mathrm{row}} \bigl(\cdots A\bigl(B \otimes_{\mathrm{row}} (A B)\bigr)\cdots\bigr)\bigr),$$

with $k$ copies of $A'$ and of $B$ in $B_1$, and $k$ copies of $A$ and of $B$ in $B_2$. After reordering the observations into these blocks, the joint distribution of $(X_0, X_1, \dots, X_{2k})$ is the joint distribution of the latent class model $\mathcal M(r; \kappa^k, \kappa^k, \kappa)$ with hidden class $Z_k$, class proportions $\pi$ and conditional-probability matrices $B_1$, $B_2$ and $B$, for the three grouped variables $(X_{k-1}, \dots, X_0)$, $(X_{k+1}, \dots, X_{2k})$ and $X_k$ (Allman, Matias and Rhodes 2009, proof of Theorem 6, equation (7)).

## Depends on

- [Latent Class Params](../../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/latent-class-params.md)
- [Joint](../../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/joint.md)

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, Identifiability of parameters in latent structure models with many observed variables, Ann. Statist. 37 (2009), 3099–3132; arXiv:0809.5032, Section 6.1 (the model and Figure 1) and Section 8, proof of Theorem 6, equation (7). <https://arxiv.org/abs/0809.5032>
