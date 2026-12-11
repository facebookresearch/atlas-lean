# Existence of the MLE in the no-3-way interaction model

Let $I, J, K \in \mathbb{N}$ and let $n = (n_{ijk})$ be an $I \times J \times K$ table of counts in $\mathbb{N}$. The maximum likelihood estimate of $n$ under the no-3-way interaction model exists if there is a table $m = (m_{ijk})$ of real numbers with $m_{ijk} > 0$ for all $i, j, k$ and the same two-way margins as $n$:

$$\sum_k m_{ijk} = \sum_k n_{ijk}, \qquad \sum_j m_{ijk} = \sum_j n_{ijk}, \qquad \sum_i m_{ijk} = \sum_i n_{ijk}$$

for all $i, j$, all $i, k$ and all $j, k$ respectively. This is Haberman's criterion: under Poisson sampling, multinomial sampling, or product multinomial sampling with the fixed margins on a face of the model, the MLE exists if and only if some strictly positive table has the same margins as the observed one (Eriksson, Fienberg, Rinaldo and Sullivant, Theorem 2, credited there to Haberman), and such a table exists exactly when the observed margins lie in the relative interior of the marginal cone (not proved here; their Corollary 3 and its proof; Theorem 1 and Corollary 2 in arXiv:math/0405044).

## Sources

- N. Eriksson, S. E. Fienberg, A. Rinaldo and S. Sullivant, *Polyhedral conditions for the nonexistence of the MLE for hierarchical log-linear models*, J. Symbolic Comput. 41 (2006), 222-233, Theorem 2, credited to S. J. Haberman, *The Analysis of Frequency Data* (1974), and Corollary 3 with its proof (Theorem 1 and Corollary 2 in arXiv:math/0405044).
